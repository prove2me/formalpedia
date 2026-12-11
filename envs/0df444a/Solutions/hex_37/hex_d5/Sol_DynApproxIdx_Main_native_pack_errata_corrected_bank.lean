-- Prove2me | solution 1 for DynApproxIdx.Main.native_pack_errata_corrected_bank
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:46:55.479922+00:00
-- url     : https://prove2.me/submissions/dcfc9a6b-d572-46d5-9a8b-e0fe786533e9

import Definitions.hex_cc.hex_1a.Def_DynApproxIdx_Main_NativeErrataPackedCorrectedBank

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPackedCorrectedBank DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataBucketPass (out counts written current)
open DynApproxIdx.Main.NativeErrataPayloadCommit (record)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.WeightedGroups (Item mass)
set_option maxHeartbeats 1500000

private theorem allRecords (bs : List Item) (m : ℕ→ℕ) (table start : ℕ)
    (field : ∀ i (inRange : i < bs.length),
      wordsAt m (table+3*i) [bs[i].1,start+mass (bs.take i),bs[i].2]) :
    wordsAt m table (NativeErrataBuckets.records start bs) := by
  induction bs generalizing table start with
  | nil => intro i h;cases h
  | cons b bs ih =>
    obtain ⟨key,width⟩:=b
    have first := field 0 (by simp)
    change wordsAt m table [key,start,width] at first
    have rest : wordsAt m (table+3) (NativeErrataBuckets.records (start+width) bs) := by
      apply ih
      intro i ib
      have h := field (i+1) (by simp;omega)
      have eq : table+3*(i+1)=table+3+3*i := by omega
      simpa only [List.getElem_cons_succ,List.take_succ_cons,mass,List.map_cons,List.sum_cons,←Nat.add_assoc,eq] using h
    intro j jb
    change j < ([key,start,width]++NativeErrataBuckets.records (start+width) bs).length at jb
    change m (table+j)=([key,start,width]++NativeErrataBuckets.records (start+width) bs)[j]!
    by_cases small : j < 3
    · rw [List.getElem!_eq_getElem?_getD,List.getElem?_append_left (by exact small)]
      simpa only [List.getElem!_eq_getElem?_getD] using first j small
    · have eq : table+j=table+3+(j-3) := by omega
      have jt : j-3 < (NativeErrataBuckets.records (start+width) bs).length := by simp at jb;omega
      rw [eq,List.getElem!_eq_getElem?_getD,List.getElem?_append_right (by simpa using Nat.le_of_not_gt small)]
      simpa only [List.getElem!_eq_getElem?_getD,List.length_cons,List.length_nil] using rest (j-3) jt

private theorem cover (xs : List ℕ) (p : ℕ) (ok : p < xs.sum) :
    ∃ (i : ℕ) (inRange : i < xs.length) (k : ℕ), k < xs[i] ∧ p=(xs.take i).sum+k := by
  induction xs generalizing p with
  | nil => simp at ok
  | cons n xs ih =>
    by_cases first : p < n
    · exact ⟨0,by simp,p,first,by simp⟩
    · have bound : p-n < xs.sum := by simp at ok;omega
      obtain ⟨i,ii,k,kk,eq⟩:=ih (p-n) bound
      refine ⟨i+1,by simp;omega,k,kk,?_⟩
      simp only [List.take_succ_cons,List.sum_cons]
      omega

theorem solution : NativeErrataPackedCorrectedBank.Spec := by
  intro back edit frame table h bs ref dbs s size made corrected total
  have lengthEq : corrected.length=bs.length := by simp [corrected,items]
  have getCount (i : ℕ) (ir : i < corrected.length) :
      corrected[i]=(bs[i]!.1,(out back edit ref dbs i).length) := by
    change (((List.range bs.length).map fun i=>(bs[i]!.1,(out back edit ref dbs i).length))[i])=_
    simp
  have countsEq : corrected.map Prod.snd=counts back edit ref dbs := by
    apply List.ext_getElem?
    intro i
    by_cases inRange : i < corrected.length
    · have inDbs : i < dbs.length := by omega
      have cc : i < (counts back edit ref dbs).length := by simpa [counts] using inDbs
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem cc,getCount i inRange]
      simp [counts,out,List.getElem!_of_getElem? (List.getElem?_eq_getElem inDbs)]
    · rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp [counts];omega)]
      rfl
  have countAt (i : ℕ) : mass (corrected.take i)=written back edit ref dbs i := by
    simp only [mass,List.map_take,countsEq,written]
  have keys : corrected.map Prod.fst=bs.map Prod.fst := by
    apply List.ext_getElem?
    intro i
    by_cases inRange : i < corrected.length
    · have inBs : i < bs.length := by omega
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem inBs,getCount i inRange]
      simp [List.getElem!_of_getElem? (List.getElem?_eq_getElem inBs)]
    · rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have totalEq : total=written back edit ref dbs bs.length := by
    have use:=countAt bs.length
    have eq : corrected.take bs.length=corrected := by rw [←lengthEq,List.take_length]
    rw [eq] at use
    exact use
  refine ⟨keys,totalEq,allRecords corrected _ table h.links ?_,?_⟩
  · intro j jb
    rw [getCount j jb,countAt]
    exact (made.2 j (by omega)).1
  · intro p pb
    have inRange : p < total := by simpa [references] using pb
    have whole : total=(corrected.map Prod.snd).sum := rfl
    obtain ⟨i,ii,k,kk,eq⟩:=cover (corrected.map Prod.snd) p (by omega)
    have ri : i < corrected.length := by simpa using ii
    have here : k < (out back edit ref dbs i).length := by simpa [getCount i ri] using kk
    have atP : p=written back edit ref dbs i+k := by
      rw [←List.map_take] at eq
      exact eq.trans (by rw [←countAt];rfl)
    have part:= (made.2 i (by omega)).2.1
    have loc := part k (by simpa using here)
    have located : (references h.rows total)[p]! = rowAt h.rows p := by
      simp [references,List.getElem!_of_getElem? (List.getElem?_eq_getElem (show p < ((List.range total).map (rowAt h.rows)).length by simpa using inRange))]
    rw [located]
    have answer : s.mem (h.links+(written back edit ref dbs i+k))=rowAt (rowAt h.rows (written back edit ref dbs i)) k := by
      have small : k < ((List.range (out back edit ref dbs i).length).map
          (rowAt (rowAt h.rows (written back edit ref dbs i)))).length := by simpa using here
      simpa [current, Nat.add_assoc,List.getElem!_of_getElem? (List.getElem?_eq_getElem small)] using loc
    rw [atP,answer]
    simp [rowAt,Nat.mul_add,Nat.add_assoc]
