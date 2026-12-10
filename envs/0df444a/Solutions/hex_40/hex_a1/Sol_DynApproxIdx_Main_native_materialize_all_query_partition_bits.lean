-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_all_query_partition_bits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:38:12.546223+00:00
-- url     : https://prove2.me/submissions/f78d1f7d-3d12-4ce7-b01a-b0b12aa0388b

import Definitions.hex_64.hex_a4.Def_DynApproxIdx_Main_NativeAllQuerySides
import Theorems.hex_ed.hex_4f.Thm_DynApproxIdx_Main_native_query_side_packet_step
import Theorems.hex_24.hex_c2.Thm_DynApproxIdx_Main_native_read_query_side_packet_guard
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeReadSideBatch NativeAllQuerySides
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem roomRoute : route.room := by norm_num [route,flag,choosePair,appendPair,Cmd.room,Expr.need]
private theorem roomClear : clear.room := by norm_num [clear,pop,Cmd.room,Expr.need] <;> decide
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem keepPackets {w : ℕ} (m n : ℕ→BitVec w) (xs : List ℕ) (p : ℕ) (h : packAt m p xs)
    (keep : ∀j,p ≤ j → j < p+3*xs.length → n j=m j) : packAt n p xs := by
  induction xs generalizing p with
  | nil=>trivial
  | cons x xs ih=>
    exact ⟨(congrArg BitVec.toNat (keep _ le_rfl (by simp))).trans h.1,
      ih _ h.2 (fun j near far=>keep _ (by omega) (by simp;omega))⟩

private theorem cachedAfter {i : ℕ} (a : Option Bool) (t : Cache) (v : Bool) (h : ∀b,a=some b→v=b) :
    a.or ((if a.isSome then t else Function.update t i (some v)) i)=some v := by
  cases a with
  | none=>simp
  | some b=>simp [h b rfl]

private theorem extraFacts (p : Planes) (id : ℕ) (a t : Option Bool) :
    (extra p id a.isSome t.isSome).length ≤ 2 ∧
    ∀i∈extra p id a.isSome t.isSome,i=p.querySide+id ∨ i=p.queryFlag+id := by
  cases a <;> cases t <;> simp [extra]

private theorem visitKeeps {w : ℕ} (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (coin i : ℕ)
    (xs : List ℕ) (no : i∉xs) : (visit p perm ω xs temp coin).cache i=temp i := by
  induction xs generalizing temp coin with
  | nil=>rfl
  | cons x xs ih=>
    have h : i≠x ∧ i∉xs := by simpa only [List.mem_cons,not_or] using no
    unfold visit
    dsimp only
    rw [ih _ _ h.2]
    split <;> simp [Function.update_of_ne h.1]

private theorem logRange {w : ℕ} (p : Planes) (N : ℕ) (perm temp : Cache) (ω : ℕ→BitVec w) (coin : ℕ)
    (xs : List ℕ) (fit : ∀i∈xs,i<N) (geo:p.querySide ≤ p.queryFlag) :
    ∀i∈(visit p perm ω xs temp coin).log,p.querySide ≤ i ∧ i < p.queryFlag+N := by
  induction xs generalizing temp coin with
  | nil=>intro i h;cases h
  | cons x xs ih=>
    intro i hi
    rw [visit] at hi
    rcases List.mem_append.mp hi with h|h
    · have bf:=fit x List.mem_cons_self
      rcases (extraFacts p x (perm x) (temp x)).2 i h with rfl|rfl <;> omega
    · apply ih _ _ (fun j hj=>fit _ (List.mem_cons_of_mem _ hj)) _ h

private theorem mergeLog (m : ℕ→ℕ) (base : ℕ) (a b : List ℕ)
    (old : logAt base a m) (new : logAt (base+a.length) b m) :
    logAt base (a++b) m := by
  intro i hi
  by_cases low : i<a.length
  · rw [List.getElem_append_left low];exact old i low
  · rw [List.getElem_append_right (by omega)]
    have index : i-a.length<b.length := by simp at hi;omega
    rw [show base+i=(base+a.length)+(i-a.length) by omega]
    exact new (i-a.length) index

theorem solution : NativeAllQuerySides.Spec := by
  intro σ w N base cursor limit top pc dst ids p perm temp P ω s pos wide sw aw rb lay fits topB topFit dstLo
    dstHi endHere limitHi signed codeAt entry setup packed persist temporary
  have lg:=lay
  obtain ⟨baseLo,ps,pf,qs,qf,space⟩:=lg
  induction ids generalizing cursor top temp s with
  | nil =>
    have e:cursor=limit := by simpa using endHere
    subst cursor
    obtain ⟨r40,r41,r42,r43,r57,r58,r59,r60⟩:=setup
    have here : At P pc (guardCode pc) := leftAt (B:=_) codeAt
    obtain ⟨⟨point,name,frame,di,doo,coins⟩,active,peak⟩:=
      native_read_query_side_packet_guard w pc limit limit P ω s (by omega) le_rfl signed here entry r57 r58
    simp only [lt_self_iff_false,if_false] at point
    let d:=run P ω s 3
    have keepCache (S F : ℕ) (sl:128 ≤ S) (fl:128 ≤ F) (z : Cache) (h:cached s.mem S F N z) : cached d.mem S F N z := by
      intro i hi;exact copyCell _ (frame _ (by simp [guardRegs];omega)) (frame _ (by simp [guardRegs];omega)) (h i hi)
    have r (i : ℕ) (h:i∉guardRegs) := congrArg BitVec.toNat (frame i h)
    refine ⟨3,by simp,?_⟩
    refine ⟨⟨point,⟨(r 40 (by decide)).trans r40,(r 41 (by decide)).trans r41,(r 42 (by decide)).trans r42,
      (r 43 (by decide)).trans r43,(r 57 (by decide)).trans r57,(r 58 (by decide)).trans r58,(r 59 (by decide)).trans r59,
      (r 60 (by decide)).trans r60⟩,coins,keepCache _ _ baseLo (by omega) _ persist,keepCache _ _ (by omega) (by omega) _ temporary,
      (by intro i h;cases h),(by intro i h;cases h),di,doo,fun i lo _ _ _=>frame i (by simp [guardRegs];omega),
      fun i _ no=>frame i ((Finset.notMem_union.mp (Finset.notMem_union.mp no).1).1)⟩,active,?_⟩
    intro i h
    have cast : (↑i:ℕ∞) ≤ ↑(3:ℕ) := by exact_mod_cast h
    simpa using (peak i h).trans (add_le_add le_rfl cast)
  | cons id ids ih =>
    obtain ⟨r40,r41,r42,r43,r57,r58,r59,r60⟩:=setup
    have nFit : id<N := fits _ List.mem_cons_self
    have subFit (x : ℕ) (h:x∈ids) := fits x (List.mem_cons_of_mem _ h)
    let a:=perm id
    let t:=temp id
    let prior:=a.or t
    let val:=chosen prior (ω s.coinPos)
    let temp':=if a.isSome then temp else Function.update temp id (some val)
    let added:=extra p id a.isSome t.isSome
    obtain ⟨lenAdded,dataAdded⟩:=extraFacts p id a t
    change added.length ≤ 2 at lenAdded
    have addedRange (i : ℕ) (h:i∈added) : p.querySide ≤ i ∧ i<base := by
      rcases dataAdded i h with rfl|rfl <;> omega
    simp only [List.length_cons] at endHere topFit
    obtain ⟨k,kt,point,cursor',val',coins,persist',cache',top',newLog,ui,uo,mframe,rframe,open1,peak1⟩:=
      native_query_side_packet_step σ w N base cursor limit id top pc dst p perm temp P ω s pos wide sw aw rb lay nFit topB
        (by omega) dstLo dstHi (by omega) limitHi signed codeAt entry r40 r41 r42 r43 r57 r58 r59 r60 packed.1 persist temporary
    let u:=run P ω s k
    have lowEq (r : ℕ) (h:r<64) (clear:r∉changed) := congrArg BitVec.toNat (rframe r h clear)
    have setupU : Setup p dst (cursor+3) limit (top+added.length) u :=
      ⟨(lowEq 40 (by decide) (by decide)).trans r40,(lowEq 41 (by decide) (by decide)).trans r41,
        (lowEq 42 (by decide) (by decide)).trans r42,(lowEq 43 (by decide) (by decide)).trans r43,cursor',
        (lowEq 58 (by decide) (by decide)).trans r58,(lowEq 59 (by decide) (by decide)).trans r59,top'⟩
    have src : packAt u.mem (cursor+3) ids := by
      apply keepPackets _ _ _ _ packed.2
      intro i near far
      exact mframe i (by omega) (by omega) (.inl (by omega)) (fun h=>by have :=(addedRange _ h).1;omega)
    obtain ⟨m,mt,tailResult,open2,peak2⟩:=
      ih (cursor+3) (top+added.length) temp' u subFit (by omega) (by omega) (by omega) (by omega) point setupU src persist' cache'
    let d:=run P ω u m
    let rest:=visit p perm ω ids temp' u.coinPos
    have exactCoin : u.coinPos=s.coinPos+draws prior := coins
    have endRest : rest=visit p perm ω ids temp' (s.coinPos+draws prior) := by simp only [rest,exactCoin]
    obtain ⟨done,finalRegs,spent,lastP,lastT,lastLog,lastBits,di,doo,endFrame,regs⟩:=tailResult
    change logAt (top+added.length) rest.log (observe d).mem at lastLog
    have tailRange (i : ℕ) (h:i∈rest.log) : p.querySide ≤ i ∧ i<base :=
      have q := logRange p N perm temp' ω u.coinPos ids subFit (by omega) i h
      ⟨q.1,q.2.trans_le qf⟩
    have wholeLog : logAt top (added++rest.log) (observe d).mem := by
      apply mergeLog _ _ _ _ ?_ lastLog
      intro i hi
      have mem : d.mem (top+i)=u.mem (top+i) :=
        endFrame _ (by omega) (fun j hj=>by have :=subFit j hj;omega) (.inl (by omega))
          (fun h=>by have :=(tailRange _ h).2;omega)
      exact (congrArg BitVec.toNat mem).trans (newLog i hi)
    have allBits (i : ℕ) (h:i∈id::ids) : ∃b,(perm i).or (rest.cache i)=some b ∧ d.mem (dst+i)=word b := by
      rcases List.mem_cons.mp h with eq|inT
      · subst i
        by_cases occurs:id∈ids
        · exact lastBits id occurs
        have hcache := visitKeeps p perm temp' ω u.coinPos id ids occurs
        have got := cachedAfter (i:=id) a temp val (fun b same=>by simp [val,prior,same,chosen])
        refine ⟨val,?_,?_⟩
        · rw [hcache];exact got
        · apply (endFrame _ (by omega) (fun j hj eq=>occurs (by have same : id=j:=Nat.add_left_cancel eq;rw [same];exact hj)) (.inl (by omega))
              (fun h=>by have :=(tailRange _ h).1;omega)).trans val'
      · exact lastBits i inT
    have combined : run P ω s (k+m)=d := splitTime P ω s k m
    refine ⟨k+m,by simp only [List.length_cons,Nat.mul_add,Nat.mul_one];omega,?_⟩
    dsimp only
    rw [combined]
    have vis : visit p perm ω (id::ids) temp s.coinPos = ⟨rest.cache,rest.coins,added++rest.log⟩ := by

      rw [endRest];rfl
    rw [vis]
    refine ⟨⟨done,?_,spent,lastP,lastT,wholeLog,allBits,di.trans ui,doo.trans uo,?_,fun i h nz=>(regs i h nz).trans (rframe i h nz)⟩,?_,?_⟩
    · simpa only [List.length_append,Nat.add_assoc] using finalRegs
    · intro i low skip gap addr
      change i < top ∨ top+(added++rest.log).length ≤ i at gap
      simp only [List.length_append] at gap
      have oldGap : i < top ∨ top+added.length ≤ i := by omega
      have tailGap : i < top+added.length ∨ top+added.length+rest.log.length ≤ i := by omega
      have firstEq:=mframe i low (skip _ List.mem_cons_self) oldGap (fun h=>addr (List.mem_append_left _ h))
      exact (endFrame i low (fun j h=>skip _ (List.mem_cons_of_mem _ h)) tailGap (fun h=>addr (List.mem_append_right _ h))).trans firstEq
    · intro i hi
      by_cases small:i<k
      · exact open1 _ small
      have index : run P ω s i=run P ω u (i-k) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [index];exact open2 _ (by omega)
    · intro i hi
      have sizeMath : usedCells s+↑k+7+↑m+↑(7*ids.length)=usedCells s+↑(k+m)+↑(7*(id::ids).length) := by
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one];push_cast;abel
      by_cases small:i ≤ k
      · rw [←sizeMath]
        exact ((peak1 _ small).trans le_self_add).trans le_self_add
      have index : run P ω s i=run P ω u (i-k) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [index,←sizeMath]
      exact (peak2 _ (by omega)).trans (add_le_add (add_le_add (peak1 k le_rfl) le_rfl) le_rfl)
