-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_query_side_packet_guard
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:34:06.64723+00:00
-- url     : https://prove2.me/submissions/0457f192-3933-41a7-bf78-149186b061f3

import Definitions.hex_b9.hex_37.Def_DynApproxIdx_Main_NativeReadSideBatch
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeReadSideBatch
set_option maxHeartbeats 2300000
private theorem subSign {w : ℕ} (a b : BitVec w) (ha : 2*a.toNat<2^w) (hb : 2*b.toNat<2^w) :
    (a-b).msb=decide (a.toNat<b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  by_cases lt : a.toNat<b.toNat
  · rw [BitVec.toNat_sub_of_lt lt];omega
  · rw [BitVec.toNat_sub_of_le (Nat.le_of_not_gt lt)];omega
private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=step P ω (run P ω s n) := Function.iterate_succ_apply' ..
private theorem assignAt {w : ℕ} (s : Config w) (i j : ℕ) (v : BitVec w) (h:j≠i) :
    (s.assign i v).mem j=s.mem j := by simp [Config.assign,Function.update_of_ne h]
private theorem assignCells {w : ℕ} (s : Config w) (i : ℕ) (v : BitVec w) :
    usedCells (s.assign i v) ≤ usedCells s+1 := by
  refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
  intro j hj
  by_cases eq:j=i
  · simp [eq]
  · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne eq] using hj

theorem solution : NativeReadSideBatch.PrefixSpec := by
  intro w pc p limit P ω s floor ord rb here atPC r57 r58
  let u:=s.assign 54 (s.mem 57-s.mem 58)
  have read0 : P[pc]?=some (.sub 54 57 58) := by simpa [guardCode] using here 0 (by simp [guardCode])
  have read1 : P[pc+1]?=some (.bltz 54 (pc+3)) := here 1 (by simp [guardCode])
  have read2 : P[pc+2]?=some (.jmp (endAt pc)) := here 2 (by simp [guardCode])
  have read3 : P[pc+3]?=some (.load 55 57) := here 3 (by simp [guardCode])
  have rt0 : run P ω s 0=s := rfl
  have rt1 : run P ω s 1=u := by rw [stepOn P ω s 0,rt0];simp [step,atPC,read0,u]
  have upc : u.pc=pc+1 := by simp [u,Config.assign,atPC]
  have sign : (u.mem 54).msb=decide (p<limit) := by
    change (s.mem 57-s.mem 58).msb=_
    rw [subSign _ _ (by omega) (by omega),r57,r58]
  have done0 : ¬IsCompleted P s := by simp [IsCompleted,atPC,read0]
  have done1 : ¬IsCompleted P u := by simp [IsCompleted,upc,read1]
  have spaceU := assignCells s 54 (s.mem 57-s.mem 58)
  by_cases live:p<limit
  · let v:Config w:={u with pc:=pc+3}
    let d:=v.assign 55 (s.mem p)
    have rt2 : run P ω s 2=v := by rw [stepOn P ω s 1,rt1];simp [step,upc,read1,sign,live,v]
    have index : (v.mem 57).toNat=p := (congrArg BitVec.toNat (assignAt s 54 57 (s.mem 57-s.mem 58) (by decide))).trans r57
    have index' : v.mem p=s.mem p := assignAt s 54 p _ (by
      -- The third instruction reads from the data arena.
      omega)
    have rt3 : run P ω s 3=d := by
      rw [stepOn P ω s 2,rt2];unfold step;rw [show v.pc=pc+3 from rfl,read3];change v.assign 55 (v.mem (v.mem 57).toNat)=d;rw [index,index']
    rw [rt3]
    refine ⟨⟨by simp [live,d,v,Config.assign,oneAt],fun _=>by simp [d,Config.assign],?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro i other
      have h : i≠54 ∧ i≠55 := by simpa [guardRegs] using other
      exact (assignAt v 55 i _ h.2).trans (assignAt s 54 i _ h.1)
    · intro i hi;interval_cases i
      · exact done0
      · rw [rt1];exact done1
      · rw [rt2];simp [IsCompleted,v,read3]
    · intro i hi;interval_cases i
      · rw [rt0];simp
      · rw [rt1];exact spaceU
      · rw [rt2];exact spaceU.trans (by gcongr;decide)
      · rw [rt3]
        calc
          _ ≤ usedCells v+1 := assignCells ..
          _ ≤ usedCells s+1+1 := add_le_add (show usedCells v≤usedCells s+1 from spaceU) le_rfl
          _ ≤ _ := by rw [add_assoc];gcongr;decide
  · let v:Config w:={u with pc:=pc+2}
    let d:Config w:={v with pc:=endAt pc}
    have rt2 : run P ω s 2=v := by rw [stepOn P ω s 1,rt1];simp [step,upc,read1,sign,live,v]
    have rt3 : run P ω s 3=d := by rw [stepOn P ω s 2,rt2];simp [step,v,read2,d]
    rw [rt3]
    refine ⟨⟨by simp [live,d],fun h=>(live h).elim,?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro i other
      have h : i≠54 ∧ i≠55 := by simpa [guardRegs] using other
      exact assignAt s 54 i _ h.1
    · intro i hi;interval_cases i
      · exact done0
      · rw [rt1];exact done1
      · rw [rt2];simp [IsCompleted,v,read2]
    · intro i hi;interval_cases i
      · rw [rt0];simp
      · rw [rt1];exact spaceU
      · rw [rt2];exact spaceU.trans (by gcongr;decide)
      · rw [rt3];exact spaceU.trans (by gcongr;decide)
