-- Prove2me | solution 1 for DynApproxIdx.Main.native_select_and_finish_errata_staging_queue
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:43.835707+00:00
-- url     : https://prove2.me/submissions/c478621d-9ce2-4b73-93fd-178a37d6fefa

import Definitions.hex_d4.hex_65.Def_DynApproxIdx_Main_NativeErrataStageQueue
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataStageQueue DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem copyBlock (R frame src dst : ℕ) (rs xs : List ℕ) (s : NatState)
    (floor : 128 ≤ frame) (srcFit : frame+src+rs.length < R) (dstFit : frame+dst+rs.length < R)
    (frameS : s.mem 63=frame) (lengths : xs.length=rs.length) (nd : rs.Nodup)
    (small : ∀j∈rs,j < 63) (values : ∀v∈xs,v < R) (stored : wordsAt s.mem (frame+src) xs) :
    ∃ d,BEval R (Cmd.seq (NativeErrataCallFrame.restore src rs) (NativeErrataCallFrame.save dst rs))
      s (rs.length+rs.length) d ∧ d.mem 63=frame ∧ wordsAt d.mem (frame+dst) xs ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉rs → (j < frame+dst ∨ frame+dst+rs.length ≤ j) → d.mem j=s.mem j := by
  obtain ⟨u,restore,contents,frameU,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.2.1
    R frame src rs xs s floor srcFit frameS lengths nd small values stored
  have dataU : rs.map u.mem=xs := by
    apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (contents i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  have args (j : ℕ) (mem : j∈rs) : j < 63 ∧ u.mem j < R := by
    refine ⟨small j mem,values _ ?_⟩
    rw [←dataU]
    exact List.mem_map_of_mem mem
  obtain ⟨d,save,data,frameD,di,doo,heapD⟩:=native_save_and_restore_errata_call_frame.1
    R frame dst rs u floor dstFit frameU args
  rw [dataU] at data
  exact ⟨d,.seq restore save,frameD,data,di.trans ui,doo.trans uo,fun j apart off=>(heapD j off).trans (heapU j apart)⟩

private theorem controls (r : ℕ) (mem : r∈registers) : r < 63 := by
  simp [registers] at mem
  omega

private theorem last (r : ℕ) (mem : r∈([58] : List ℕ)) : r < 63 := by simp at mem;omega

theorem solution : NativeErrataStageQueue.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R frame offset xs s low first active ptr length values stored
    have result:=copyBlock R frame offset 46 registers xs s low first (by simpa [registers] using active)
      ptr length (by decide) controls values stored
    simpa [select,Selection,registers,Nat.add_assoc] using result
  · intro R frame offset count s floor fit active ptr countFit countAt
    have stored : wordsAt s.mem (frame+51) [count] := by
      intro i ib
      have zero : i=0 := by simp at ib;omega
      simpa [zero] using countAt
    have values (v : ℕ) (hit : v∈([count] : List ℕ)) : v<R := by simpa using (List.mem_singleton.mp hit).symm ▸ countFit
    obtain ⟨d,run,frameD,data,di,doo,heap⟩:=copyBlock R frame 51 (offset+5) [58] [count] s floor active
      (by simpa [Nat.add_assoc] using fit) ptr rfl (by decide) last values stored
    refine ⟨d,run,frameD,by simpa [Nat.add_assoc] using data 0 (by change 0<1;decide),di,doo,?_⟩
    intro j ne58 neCount
    exact heap j (by simpa using ne58) (by simp only [List.length_cons,List.length_nil];omega)
  · intro offset body room
    have applyRoom (src dst : ℕ) (rs : List ℕ) (small : ∀r∈rs,r < 63) :
        (Cmd.seq (NativeErrataCallFrame.restore src rs) (NativeErrataCallFrame.save dst rs)).room :=
      ⟨(native_save_and_restore_errata_call_frame.2.2 src rs small).2,(native_save_and_restore_errata_call_frame.2.2 dst rs small).1⟩
    exact ⟨applyRoom offset 46 registers controls,room,applyRoom 51 (offset+5) [58] last⟩
