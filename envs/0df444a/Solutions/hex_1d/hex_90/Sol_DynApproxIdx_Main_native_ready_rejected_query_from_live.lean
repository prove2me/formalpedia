-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_rejected_query_from_live
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:33:05.534523+00:00
-- url     : https://prove2.me/submissions/249b4427-28aa-4223-932f-1385d53f71cd

import Definitions.hex_ef.hex_d0.Def_DynApproxIdx_Main_NativeReadyRejectedQueryFromLive
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

namespace DynApproxIdx.Main
open RangeTree.RAM SignatureArena OrderedNameTable
open NativeRejectedLive (Live)
open NativeReadyRejectedQueryFromLive
open NativeEnterRejectedMode (config scratch)
open NativeNumericFormation (wordsAt)
open NativeLetterIngress (rootAt highAt inverseAt)

private theorem rootBelow {B R top p : ℕ} {s : NatState} {x : Option Bin}
    (r : rootAt B R top s p x) : p ≤ top := by
  cases x with
  | none => change p=0 at r;omega
  | some b => unfold rootAt placed at r;have := r.2.1;omega

theorem solution_impl : Spec := by
  intro R U inv B top k t L old T P tail κ s u live topInv tLen pLen parsed kFit pathFit pRaw
    uIn u0 u4 u5 u6 heap
  have large : 256 ≤ U := live.scale.1
  have highInv : 128 ≤ inv := by
    have := live.scale.2.1
    unfold NativeEnterRejectedMode.descriptor at this
    omega
  have invLen : L.length ≤ U := by have := live.arena.2.2;omega
  have scratchRoom : scratch U inv+28<R := live.scale.2.2
  have aLow : 128 ≤ NativeEnterRejectedMode.pattern U inv := by unfold NativeEnterRejectedMode.pattern;omega
  have aEnd : NativeEnterRejectedMode.pattern U inv+P.length ≤ NativeEnterRejectedMode.snapshot U inv := by
    unfold NativeEnterRejectedMode.pattern NativeEnterRejectedMode.snapshot;omega
  have bEnd : NativeEnterRejectedMode.snapshot U inv+T.length ≤ NativeEnterRejectedMode.scratch U inv := by
    unfold NativeEnterRejectedMode.snapshot NativeEnterRejectedMode.scratch;omega
  have bInv : inv+L.length ≤ NativeEnterRejectedMode.snapshot U inv := by
    unfold NativeEnterRejectedMode.snapshot;omega
  have same (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := heap j lo
  have treePair : rootAt B R top u (s.mem FixedScaleController.directory) (old.map encode) ∧
      highAt u (s.mem FixedScaleController.directory) (old.map encode) := by
    cases hx : old.map encode with
    | none =>
      have rp : rootAt B R top s (s.mem FixedScaleController.directory) none := by
        simpa only [hx] using parsed
      exact ⟨rp, trivial⟩
    | some b =>
      have rp : rootAt B R top s (s.mem FixedScaleController.directory) (some b) := by
        simpa only [hx] using parsed
      have hp : highAt s (s.mem FixedScaleController.directory) (some b) := by
        simpa only [hx] using live.tree.2
      have moved := native_preserve_signature_heap_frame B R top 161 B top
        (s.mem FixedScaleController.directory) s u b rp le_rfl le_rfl hp
        (fun j lo hi=>same j (by omega))
      refine ⟨moved.1,?_⟩
      intro j hj
      change j ∈ SignatureProvenance.roots u.mem (s.mem FixedScaleController.directory) b at hj
      rw [moved.2] at hj
      exact hp j hj
  have tree := treePair.1
  have invImage : inverseAt inv u.mem L := by
    intro id letter lookup
    have idBound : id < L.length := (List.getElem?_eq_some_iff.mp lookup).1
    exact (same _ (by omega)).trans (live.inverse id letter lookup)
  have configWords : wordsAt u.mem NativeFallbackEditFrame.base
      (config U inv (s.mem FixedScaleController.directory)) := by
    intro i hi
    have i8 : i < 8 := by simpa [config] using hi
    have ui := same (NativeFallbackEditFrame.base+i) (by simp [NativeFallbackEditFrame.base];omega)
    rw [ui]
    exact live.config i hi
  have rootFit : s.mem FixedScaleController.directory < R := by
    exact lt_of_le_of_lt (rootBelow parsed) (by omega)
  refine ⟨⟨large,highInv,topInv,invLen,pLen,tLen,?_⟩,
    ⟨rootFit,kFit,pathFit⟩,configWords,tree,treePair.2,live.text,invImage,⟨pRaw,live.raw.1⟩,
    ⟨u0,by simpa [FixedScaleDispatch.tag] using u4,u5,u6⟩,uIn⟩
  exact scratchRoom
end DynApproxIdx.Main

open DynApproxIdx.Main
theorem solution : DynApproxIdx.Main.NativeReadyRejectedQueryFromLive.Spec := DynApproxIdx.Main.solution_impl
