-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_persist
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:29:19.862033+00:00
-- url     : https://prove2.me/submissions/ea4f79a7-b591-432f-97e1-389009c21fff

import Definitions.hex_7d.hex_83.Def_DynApproxIdx_Main_NativeEditLayerPersist

open DynApproxIdx.Main DynApproxIdx.Main.NativeEditLayerPersist
open DynApproxIdx.Main.NativeExecuteEditLayer

theorem solution : NativeEditLayerPersist.Spec := by
  intro w p W cache ω c u v so sn wo wn root L' L'' beforeCommit D hi a b trace em fr hD fit hU hW ho hn hso hsn hpk hwk hjn hlog i hDi hreg
  simp only [a,b,trace] at *
  have lowHi : i < hi := by omega
  obtain ⟨bank,mid,midFrame,relay⟩:=fr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,emFrame,_⟩:=em
  -- relay keeps the cell
  have r1 : beforeCommit.mem i=mid.mem i := by
    refine relay i ?_ (.inl ?_) (.inl ?_) (fun id _=>by show i ≠ 68*p.current.U+id;omega) (fun id _=>by show i ≠ 68*p.current.U+id;omega)
    · have regs : ∀j∈NativeRelayLoadedPatch.changed,j<64 := by decide
      intro h;have := regs i h;omega
    · change i < p.oldMiddle;omega
    · change i < p.newMiddle;omega
  -- the side sampling keeps the cell
  have r2 : mid.mem i=(TemporarySideJournal.observe v).mem i := by
    refine midFrame i (by omega) ⟨.inl (by omega),fun j _=>by omega,.inl (by omega),fun h=>?_⟩
    have := hlog i h;omega
  -- the emission keeps the cell
  have r3 : v.mem i=u.mem i := by
    refine emFrame i ⟨by omega,.inr (by unfold DualPatchFringes.newSpan;omega),.inl (by unfold DualPatchFringes.scratch;omega),
      .inl (by unfold DualPatchFringes.scratch;omega),fun h=>by unfold DualPatchFringes.active at h;omega,
      fun h=>by unfold DualPatchFringes.active at h;omega⟩
      (by unfold NativePatchWindowLoad.savedOrigin;omega) ?_ (.inl (by change i < so;omega)) (.inl (by change i < sn;omega))
      (by unfold NativePatchWindowCommit.topField FixedScaleController.header;omega)
      (by unfold NativePatchWindowCommit.rootField FixedScaleController.header;omega)
      (by show i ≠ 151;omega) (by show i ≠ 151+1;omega) (by show i ≠ 153;omega) (by show i ≠ 153+1;omega)
    rcases hreg with h|h
    · exact .inl h
    · exact .inr (by omega)
  -- the bank selection keeps the cell
  have r4 : u.mem i=c.mem i :=
    bank.2.2.2 i (.inr (by omega)) (by show i ≠ 156;omega) (by show i ≠ 157;omega)
  rw [r1,r2]
  simp only [TemporarySideJournal.observe]
  rw [r3,r4]
