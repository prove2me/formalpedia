-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepared_new_window_span_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:01:56.419218+00:00
-- url     : https://prove2.me/submissions/bc1c3a1e-cbc3-422e-b99b-b7ed90c40378

import Definitions.hex_a4.hex_4b.Def_DynApproxIdx_Main_NativePreparedNewWindowSpanFrame

open DynApproxIdx.Main NativePreparedNewWindowSpanFrame NativeExecutePatchPair NativePatchWindowLoad
open DualPatchFringes NativeNumericFormation RangeTree.RAM SignatureArena

theorem solution : NativePreparedNewWindowSpanFrame.Spec := by
  intro bits top words start oldLast middle w side lower upper xs s d hframe hspan
    hfield hfieldNext hsource
  rcases hspan with ⟨hstart, hlimit, hwords⟩
  have hobs (i : ℕ) (hp : Protected top words start oldLast i) :
      (SignatureArena.observe d).mem i = (SignatureArena.observe s).mem i := by
    rcases hp with ⟨hout, hchanged, hregs, htable, hbuffer, htop, hroot, hstartField, hstartFieldNext⟩
    have hbits := hframe i hout hchanged hregs htable hbuffer htop hroot hstartField hstartFieldNext
    simp [SignatureArena.observe, hbits]
  refine ⟨?_, ?_, ?_⟩
  · rw [hobs _ hfield]
    exact hstart
  · rw [hobs _ hfieldNext]
    exact hlimit
  · intro j hj
    rw [hobs _ (hsource j hj), hwords j hj]
