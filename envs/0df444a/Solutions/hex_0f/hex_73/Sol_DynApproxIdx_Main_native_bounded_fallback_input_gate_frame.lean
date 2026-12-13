-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_input_gate_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:22:06.667297+00:00
-- url     : https://prove2.me/submissions/070617b9-5f0b-4cfb-b06d-536038b51d28

import Definitions.hex_da.hex_03.Def_DynApproxIdx_Main_NativeBoundedFallbackInputGateFrame

open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input)
open DynApproxIdx.Main.NativeBoundedFallbackInputGateFrame

theorem solution : DynApproxIdx.Main.NativeBoundedFallbackInputGateFrame.Spec := by
  intro R frame a b tmp root inv k n κ P tail s s' input frameMem inputEq
  rcases input with ⟨frameBounds,bufferBase,boundedBuffer,config,encoded,values,dataIn,letters,sizeBound⟩
  have low (j : ℕ) (hj : j<64) (hn7 : j≠7) (hn8 : j≠8) : s'.mem j=s.mem j :=
    frameMem j (Or.inl hj) hn7 hn8
  refine ⟨frameBounds,bufferBase,boundedBuffer,?_,?_,values,?_,letters,sizeBound⟩
  · intro i hi
    have hmem := frameMem (frame+i) (Or.inr (by omega)) (by omega) (by omega)
    rw [hmem]
    exact config i hi
  · rcases encoded with ⟨h0,h4,h5,h6⟩
    exact ⟨(low 0 (by omega) (by decide) (by decide)).trans h0,
      (low 4 (by omega) (by decide) (by decide)).trans h4,
      (low 5 (by omega) (by decide) (by decide)).trans h5,
      (low 6 (by omega) (by decide) (by decide)).trans h6⟩
  · rw [inputEq]
    exact dataIn
