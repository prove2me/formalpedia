-- Prove2me | solution 3 for GlobalTheory.Morita.ofModule_E
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:54.440712+00:00
-- url     : https://prove2.me/submissions/b4e0c128-2053-4f52-9e14-f69a9b0a9669

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution [Module (Matrix ι ι R) N] [IsScalarTower R (Matrix ι ι R) N] (i j : ι) (x : N) :
    (ofModule (R := R)).E i j x = Matrix.single i j (1 : R) • x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
