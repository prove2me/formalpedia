-- Prove2me | solution 2 for GlobalTheory.map_transpose_mul_rev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:38:50.50559+00:00
-- url     : https://prove2.me/submissions/749f1136-489e-4951-b8ea-1e7cef01c0fd

import Mathlib
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
theorem solution {R : Type} [CommRing R] (s : R →+* R) {l m n : Type} [Fintype m]
    (A : Matrix l m R) (B : Matrix m n R) :
    ((A * B).map s)ᵀ = (B.map s)ᵀ * (A.map s)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
