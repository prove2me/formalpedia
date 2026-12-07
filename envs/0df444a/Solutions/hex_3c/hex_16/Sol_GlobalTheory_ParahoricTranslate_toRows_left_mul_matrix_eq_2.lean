-- Prove2me | solution 2 for GlobalTheory.ParahoricTranslate.toRows_left_mul_matrix_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:41:33.379976+00:00
-- url     : https://prove2.me/submissions/d54281bd-eb31-4998-9a8c-85a12b4ce987

import Mathlib
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.ParahoricTranslate
theorem solution {K : Type} [CommRing K] {r t : ℕ}
    (x : Matrix (Fin r ⊕ Fin t) (Fin r) K) (g : Matrix (Fin r) (Fin r) K) :
    Matrix.toRows₁ (x * g) = Matrix.toRows₁ x * g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
