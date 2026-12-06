-- Prove2me | solution 1 for GlobalTheory.T.exists_matrix_charpoly_preserving_hermitian_form_CM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:06:10.630046+00:00
-- url     : https://prove2.me/submissions/0899a7ab-73a9-49db-b208-4966111e4235

import Mathlib
import Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCharpolyPreservingHermitianFormCM
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_f0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCharpolyPreservingHermitianFormCMStatement
import Theorems.hex_18.hex_e4.Thm_GlobalTheory_GlobHerm_exists_mat_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter Formalism.UG GlobalTheory.BCT
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (P : E[X]), P ∈ Ell E n → ∃ C H : Matrix (Fin n) (Fin n) E, C.charpoly = P ∧ C.det ≠ 0 ∧ H.det ≠ 0 ∧ cT (IsCMField.complexConj E).toRingEquiv.toRingHom H = H ∧ cT (IsCMField.complexConj E).toRingEquiv.toRingHom C * H * C = H := by
  first | exact @GlobalTheory.GlobHerm.exists_mat_herm | exact GlobalTheory.GlobHerm.exists_mat_herm | (intros; apply GlobalTheory.GlobHerm.exists_mat_herm <;> assumption)
