-- Prove2me | solution 1 for GlobalTheory.UAut.cT_form_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:42:37.96267+00:00
-- url     : https://prove2.me/submissions/233446f1-4d6e-4713-8a4a-ec8e2e4aba57

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_da.hex_e3.Thm_GlobalTheory_UAut_det_isUnit
import Theorems.hex_9b.hex_0b.Thm_GlobalTheory_UAut_cT_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}
variable (hJ : IsHermND σ J)
include hJ
omit [NumberField F] [NumberField E]
namespace GlobalTheory.UAut
theorem _root_.solution : cT (σ : E →+* E) J⁻¹ = J⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  nth_rewrite 2 [← cT_form hJ]
  rw [← _root_.Formalism.UG.cT_mul, Matrix.mul_nonsing_inv _ (det_isUnit hJ), _root_.Formalism.UG.cT_one]
end GlobalTheory.UAut
