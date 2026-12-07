-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:52.344742+00:00
-- url     : https://prove2.me/submissions/d08f5d5c-cb29-42b8-a01b-867b547a7568

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_81.hex_de.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_coord_val
import Theorems.hex_2a.hex_68.Thm_GroundTheory_Automorphic_Measures_glChart_apply
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution (f : GL (Fin 2) F → ℝ≥0∞) {y : F} (hy : y ≠ 0) (t : F) {r : Fin 2 → F} (h1 : r 1 ≠ 0) :
    (modulus y : ℝ≥0∞) * Hf f (mat4 (y * r 0, y * r 1, -(t * r 0) - 1 / r 1, -(t * r 1))) =
      f (dg2 (Units.mk0 y hy) 1 * w0 * uni2 t * hr r) * ENNReal.ofReal ((modulus y : ℝ) ^ (-1 : ℤ)) := by
  set g := dg2 (Units.mk0 y hy) 1 * w0 * uni2 t * hr r with hg
  have hv := coord_val hy t h1
  rw [← hg] at hv
  have he : (Measures.glChart F 2).toFun g = mat4 (y * r 0, y * r 1, -(t * r 0) - 1 / r 1, -(t * r 1)) := by
    funext ij
    rcases ij with ⟨i, j⟩
    rw [Measures.glChart_apply, hv]
    rfl
  have hdet : (g.val).det = y := by
    rw [hv, Matrix.det_fin_two_of]
    field_simp
    ring
  have hnn : modulus y ≠ 0 := modulus_ne_zero hy
  have hi : ENNReal.ofReal ((modulus y : ℝ) ^ (-1 : ℤ)) = (((modulus y)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [_root_.zpow_neg_one, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  rw [← he, Hf, (Measures.glChart F 2).measurableEmbedding.injective.extend_apply, dens, hdet, hi,
    ← mul_assoc, ← ENNReal.coe_mul, mul_comm]
  congr 2
  field_simp
end GlobalTheory.CompanionTheory.GL2Coordinates
