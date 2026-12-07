-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.box_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:07.77257+00:00
-- url     : https://prove2.me/submissions/8afff0c8-cec3-49fa-86e0-cbf1bdf6d0cf

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
import Theorems.hex_4b.hex_84.Thm_GlobalTheory_CompanionTheory_GJTwo_WhitBound_modulus_add_le_max
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2ZetaUnfolding GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
theorem _root_.solution {R : ℝ} (hR : 0 ≤ R) {A k : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ box2 R)
    (hk : ∀ i j, k i j ∈ 𝒪[F]) : A * k ∈ box2 R := by
  intro i j
  have hm : ∀ l, (modulus (A i l * k l j) : ℝ) ≤ R := by
    intro l
    have h1 : (modulus (k l j) : ℝ) ≤ 1 := by exact_mod_cast modulus_le_one_iff.2 (hk l j)
    rw [modulus_mul, NNReal.coe_mul]
    calc (modulus (A i l) : ℝ) * modulus (k l j) ≤ R * 1 :=
          mul_le_mul (hA i l) h1 (NNReal.coe_nonneg _) hR
      _ = R := mul_one R
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h := GlobalTheory.CompanionTheory.GJTwo.WhitBound.modulus_add_le_max (A i 0 * k 0 j) (A i 1 * k 1 j)
  have h' : (modulus (A i 0 * k 0 j + A i 1 * k 1 j) : ℝ) ≤
      max (modulus (A i 0 * k 0 j) : ℝ) (modulus (A i 1 * k 1 j) : ℝ) := by exact_mod_cast h
  exact h'.trans (max_le (hm 0) (hm 1))
end GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
