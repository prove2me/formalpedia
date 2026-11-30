-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_mean_eq_3a97ab46da25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:14.156543+00:00
-- url     : https://prove2.me/submissions/30973cbb-a9e6-4071-b238-d02675315db0

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
import Theorems.hex_3a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_smul_of_isHomogeneous_2765ce63907e
import Theorems.hex_22.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_gMixed_isHomogeneous_07732417a0fd
import Theorems.hex_a5.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_pair_d210f6879ca8
import Theorems.hex_0a.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurableEmbedding_pair_c8dcc8f74ca4
import Theorems.hex_79.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_exists_isometry_c58898eb265f
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
theorem _root_.solution (k : ℕ) (a : E3) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ *
        eval ![⟪a, (p.1 : E3)⟫_ℝ, ⟪a, (p.2 : E3)⟫_ℝ] (gMixed k) ∂pairMeasure =
      fibreConstant k * ⟪a, a⟫_ℝ ^ (k - 1) := by
  obtain ⟨R, hR⟩ := exists_isometry a
  have key : ∀ n : Sphere2, ⟪a, R (n : E3)⟫_ℝ = ‖a‖ * height n := by
    intro n
    conv_lhs => rw [hR]
    rw [real_inner_smul_left, LinearIsometryEquiv.inner_map_map]
    simp [height, EuclideanSpace.inner_single_left]
  have hvec : ∀ x y : ℝ, ![‖a‖ * x, ‖a‖ * y] = ‖a‖ • ![x, y] := by
    intro x y
    ext i
    fin_cases i <;> simp
  rw [← (measurePreserving_pair R).integral_comp (measurableEmbedding_pair R)]
  simp only [Prod.map_fst, Prod.map_snd, sphereMap_coe, LinearIsometryEquiv.inner_map_map, key,
    hvec, eval_smul_of_isHomogeneous (gMixed_isHomogeneous k)]
  have hpow : ⟪a, a⟫_ℝ ^ (k - 1) = ‖a‖ ^ (2 * k - 2) := by
    rw [real_inner_self_eq_norm_sq, ← pow_mul]
    congr 1
    omega
  rw [hpow, fibreConstant, ← integral_mul_const]
  congr 1
  ext p
  ring
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
