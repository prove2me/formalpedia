-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.exists_integral_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:02:56.46656+00:00
-- url     : https://prove2.me/submissions/6bbd57ac-569c-4e08-9664-209c1e20655c

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_b0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAll
import Theorems.hex_60.hex_2c.Thm_GlobalTheory_CompanionTheory_PlaneSA_norm_one_coords
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_QNorm_exists_integral_sq_sub_mul_sq_of_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {D B t : v.adicCompletion F} (h2 : Valued.v (2 : v.adicCompletion F) = 1) (hD : Valued.v D = 1)
    (hB : Valued.v B = 1) (ht : t ∈ v.adicCompletionIntegers F) :
    ∃ a₀ ∈ v.adicCompletionIntegers F, ∃ a₁ ∈ v.adicCompletionIntegers F,
      ∃ a₂ ∈ v.adicCompletionIntegers F, ∃ a₃ ∈ v.adicCompletionIntegers F,
        2 * a₀ = t ∧ a₀ ^ 2 - D * a₁ ^ 2 - B * a₂ ^ 2 + D * B * a₃ ^ 2 = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := GlobalTheory.QNorm.exists_integral_sq_sub_mul_sq_of_unit F v D B h2 hD hB
  have ne0 : ∀ {z : v.adicCompletion F}, Valued.v z = 1 → z ≠ 0 := fun hz h0 => by
    rw [h0, map_zero] at hz; exact zero_ne_one hz
  have inv_mem : ∀ {z : v.adicCompletion F}, Valued.v z = 1 → z⁻¹ ∈ v.adicCompletionIntegers F :=
    fun hz => by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hz, inv_one]
  have hDm : D ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hD]
  have hi2 := inv_mem h2
  have hk := norm_one_coords (ne0 h2) (ne0 hD) (ne0 hB) hxy t
  have h0 : t * 2⁻¹ ∈ v.adicCompletionIntegers F := mul_mem ht hi2
  have hm : ((t * 2⁻¹) ^ 2 - 1) * D⁻¹ ∈ v.adicCompletionIntegers F :=
    mul_mem (sub_mem (pow_mem h0 2) (one_mem _)) (inv_mem hD)
  have hc := mul_mem (sub_mem hm (one_mem _)) hi2
  exact ⟨_, h0, _, mul_mem (add_mem (one_mem _) hm) hi2, _,
    neg_mem (mul_mem (mul_mem (mul_mem hc hy) hDm) (inv_mem hB)), _,
    mul_mem (mul_mem hc hx) (inv_mem hB), by rw [mul_comm t, ← mul_assoc,
      mul_inv_cancel₀ (ne0 h2), one_mul], hk⟩
end GlobalTheory.CompanionTheory.PlaneSA
