-- Prove2me | solution 1 for GlobalTheory.IwKInt.integral_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:42:09.340421+00:00
-- url     : https://prove2.me/submissions/d41765a9-b854-4d2b-bbca-30216c86c325

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
import Theorems.hex_64.hex_4d.Thm_GlobalTheory_IwKInt_lintegral_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.IwKInt
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Q K : Subgroup G}
    (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G)) (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k)
    [LocallyCompactSpace Q] (κ : Measure K) [κ.IsHaarMeasure] {F : G → ℂ} (hF : Continuous F)
    (law : ∀ (q : Q) x, F (q * x) = ((modularCharacterFun q : ℝ) : ℂ) * F x) (g : G) :
    ∫ k, F (k.1 * g) ∂κ = ∫ k, F k.1 ∂κ := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hi : ∀ g, Integrable (fun k : K => F (k.1 * g)) κ := fun g =>
    (hF.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun k : K => F k.1) κ := by simpa using hi 1
  have h1 : ∀ L : ℂ →L[ℝ] ℝ, ∫⁻ k, ENNReal.ofReal (L (F (k.1 * g))) ∂κ = ∫⁻ k, ENNReal.ofReal (L (F k.1)) ∂κ :=
    fun L => lintegral_K μ hQ hK hQK κ (F := fun x => ENNReal.ofReal (L (F x)))
      (L.continuous.comp hF).measurable.ennreal_ofReal (fun q x => by
        simp only [law]
        rw [← Complex.real_smul, map_smul, smul_eq_mul, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal]) g
  have h2 : ∀ L : ℂ →L[ℝ] ℝ, L (∫ k, F (k.1 * g) ∂κ) = L (∫ k, F k.1 ∂κ) := fun L => by
    rw [← L.integral_comp_comm (hi g), ← L.integral_comp_comm hi1,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp (hi g)),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp hi1)]
    have := h1 (-L)
    simp only [ContinuousLinearMap.neg_apply] at this
    rw [h1 L, this]
  exact Complex.ext (h2 Complex.reCLM) (h2 Complex.imCLM)
end GlobalTheory.IwKInt
