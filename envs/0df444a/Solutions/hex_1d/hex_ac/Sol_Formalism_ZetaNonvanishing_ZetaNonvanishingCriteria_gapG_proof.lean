-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.gapG_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:17:14.077054+00:00
-- url     : https://prove2.me/submissions/5b3aefde-bb20-432f-adc3-e5b0f4b08bc9

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
import Theorems.hex_9a.hex_a0.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_gap_bound
import Theorems.hex_71.hex_d6.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_kill_of_mem_span
import Theorems.hex_9f.hex_90.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_assoc_pow_valuation
import Theorems.hex_ba.hex_2f.Thm_Formalism_LIFT_lift_LagrangeIdealInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution : GapG := by
  intro ℓ _ V _ _ T c hc a S η b E R₁ R₂ x hab h1 h2 hx1 hx2 hE
  have hdisj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have := Finset.mem_Icc.mp (h1 hj1)
    rcases Finset.mem_union.mp (h2 hj2) with h | h <;> have := Finset.mem_Icc.mp h <;> omega
  have hassoc : ∀ i ∈ R₁, ∀ j ∈ R₁ ∪ R₂, i ≠ j →
      Associated (c i - c j) ((ℓ : ℤ_[ℓ]) ^ padicValInt ℓ (i - j)) := by
    intro i _ j _ hij
    obtain ⟨hne, hv⟩ := hc i j hij
    rw [← hv]
    exact assoc_pow_valuation hne
  have hI := Formalism.LIFT.lift_LagrangeIdealInt ℓ ℤ_[ℓ] R₁ R₂ c hdisj hassoc
  have hkill := kill_of_mem_span T _ _ _ x hI hx1 hx2
  have hle : (R₁.sup fun i => (∑ j ∈ R₂, padicValInt ℓ (i - j)) +
      ∑ j ∈ R₁.erase i, padicValInt ℓ (i - j)) ≤ E := by
    apply Finset.sup_le
    intro j₀ hj₀
    have := (gap_bound ℓ a S η b R₁ R₂ hab h1 h2 j₀ hj₀).trans hE
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, pow_add, mul_comm, mul_smul, hkill, smul_zero]
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
