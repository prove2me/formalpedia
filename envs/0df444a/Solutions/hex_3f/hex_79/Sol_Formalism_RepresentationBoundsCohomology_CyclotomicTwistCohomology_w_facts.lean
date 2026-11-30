-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.w_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:58:28.142689+00:00
-- url     : https://prove2.me/submissions/4364cffe-96e4-4153-a515-6f93cb81e566

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Theorems.hex_7a.hex_4d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_genM
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] (R : Setup ℓ) {r M0 h0 : ℕ} (F : R.Facts r M0 h0) :
    PadicInt.valuation ((R.w : ℤ_[ℓ]) - 1) = mOf ℓ R.s (M0 + h0) ∧ 1 ≤ mOf ℓ R.s (M0 + h0) ∧
      2 ≤ mOf ℓ R.s (M0 + h0) ∧ (ℓ : ℤ_[ℓ]) ^ 2 ∣ (R.w : ℤ_[ℓ]) - 1 := by
  obtain ⟨h1, h2, h3, _⟩ := genM ℓ (R.χ R.γ) R.s (M0 + h0) F.s1 F.s2 F.valγ
  have hw : R.w = (R.χ R.γ) ^ (ℓ ^ (R.s + n0 ℓ (M0 + h0) + 1)) := by
    unfold Setup.w
    rw [F.pg, map_pow]
  rw [← hw] at h1
  refine ⟨h1, h2, h3, ?_⟩
  by_cases h0' : (R.w : ℤ_[ℓ]) - 1 = 0
  · rw [h0']; exact dvd_zero _
  · rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ h0', h1]
    exact h3
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
