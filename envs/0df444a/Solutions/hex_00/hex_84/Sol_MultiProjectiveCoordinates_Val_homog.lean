-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:45.078857+00:00
-- url     : https://prove2.me/submissions/c2a04d2e-14be-4701-be51-6cf964ace214

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
import Theorems.hex_c3.hex_8a.Thm_MultiProjectiveCoordinates_Val_mh_mul
import Theorems.hex_46.hex_72.Thm_MultiProjectiveCoordinates_Val_mh_add
import Theorems.hex_60.hex_c6.Thm_MultiProjectiveCoordinates_Val_mh_C
import Theorems.hex_f3.hex_7d.Thm_MultiProjectiveCoordinates_Val_mh_X
import Theorems.hex_50.hex_e1.Thm_MultiProjectiveCoordinates_Val_mh_coordProd
import Theorems.hex_8f.hex_a6.Thm_MultiProjectiveCoordinates_Val_aeval_coordProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace MultiProjectiveCoordinates.Val
theorem _root_.solution (c : ∀ k, ι k) (f : MRing ι) : ∃ d₀ : K → ℕ, ∀ d : K → ℕ, d₀ ≤ d →
    ∃ g : MRing ι, IsMultiHomog g d ∧ ∀ (𝕜 : Type) [Field 𝕜] (z : (Σ k, ι k) → 𝕜),
      (∀ k, z ⟨k, c k⟩ ≠ 0) →
      aeval (fun p : Σ k, ι k => z p / z ⟨p.1, c p.1⟩) f * ∏ k, z ⟨k, c k⟩ ^ d k = aeval z g := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun d _ => ⟨C a * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ d k, ?_, fun 𝕜 _ z _ => ?_⟩⟩
    · have := mh_mul (mh_C (ι := ι) a) (mh_coordProd c d)
      rwa [zero_add] at this
    · rw [map_mul, aeval_coordProd, aeval_C, aeval_C]
  | add p q hp hq =>
    obtain ⟨d1, h1⟩ := hp
    obtain ⟨d2, h2⟩ := hq
    refine ⟨d1 ⊔ d2, fun d hd => ?_⟩
    obtain ⟨g1, hg1, e1⟩ := h1 d (le_sup_left.trans hd)
    obtain ⟨g2, hg2, e2⟩ := h2 d (le_sup_right.trans hd)
    refine ⟨g1 + g2, mh_add hg1 hg2, fun 𝕜 _ z hz => ?_⟩
    rw [map_add, map_add, add_mul, e1 𝕜 z hz, e2 𝕜 z hz]
  | mul_X p n hp =>
    obtain ⟨d1, h1⟩ := hp
    obtain ⟨k0, i0⟩ := n
    refine ⟨d1 + Pi.single k0 1, fun d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d' : K → ℕ, d = d' + Pi.single k0 1 :=
      ⟨d - Pi.single k0 1, (tsub_add_cancel_of_le (le_add_self.trans hd)).symm⟩
    obtain ⟨g1, hg1, e1⟩ := h1 d' (le_of_add_le_add_right hd)
    have hX : IsMultiHomog (X ⟨k0, i0⟩ : MRing ι) (Pi.single k0 1) := mh_X k0 i0
    refine ⟨_, mh_mul hg1 hX, fun 𝕜 _ z hz => ?_⟩
    have e : ∏ k, z ⟨k, c k⟩ ^ (d' + Pi.single k0 1 : K → ℕ) k =
        (∏ k, z ⟨k, c k⟩ ^ d' k) * z ⟨k0, c k0⟩ := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single k0]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [map_mul, map_mul, aeval_X, aeval_X, e, ← e1 𝕜 z hz]
    have := hz k0
    field_simp
end MultiProjectiveCoordinates.Val
