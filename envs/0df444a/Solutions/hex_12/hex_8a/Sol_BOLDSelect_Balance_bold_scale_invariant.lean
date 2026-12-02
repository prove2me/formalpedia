-- Prove2me | solution 1 for BOLDSelect.Balance.bold_scale_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:30:36.547692+00:00
-- url     : https://prove2.me/submissions/8e2160ea-4f9f-4bca-a78d-690aaaea1e59

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ)
    (θ : Fin M → ℝ) (k : ℕ) (hk : 0 < k) :
    (∀ x y, root Fam (fun z => k * N z) θ x y = root Fam N θ x y) ∧
    (∀ x y, gammaRate Fam (fun z => k * N z) θ x y = (k : ℝ≥0∞) * gammaRate Fam N θ x y) ∧
    (∀ b, balanceSum Fam (fun z => k * N z) θ b = balanceSum Fam N θ b) ∧
    (∀ c, BOLDChoice Fam (fun z => k * N z) θ c ↔ BOLDChoice Fam N θ c) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hroot : ∀ x y, root Fam (fun z => k * N z) θ x y = root Fam N θ x y := by
    intro x y
    have hiff : ∀ u, ((k : ℝ) * N x) * rateD Fam x u (θ x) + ((k : ℝ) * N y) * rateD Fam y u (θ y) = 0
        ↔ (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 := by
      intro u
      constructor
      · intro h
        have : (k : ℝ) * ((N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y)) = 0 := by
          rw [← h]; ring
        exact (mul_eq_zero.1 this).resolve_left hk'.ne'
      · intro h
        calc ((k : ℝ) * N x) * rateD Fam x u (θ x) + ((k : ℝ) * N y) * rateD Fam y u (θ y)
            = (k : ℝ) * ((N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y)) := by ring
          _ = 0 := by rw [h, mul_zero]
    have key : ∀ (P Q : ℝ → Prop) (d : ℝ), P = Q →
        @dite ℝ (∃ u, P u) (Classical.propDecidable _) (fun h => h.choose) (fun _ => d) =
        @dite ℝ (∃ u, Q u) (Classical.propDecidable _) (fun h => h.choose) (fun _ => d) := by
      intro P Q d h; subst h; rfl
    unfold root
    exact key _ _ _ (funext fun u => propext (by push_cast; rw [hiff]))
  have hgam : ∀ x y, gammaRate Fam (fun z => k * N z) θ x y = (k : ℝ≥0∞) * gammaRate Fam N θ x y := by
    intro x y
    unfold gammaRate
    rw [hroot]
    push_cast
    ring
  have hbal : ∀ b, balanceSum Fam (fun z => k * N z) θ b = balanceSum Fam N θ b := by
    intro b
    unfold balanceSum
    simp only [hroot]
  refine ⟨hroot, hgam, hbal, fun c => ?_⟩
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hkt : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  unfold BOLDChoice
  simp only [hbal, hgam, Nat.mul_le_mul_left_iff hk, ENNReal.mul_le_mul_iff_right hk0 hkt]


