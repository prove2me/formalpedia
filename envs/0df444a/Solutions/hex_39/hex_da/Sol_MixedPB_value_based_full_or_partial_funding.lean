-- Prove2me | solution 1 for MixedPB.value_based_full_or_partial_funding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:47:39.488932+00:00
-- url     : https://prove2.me/submissions/5a0a51c2-27ba-48b2-936c-927a04bc03ad

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (vstar : ℝ) (p : P) :
    (vstar ≤ projectValue I μ p →
      μ p / max (projectValue I μ p) vstar = I.cost p / (supporters I p).card ∧
      ∑ _i ∈ supporters I p, μ p / max (projectValue I μ p) vstar = I.cost p) ∧
    (projectValue I μ p < vstar →
      ∑ _i ∈ supporters I p, μ p / max (projectValue I μ p) vstar < I.cost p) := by
  have hN : (0 : ℝ) < (supporters I p).card := by
    exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
  have hc := I.cost_pos p
  have hm := hμ p
  have hv : 0 < projectValue I μ p := by unfold projectValue; positivity
  have key : μ p / projectValue I μ p = I.cost p / (supporters I p).card := by
    unfold projectValue; field_simp
  refine ⟨fun hle => ⟨by rw [max_eq_left hle, key], ?_⟩, fun hlt => ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, max_eq_left hle, key]; field_simp
  · rw [Finset.sum_const, nsmul_eq_mul, max_eq_right hlt.le]
    have h1 : μ p / vstar < μ p / projectValue I μ p := div_lt_div_of_pos_left hm hv hlt
    rw [key] at h1
    calc ((supporters I p).card : ℝ) * (μ p / vstar)
        < (supporters I p).card * (I.cost p / (supporters I p).card) :=
          mul_lt_mul_of_pos_left h1 hN
      _ = I.cost p := by field_simp
