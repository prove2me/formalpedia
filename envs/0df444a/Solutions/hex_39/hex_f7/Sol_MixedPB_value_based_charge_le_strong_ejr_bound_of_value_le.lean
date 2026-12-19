-- Prove2me | solution 1 for MixedPB.value_based_charge_le_strong_ejr_bound_of_value_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:06:15.016487+00:00
-- url     : https://prove2.me/submissions/e350d4d1-29bd-4e7c-ba78-0db87031b4a1

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (vstar : ℝ) (p p' : P)
    (hvp : projectValue I μ p ≤ max (projectValue I μ p') vstar) (N' : Finset (Fin n))
    (h1 : (N' ∩ supporters I p').Nonempty) (h2 : (N' ∩ supporters I p).Nonempty) :
    μ p' / max (projectValue I μ p') vstar ≤
      μ p' * min (I.cost p' / ((N' ∩ supporters I p').card * μ p'))
        (I.cost p / ((N' ∩ supporters I p).card * μ p)) := by
  have hμ' := hμ p'
  have hμp := hμ p
  have hc' := I.cost_pos p'
  have hc := I.cost_pos p
  have hk1 : (0 : ℝ) < (N' ∩ supporters I p').card := by exact_mod_cast h1.card_pos
  have hk2 : (0 : ℝ) < (N' ∩ supporters I p).card := by exact_mod_cast h2.card_pos
  have hs1 : ((N' ∩ supporters I p').card : ℝ) ≤ (supporters I p').card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hs2 : ((N' ∩ supporters I p).card : ℝ) ≤ (supporters I p).card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hv' : 0 < projectValue I μ p' := by
    unfold projectValue; exact div_pos (mul_pos (by linarith) hμ') hc'
  have hv : 0 < projectValue I μ p := by
    unfold projectValue; exact div_pos (mul_pos (by linarith) hμp) hc
  rw [mul_min_of_nonneg _ _ hμ'.le]
  refine le_min ?_ ?_
  · calc μ p' / max (projectValue I μ p') vstar ≤ μ p' / projectValue I μ p' :=
          div_le_div_of_nonneg_left hμ'.le hv' (le_max_left _ _)
      _ = I.cost p' / (supporters I p').card := by
          unfold projectValue; field_simp
      _ ≤ I.cost p' / (N' ∩ supporters I p').card :=
          div_le_div_of_nonneg_left hc'.le hk1 hs1
      _ = μ p' * (I.cost p' / ((N' ∩ supporters I p').card * μ p')) := by
          field_simp
  · calc μ p' / max (projectValue I μ p') vstar ≤ μ p' / projectValue I μ p :=
          div_le_div_of_nonneg_left hμ'.le hv hvp
      _ = μ p' * (I.cost p / ((supporters I p).card * μ p)) := by
          unfold projectValue; field_simp
      _ ≤ μ p' * (I.cost p / ((N' ∩ supporters I p).card * μ p)) := by
          apply mul_le_mul_of_nonneg_left _ hμ'.le
          exact div_le_div_of_nonneg_left hc.le (mul_pos hk2 hμp)
            (mul_le_mul_of_nonneg_right hs2 hμp.le)
