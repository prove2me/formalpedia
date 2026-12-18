-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_countable_ambiguity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:26:30.759222+00:00
-- url     : https://prove2.me/submissions/568a71a7-ccef-4edd-bda4-5228b9532adb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    Set.Countable {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t,
      N.G1 g0 x ≠ N.G1 g0 y} := by
  set S := {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t, N.G1 g0 x ≠ N.G1 g0 y}
  -- a rational strictly between two total externalities at the same price
  have key : ∀ t ∈ S, ∃ q : ℚ, (∃ x ∈ N.WE1 τ g0 t, (q : ℝ) < N.G1 g0 x) ∧
      (∃ y ∈ N.WE1 τ g0 t, N.G1 g0 y < q) := by
    rintro t ⟨-, x, hx, y, hy, hne⟩
    rcases hne.lt_or_gt with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, ⟨y, hy, hq2⟩, ⟨x, hx, hq1⟩⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, ⟨x, hx, hq2⟩, ⟨y, hy, hq1⟩⟩
  choose f hf using key
  -- the rationals strictly decrease in the price
  have hdec : ∀ (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S), s < t → (f t ht : ℝ) < f s hs := by
    intro s t hs ht hst
    obtain ⟨-, ⟨ys, hys, hys'⟩⟩ := hf s hs
    obtain ⟨⟨xt, hxt, hxt'⟩, -⟩ := hf t ht
    have := (lemma_4_1 N τ Φ hΦ g0 hg0 s t hs.1 hst ys xt hys hxt).1
    linarith
  have hinj : Function.Injective fun p : S => f p.1 p.2 := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    simp only at hst
    by_contra hne
    have hne' : s ≠ t := fun h => hne (Subtype.ext h)
    rcases hne'.lt_or_gt with h | h
    · have := hdec s t hs ht h
      rw [hst] at this; exact lt_irrefl _ this
    · have := hdec t s ht hs h
      rw [hst] at this; exact lt_irrefl _ this
  exact Set.countable_coe_iff.1 hinj.countable
