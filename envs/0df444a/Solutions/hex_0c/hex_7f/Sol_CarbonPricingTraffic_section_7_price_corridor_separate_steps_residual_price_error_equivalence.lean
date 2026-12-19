-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_residual_price_error_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:30:29.491506+00:00
-- url     : https://prove2.me/submissions/58a907b3-bfd2-4d97-85ca-2f5c1b35ccf3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
import Theorems.hex_5b.hex_7e.Thm_CarbonPricingTraffic_section_7_price_corridor_residual_price_error_equivalence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hint : ∀ j, lo j < ls j ∧ ls j < hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ≤
        Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ∧
      μ * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ≤
        (∑ j, w j * ∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) := by
  set s : J → ℝ := fun j => Real.sqrt (w j) with hs
  have hs0 : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (hw j)
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs0 j).ne'
  have hss : ∀ j, s j * s j = w j := fun j => Real.mul_self_sqrt (hw j).le
  have hres := fun l => price_unit_rescaling_invariance N τ g s hsne l
  have hWE : ∀ l : J → ℝ, N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) l =
      N.WE τ (Inst.constExt g) (fun j => s j * l j) := by
    intro l
    have e : l = fun j => (s j * l j) / s j := funext fun j => by field_simp [hsne j]
    conv_lhs => rw [e]
    exact (hres _).1
  have hG : ∀ j x, Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x =
      s j * Inst.totalExt (Inst.constExt g) j x := (hres ls).2
  have hsl : ∀ l : J → ℝ, (fun j => s j * (l j / s j)) = l := fun l =>
    funext fun j => by field_simp [hsne j]
  have eC : ∑ j, ∑ ip, (s j * g j ip) ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
  have h := section_7_price_corridor_residual_price_error_equivalence N τ μ hμ hsm
    (fun j ip => s j * g j ip) (fun j => s j * B j)
    (fun l => xs (fun j => s j * l j))
    (fun l hl => by
      rw [hWE]; exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun j => ls j / s j) xstar
    (by rw [hWE, hsl]; exact hxstar)
    (fun j => lo j / s j) (fun j => hi j / s j)
    (fun j => ⟨div_lt_div_of_pos_right (hint j).1 (hs0 j),
      div_lt_div_of_pos_right (hint j).2 (hs0 j)⟩)
    (fun j hj => by
      rw [hG]
      exact mul_le_mul_of_nonneg_left (hup j ((div_lt_div_iff_of_pos_right (hs0 j)).1 hj)) (hs0 j).le)
    (fun j hj => by
      rw [hG]
      exact mul_le_mul_of_nonneg_left (hdown j ((div_lt_div_iff_of_pos_right (hs0 j)).1 hj)) (hs0 j).le)
    κ
    (fun l hl => by
      have e1 : ∑ j, (l j - ls j / s j) * (Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j
          (xs (fun j => s j * l j)) - Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j xstar) =
          ∑ j, (s j * l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs (fun j => s j * l j)) -
            Inst.totalExt (Inst.constExt g) j xstar) :=
        Finset.sum_congr rfl fun j _ => by rw [hG, hG]; field_simp [hsne j]
      have e2 : ∑ j, (l j - ls j / s j) ^ 2 = ∑ j, (s j * l j - ls j) ^ 2 / w j :=
        Finset.sum_congr rfl fun j _ => by rw [← hss j]; field_simp [hsne j]
      rw [e1, e2]
      exact hκ _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun j => l j / s j) (fun j => div_nonneg (hl j) (hs0 j).le)
  simp only [hsl, hG] at h
  have e1 : ∑ j, (l j / s j - ls j / s j) ^ 2 = ∑ j, (l j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => by rw [← hss j]; field_simp [hsne j]
  have e2 : ∑ j, (s j * Inst.totalExt (Inst.constExt g) j (xs l) - s j * B j) ^ 2 =
      ∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [← hss j]; ring
  rw [e1, e2, eC] at h
  exact h
