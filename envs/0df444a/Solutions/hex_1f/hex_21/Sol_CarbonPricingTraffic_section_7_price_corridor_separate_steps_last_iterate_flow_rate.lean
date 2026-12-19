-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_last_iterate_flow_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:17:14.009981+00:00
-- url     : https://prove2.me/submissions/7a6a1b95-aebf-4947-9e9a-40afd1de905a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
import Theorems.hex_93.hex_73.Thm_CarbonPricingTraffic_section_7_price_corridor_last_iterate_flow_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * (α * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ^ 2 ≤
      24 * (∑ j, (lam 0 j - ls j) ^ 2 / w j) ^ 2 := by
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
  intro n
  have h := section_7_price_corridor_last_iterate_flow_rate N τ μ hμ hsm
    (fun j ip => s j * g j ip) (fun j => s j * B j)
    (fun l => xs (fun j => s j * l j))
    (fun l hl => by
      rw [hWE]; exact hxs _ fun j => mul_nonneg (hs0 j).le (hl j))
    (fun j => ls j / s j) xstar
    (by rw [hWE, hsl]; exact hxstar)
    (fun j => lo j / s j) (fun j => hi j / s j) (fun j => div_nonneg (hlo j) (hs0 j).le)
    (fun j => ⟨div_le_div_of_nonneg_right (hlsb j).1 (hs0 j).le,
      div_le_div_of_nonneg_right (hlsb j).2 (hs0 j).le⟩)
    (fun j hj => by
      rw [hG]
      exact mul_le_mul_of_nonneg_left (hup j ((div_lt_div_iff_of_pos_right (hs0 j)).1 hj)) (hs0 j).le)
    (fun j hj => by
      rw [hG]
      exact mul_le_mul_of_nonneg_left (hdown j ((div_lt_div_iff_of_pos_right (hs0 j)).1 hj)) (hs0 j).le)
    α hα
    (by
      have e : ∑ j, ∑ ip, (s j * g j ip) ^ 2 = ∑ j, w j * ∑ ip, g j ip ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ip _ => by rw [← hss j]; ring
      rw [e]; exact hαC)
    (fun k j => lam k j / s j) (fun j => div_nonneg (h0 j) (hs0 j).le)
    (fun k j => by
      simp only [hsl]
      rw [hG, hstep k j, ← min_div_div_right (hs0 j).le, ← max_div_div_right (hs0 j).le]
      congr 2
      rw [← hss j]; field_simp [hsne j])
    n
  simp only [hsl] at h
  have e : ∑ j, (lam 0 j / s j - ls j / s j) ^ 2 = ∑ j, (lam 0 j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => by rw [← hss j]; field_simp [hsne j]
  rw [e] at h
  exact h
