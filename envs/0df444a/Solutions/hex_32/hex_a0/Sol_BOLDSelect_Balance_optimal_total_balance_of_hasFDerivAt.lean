-- Prove2me | solution 1 for BOLDSelect.Balance.optimal_total_balance_of_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:38:44.977373+00:00
-- url     : https://prove2.me/submissions/d911a3e1-9dc9-471b-8653-a12aa497ad15

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (G : (Fin M → ℝ) → Fin M → ℝ)
    (xstar : Fin M) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (P Q : Fin M → ℝ) (hQ : ∀ x, x ≠ xstar → 0 < Q x)
    (hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ => G γ x)
      (P x • ContinuousLinearMap.proj xstar + Q x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G β y ≤ G α x) :
    ∑ x ∈ univ.erase xstar, P x / Q x = 1 := by
  by_contra hS
  set S := ∑ x ∈ univ.erase xstar, P x / Q x with hSdef
  set R := ∑ x ∈ univ.erase xstar, 1 / Q x with hR
  have hS1 : 1 - S ≠ 0 := sub_ne_zero.2 (Ne.symm hS)
  -- the perturbation direction
  set ds : ℝ := -R / (1 - S) with hds
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin M → ℝ, ∀ x, δ x = if x = xstar then ds else (1 - P x * ds) / Q x :=
    ⟨_, fun _ => rfl⟩
  have hδs : δ xstar = ds := by rw [hδ]; simp
  have hδx : ∀ x, x ≠ xstar → δ x = (1 - P x * ds) / Q x := fun x hx => by rw [hδ, if_neg hx]
  have hδsum : ∑ x, δ x = 0 := by
    rw [← add_sum_erase univ δ (mem_univ xstar), hδs,
      sum_congr rfl (fun x hx => hδx x (ne_of_mem_erase hx))]
    have e : ∀ x ∈ univ.erase xstar, (1 - P x * ds) / Q x = 1 / Q x - ds * (P x / Q x) :=
      fun x _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← hR, ← hSdef, hds]
    field_simp; ring
  have hlin : ∀ x, x ≠ xstar → P x * δ xstar + Q x * δ x = 1 := fun x hx => by
    rw [hδs, hδx x hx]; field_simp [(hQ x hx).ne']; ring
  -- each pairwise rate strictly increases along `α + h δ` for small `h > 0`
  have hinc : ∀ x, x ≠ xstar → ∀ᶠ h in 𝓝[>] (0 : ℝ), G α x < G (α + h • δ) x := by
    intro x hx
    have hl : HasDerivAt (fun h : ℝ => α + h • δ) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add α
    have hD' : HasFDerivAt (fun γ => G γ x)
        (P x • ContinuousLinearMap.proj xstar + Q x • ContinuousLinearMap.proj x :
          (Fin M → ℝ) →L[ℝ] ℝ) ((fun h : ℝ => α + h • δ) 0) := by simpa using hD x hx
    have hc := hD'.comp_hasDerivAt (0 : ℝ) hl
    have hval : (P x • ContinuousLinearMap.proj xstar + Q x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) δ = 1 := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact hlin x hx
    rw [hval] at hc
    have ht := hc.tendsto_slope_zero_right
    filter_upwards [ht.eventually (lt_mem_nhds one_pos), self_mem_nhdsWithin] with h h1 h2
    simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul] at h1
    have h2' : 0 < h := h2
    have := (mul_pos_iff_of_pos_left (inv_pos.2 h2')).1 h1
    linarith
  have hposev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z, 0 < (α + h • δ) z := by
    rw [eventually_all]
    intro z
    have hc : ContinuousAt (fun h : ℝ => (α + h • δ) z) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have := hc.eventually (lt_mem_nhds (by simpa using hα z))
    exact this
  have hall : ∀ᶠ h in 𝓝[>] (0 : ℝ), (∀ z, 0 < (α + h • δ) z) ∧
      ∀ x ∈ univ.erase xstar, G α x < G (α + h • δ) x := by
    refine (hposev.filter_mono nhdsWithin_le_nhds).and ?_
    exact (eventually_all_finset _).2 fun x hx => hinc x (ne_of_mem_erase hx)
  obtain ⟨h, ⟨hp, hlt⟩⟩ := hall.exists
  have hsum : ∑ x, (α + h • δ) x = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, hδsum, mul_zero, add_zero, hα1]
  obtain ⟨y, hy, hle⟩ := hopt _ hp hsum
  have := hlt y (mem_erase.2 ⟨hy, mem_univ y⟩)
  have := hle y hy
  linarith


