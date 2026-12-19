-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_revenue_maximizing_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:56:36.533284+00:00
-- url     : https://prove2.me/submissions/c4717598-7336-4199-9518-cf8cf6584ba0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_fe.hex_a8.Thm_CarbonPricingTraffic_section_6_2_emission_curve_continuous
import Theorems.hex_60.hex_ba.Thm_CarbonPricingTraffic_section_7_carbon_revenue_laffer

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ht0 : ∀ e, 0 ≤ t e 0)
    (ge : E → ℝ) (hge : ∀ e, 0 ≤ ge e) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    (∀ i, ∃ p : N.P i, g0 ⟨i, p⟩ = 0) →
    ∃ ts : ℝ, 0 ≤ ts ∧ (N.WE1 τ g0 ts).Nonempty ∧
      ∀ l : ℝ, 0 ≤ l → ∀ x ∈ N.WE1 τ g0 l, ∀ xs ∈ N.WE1 τ g0 ts,
        l * N.G1 g0 x ≤ ts * N.G1 g0 xs := by
  intro load τ g0 hclean
  obtain ⟨Γ, Θ, hΓc, -, -, hWE⟩ := section_6_2_emission_curve_continuous N uses t hcont hmono ge
  set D := ∑ i, N.d i
  have hload : ∀ x ∈ N.feasible, ∀ e, 0 ≤ load x e ∧ load x e ≤ D := by
    intro x hx e
    refine ⟨Finset.sum_nonneg fun ip _ => hx.1 ip, ?_⟩
    calc load x e ≤ ∑ ip, x ip :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ip _ _ => hx.1 ip
      _ = D := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hx.2 i
  have hC : ∀ e, ∃ C, ∀ y ∈ Set.Icc (0 : ℝ) D, ‖t e y‖ ≤ C := fun e =>
    isCompact_Icc.exists_bound_of_continuousOn (hcont e).continuousOn
  choose C hCb using hC
  set M := ∑ e, |C e|
  have hM : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ τ x ip ∧ τ x ip ≤ M := by
    intro x hx ip
    constructor
    · refine Finset.sum_nonneg fun e _ => ?_
      exact (ht0 e).trans ((hmono e).monotone (hload x hx e).1)
    · calc τ x ip ≤ ∑ e ∈ Finset.univ.filter (uses ip), |C e| := by
            refine Finset.sum_le_sum fun e _ => ?_
            have h := hCb e (load x e) ⟨(hload x hx e).1, (hload x hx e).2⟩
            rw [Real.norm_eq_abs] at h
            exact (le_abs_self _).trans (h.trans (le_abs_self _))
        _ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun e _ _ => abs_nonneg _
  have hg0 : ∀ ip, 0 ≤ g0 ip := fun ip => Finset.sum_nonneg fun e _ => hge e
  obtain ⟨⟨t₀, ht₀, hthr⟩, -, -⟩ := section_7_carbon_revenue_laffer N τ M hM g0 hg0
  have hm0 : ∀ i, Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩) = 0 := by
    intro i
    obtain ⟨p, hp⟩ := hclean i
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ p)).trans_eq hp)
      (Finset.le_inf' _ _ fun q _ => hg0 _)
  have hzero : ∀ l, t₀ ≤ l → ∀ x ∈ N.WE1 τ g0 l, N.G1 g0 x = 0 := by
    intro l hl x hx
    rw [(hthr l hl x hx).2]
    exact Finset.sum_eq_zero fun i _ => by simp only [hm0 i, mul_zero]
  have hrc : Continuous fun l : ℝ => l * Γ l := continuous_id.mul hΓc
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 ht₀) hrc.continuousOn
  have hr0 : 0 ≤ ts * Γ ts := by
    have : (0 : ℝ) * Γ 0 ≤ ts * Γ ts := hmax (Set.left_mem_Icc.2 ht₀)
    simpa using this
  refine ⟨ts, hts.1, (hWE ts).1, fun l hl x hx xs hxs => ?_⟩
  rw [((hWE ts).2 xs hxs).1]
  rcases le_or_gt l t₀ with h | h
  · rw [((hWE l).2 x hx).1]
    exact hmax ⟨hl, h⟩
  · rw [hzero l h.le x hx, mul_zero]
    exact hr0
