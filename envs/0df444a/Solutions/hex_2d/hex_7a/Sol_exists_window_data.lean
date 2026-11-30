-- Prove2me | solution 1 for exists_window_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:13.673122+00:00
-- url     : https://prove2.me/submissions/2040ded5-de2a-43fd-bd1f-43fb50cf503b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ca.hex_6e.Thm_exists_gap_of_isCompactOperator
public import Theorems.hex_53.hex_f7.Thm_norm_ge_of_gap
public import Theorems.hex_2b.hex_78.Thm_IsAdmissiblePath_isCompactOperator
public import Theorems.hex_60.hex_45.Thm_norm_exp_mul_I_sub_one_le
public import Theorems.hex_8e.hex_eb.Thm_norm_exp_mul_I_sub_exp_mul_I
public import Theorems.hex_b3.hex_2d.Thm_exp_mul_I_ne_one
public import Theorems.hex_7c.hex_dd.Thm_exists_mem_Ioo_not_mem_of_countable

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U) {α : ℝ}
    (heα : exp (α * I) ≠ 1) {t h₀ : ℝ} (hh₀ : 0 < h₀) (hwin : Icc (t - h₀) (t + h₀) ⊆ Ioo 0 b)
    (hfin : {t ∈ Ioo 0 b | ∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x}.Finite)
    [FiniteDimensional ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))] :
    ∃ r > 0, r ≤ h₀ ∧ ∃ δ > 0, δ ≤ Real.pi ∧ ∃ c > 0, ∃ g > 0,
      (∀ u ∈ Icc (t - r) (t + r), ∀ x, c * ‖x‖ ≤ ‖(U u - exp ((α + δ : ℝ) * I) • 1) x‖) ∧
      (∀ x, U (t - r) x = exp (α * I) • x → x = 0) ∧
      (∀ x, U (t + r) x = exp (α * I) • x → x = 0) ∧
      (∀ x ∈ (LinearMap.ker
          ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))ᗮ,
        g * ‖x‖ ≤ ‖(U t - exp (α * I) • 1) x‖) ∧
      ‖exp (δ * I) - 1‖ ≤ g / 8 ∧ ‖U (t + r) - U t‖ ≤ g / 4 := by
  set K₀ := LinearMap.ker ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
    with hK₀
  have htI : t ∈ Ioo 0 b := hwin ⟨by linarith, by linarith⟩
  have htIcc : t ∈ Icc 0 b := Ioo_subset_Icc_self htI
  obtain ⟨η, hη, g, hg, hgap⟩ := exists_gap_of_isCompactOperator (hU.isCompactOperator htIcc)
    heα K₀ (fun v hv => LinearMap.mem_ker.2 hv)
  have hgap0 : ∀ x ∈ K₀ᗮ, g * ‖x‖ ≤ ‖(U t - exp (α * I) • 1) x‖ := fun x hx => by
    simpa using hgap 0 (by simp [hη.le]) x hx
  set δ := min η (min (g / 8) 1) with hδdef
  have hδ0 : 0 < δ := lt_min hη (lt_min (by positivity) one_pos)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδπ : δ ≤ Real.pi := hδ1.trans (by linarith [Real.pi_gt_three])
  have hδg : ‖exp (δ * I) - 1‖ ≤ g / 8 :=
    (norm_exp_mul_I_sub_one_le hδ0.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he1 : ‖exp (α * I)‖ = 1 := by rw [Complex.norm_exp_ofReal_mul_I]
  have heig : ∀ k ∈ K₀, U t k = exp (α * I) • k := fun k hk => by
    have := LinearMap.mem_ker.1 hk
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at this
    exact sub_eq_zero.1 this
  have hlow : ∀ x, min ‖exp (α * I) - exp ((α + δ : ℝ) * I)‖ g * ‖x‖ ≤
      ‖(U t - exp ((α + δ : ℝ) * I) • 1) x‖ :=
    norm_ge_of_gap (hU.unitary t htIcc) he1 K₀ heig hg.le
      (fun x hx => hgap δ (by rw [abs_of_pos hδ0]; exact min_le_left _ _) x hx)
  set d := min ‖exp (α * I) - exp ((α + δ : ℝ) * I)‖ g with hd
  have hd0 : 0 < d := by
    refine lt_min ?_ hg
    rw [norm_exp_mul_I_sub_exp_mul_I, show α + δ - α = δ by ring]
    exact norm_pos_iff.2 (sub_ne_zero.2 (exp_mul_I_ne_one hδ0 (by linarith)))
  -- continuity of `U` at `t`
  have hUt : ContinuousAt U t :=
    hU.contDiff.continuousOn.continuousAt (Icc_mem_nhds htI.1 htI.2)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.continuousAt_iff.1 hUt (min (d / 2) (g / 4))
    (lt_min (by positivity) (by positivity))
  set r' := min (ρ / 2) h₀ with hr'
  have hr'0 : 0 < r' := lt_min (by positivity) hh₀
  have hclose : ∀ u ∈ Icc (t - r') (t + r'), ‖U u - U t‖ < min (d / 2) (g / 4) := by
    intro u hu
    rw [← dist_eq_norm]
    refine hρU ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left (ρ / 2) h₀]
  -- a radius avoiding the finitely many crossing times
  set C := {t ∈ Ioo 0 b | ∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x} with hC
  have hS : ((fun x => x - t) '' C ∪ (fun x => t - x) '' C).Countable :=
    (hfin.image _).countable.union (hfin.image _).countable
  obtain ⟨r, hr, hrS⟩ := exists_mem_Ioo_not_mem_of_countable hS hr'0
  have hrh₀ : r ≤ h₀ := hr.2.le.trans (min_le_right _ _)
  have hsub : Icc (t - r) (t + r) ⊆ Icc (t - r') (t + r') :=
    Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2])
  have hnc : ∀ u, u ∈ Ioo 0 b → u ∉ C → ∀ x, U u x = exp (α * I) • x → x = 0 := by
    intro u hu huC x hx
    by_contra hx0
    exact huC ⟨hu, x, hx0, hx⟩
  refine ⟨r, hr.1, hrh₀, δ, hδ0, hδπ, d / 2, by positivity, g, hg, ?_, ?_, ?_, hgap0, hδg, ?_⟩
  · intro u hu x
    have h1 := hlow x
    have h2 : ‖(U u - U t) x‖ ≤ d / 2 * ‖x‖ :=
      ((U u - U t).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        ((hclose u (hsub hu)).le.trans (min_le_left _ _)) (norm_nonneg _))
    have h3 : (U u - exp ((α + δ : ℝ) * I) • 1) x =
        (U t - exp ((α + δ : ℝ) * I) • 1) x + (U u - U t) x := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    have h4 := norm_sub_norm_le ((U t - exp ((α + δ : ℝ) * I) • 1) x)
      (-(U u - U t) x)
    rw [h3]
    rw [sub_neg_eq_add, norm_neg] at h4
    linarith
  · exact hnc (t - r) (hwin ⟨by linarith, by linarith [hr.1]⟩)
      (fun h => hrS (Or.inr ⟨t - r, h, by ring⟩))
  · exact hnc (t + r) (hwin ⟨by linarith [hr.1], by linarith⟩)
      (fun h => hrS (Or.inl ⟨t + r, h, by ring⟩))
  · exact (hclose (t + r) (hsub ⟨by linarith [hr.1], le_rfl⟩)).le.trans (min_le_right _ _)
