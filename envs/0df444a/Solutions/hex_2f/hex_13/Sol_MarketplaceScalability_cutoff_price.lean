-- Prove2me | solution 1 for MarketplaceScalability.cutoff_price
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:58:45.363693+00:00
-- url     : https://prove2.me/submissions/1017bace-c0b6-4612-ad90-95532d8ab42e

import Mathlib
import Definitions.hex_0c.hex_5a.Def_MarketplaceScalability_Model

open MarketplaceScalability

theorem sol_ms_foc_output (M : Model) {ct : ℝ} (hct : ct ∈ Set.Ioc 0 M.cbar) (Ft : ℝ) :
    M.q ct ∈ M.J ∧
    (1 - M.α) * M.D (M.q ct) = ct ∧
    IsMaxOn (M.sellerProfit ct Ft) M.J (M.q ct) ∧
    ∀ x ∈ M.J, IsMaxOn (M.sellerProfit ct Ft) M.J x → x = M.q ct := by
  obtain ⟨q0, hq0J, hq0⟩ := M.range_foc ct hct
  have hex : ∃ a ∈ M.J, (fun x => (1 - M.α) * M.D x) a = ct := ⟨q0, hq0J, hq0⟩
  have hqJ : M.q ct ∈ M.J := Function.invFunOn_mem hex
  have hfoc : (1 - M.α) * M.D (M.q ct) = ct := Function.invFunOn_eq hex
  set q := M.q ct with hqdef
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hqJ
  have ha : 0 < 1 - M.α := by linarith [M.alpha_lt_one]
  -- D is strictly decreasing on J
  have hDanti : StrictAntiOn M.D (Set.Ioo 0 M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
    · intro x hx
      exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact M.deriv_D_neg x hx
  set g := M.sellerProfit ct Ft with hg
  have hgd : ∀ x ∈ Set.Ioo 0 M.qbar, HasDerivAt g ((1 - M.α) * M.D x - ct) x := by
    intro x hx
    have h := ((((M.hasDerivAt_R x hx).const_mul (1 - M.α)).sub
      ((hasDerivAt_id x).const_mul ct)).sub_const Ft)
    have hfun : g = fun y => (1 - M.α) * M.R y - ct * id y - Ft := by
      funext y; simp [hg, Params.sellerProfit]
    rw [hfun]
    simpa using h
  have hgc : ContinuousOn g (Set.Ioo 0 M.qbar) := fun x hx =>
    (hgd x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Ioc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
    · exact hgc.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hqJ.2⟩)
    · intro x hx
      rw [interior_Ioc] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hx.1, hx.2.trans hqJ.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hxJ hqJ hx.2
      nlinarith
  have hanti : StrictAntiOn g (Set.Ico q M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico q M.qbar)
    · exact hgc.mono (fun x hx => ⟨lt_of_lt_of_le hqJ.1 hx.1, hx.2⟩)
    · intro x hx
      rw [interior_Ico] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hqJ.1.trans hx.1, hx.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hqJ hxJ hx.1
      nlinarith
  have hstrict : ∀ x ∈ Set.Ioo 0 M.qbar, x ≠ q → g x < g q := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hx.1, h.le⟩ ⟨hqJ.1, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hqJ.2⟩ ⟨h.le, hx.2⟩ h
  have hmax : IsMaxOn g M.J q := by
    intro x hx
    rw [hJ] at hx
    by_cases hxq : x = q
    · rw [hxq]; exact le_refl (g q)
    · exact (hstrict x hx hxq).le
  refine ⟨hJ ▸ hqJ, hfoc, hmax, ?_⟩
  intro x hx hxmax
  rw [hJ] at hx
  by_contra hne
  have h1 := hstrict x hx hne
  have h2 : g q ≤ g x := hxmax (hJ ▸ hqJ)
  linarith

/-- The payoff at any output is at most the payoff at the optimum, for `p ∈ (0, c̄]`. -/
theorem sol_ms_profit_le_payoff (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) (Ft : ℝ)
    {x : ℝ} (hx : x ∈ M.J) : M.sellerProfit p Ft x ≤ M.sellerPayoff p Ft :=
  (sol_ms_foc_output M hp Ft).2.2.1 hx

theorem sol_ms_payoff_strictAnti (M : Model) (Ft : ℝ) :
    StrictAntiOn (fun p => M.sellerPayoff p Ft) (Set.Ioc 0 M.cbar) := by
  intro p₁ h₁ p₂ h₂ h12
  have hqJ := (sol_ms_foc_output M h₂ Ft).1
  have hq0 : 0 < M.q p₂ := hqJ.1
  have hle := sol_ms_profit_le_payoff M h₁ Ft hqJ
  show M.sellerProfit p₂ Ft (M.q p₂) < M.sellerPayoff p₁ Ft
  have : M.sellerProfit p₂ Ft (M.q p₂) < M.sellerProfit p₁ Ft (M.q p₂) := by
    simp only [Params.sellerProfit]; nlinarith
  linarith

/-- Envelope bound: `0 ≤ φ(p₁) − φ(p₂) ≤ (p₂ − p₁) q̄` for `p₁ ≤ p₂` in `(0, c̄]`. -/
theorem sol_ms_payoff_lipschitz (M : Model) (Ft : ℝ) {p₁ p₂ : ℝ}
    (h₁ : p₁ ∈ Set.Ioc 0 M.cbar) (h₂ : p₂ ∈ Set.Ioc 0 M.cbar) :
    |M.sellerPayoff p₁ Ft - M.sellerPayoff p₂ Ft| ≤ M.qbar * |p₁ - p₂| := by
  have hq1 := (sol_ms_foc_output M h₁ Ft).1
  have hq2 := (sol_ms_foc_output M h₂ Ft).1
  have a := sol_ms_profit_le_payoff M h₁ Ft hq2
  have b := sol_ms_profit_le_payoff M h₂ Ft hq1
  have hq1' : M.q p₁ < M.qbar := hq1.2
  have hq2' : M.q p₂ < M.qbar := hq2.2
  have hq1'' : 0 < M.q p₁ := hq1.1
  have hq2'' : 0 < M.q p₂ := hq2.1
  simp only [Params.sellerPayoff, Params.sellerProfit] at a b ⊢
  rw [abs_le]
  rcases le_total p₁ p₂ with h | h
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> nlinarith
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> nlinarith

theorem solution (M : Model) :
    ∃ ps,
      (ps ∈ Set.Ioc 0 M.cbar ∧ M.sellerPayoff ps M.f = M.sellerPayoff M.cown M.F) ∧
      (∀ ps' ∈ Set.Ioc 0 M.cbar,
        M.sellerPayoff ps' M.f = M.sellerPayoff M.cown M.F → ps' = ps) ∧
      M.cown < ps ∧
      ps < M.cbar ∧
      ∀ p ∈ Set.Ioc 0 M.cbar,
        (M.sellerPayoff M.cown M.F ≤ M.sellerPayoff p M.f ↔ p ≤ ps) := by
  set φ := fun p => M.sellerPayoff p M.f with hφ
  set t := M.sellerPayoff M.cown M.F with ht
  have hcown : M.cown ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos, by linarith [M.cown_lt_c, M.c_lt_cbar]⟩
  have hcbar : M.cbar ∈ Set.Ioc 0 M.cbar := ⟨hcown.1.trans_le hcown.2, le_rfl⟩
  have hA : StrictAntiOn φ (Set.Ioc 0 M.cbar) := sol_ms_payoff_strictAnti M M.f
  have hsub : Set.Icc M.cown M.cbar ⊆ Set.Ioc 0 M.cbar :=
    fun x hx => ⟨hcown.1.trans_le hx.1, hx.2⟩
  have hcont : ContinuousOn φ (Set.Icc M.cown M.cbar) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (M.qbar + 1), div_pos hε (by linarith [M.qbar_pos]), ?_⟩
    intro y hy hxy
    rw [Real.dist_eq] at hxy ⊢
    have := sol_ms_payoff_lipschitz M M.f (hsub hy) (hsub hx)
    have h2 : M.qbar * |y - x| ≤ (M.qbar + 1) * |y - x| := by
      nlinarith [abs_nonneg (y - x)]
    have h3 : (M.qbar + 1) * |y - x| < ε := by
      rw [lt_div_iff₀ (by linarith [M.qbar_pos])] at hxy; linarith
    linarith
  have hlow : φ M.cbar < t := M.assumption1_right
  have hhigh : t < φ M.cown := by
    simp only [hφ, ht, Params.sellerPayoff, Params.sellerProfit]
    linarith [M.f_lt_F]
  obtain ⟨ps, hpsI, hpsv⟩ := intermediate_value_Icc' (hcown.2) hcont ⟨hlow.le, hhigh.le⟩
  have hpsC : ps ∈ Set.Ioc 0 M.cbar := hsub hpsI
  have hne1 : ps ≠ M.cown := by rintro rfl; exact absurd hpsv (ne_of_gt hhigh)
  have hne2 : ps ≠ M.cbar := by rintro rfl; exact absurd hpsv (ne_of_lt hlow)
  refine ⟨ps, ⟨hpsC, hpsv⟩, ?_, lt_of_le_of_ne hpsI.1 (Ne.symm hne1),
    lt_of_le_of_ne hpsI.2 hne2, ?_⟩
  · intro ps' hps' h
    exact hA.injOn hps' hpsC (h.trans hpsv.symm)
  · intro p hp
    have : t ≤ φ p ↔ p ≤ ps := by rw [← hpsv]; exact hA.le_iff_ge hpsC hp
    exact this
