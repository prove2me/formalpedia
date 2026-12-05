-- Prove2me | solution 1 for MarketplaceScalability.seller_service_choice
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:57:51.780777+00:00
-- url     : https://prove2.me/submissions/6700eaea-110b-4f93-b281-40df0d497e71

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

theorem solution (M : Model) :
    (0 < M.sellerPayoff M.cbar M.f ∧
      ∀ p ∈ Set.Ioc 0 M.cbar, 0 < M.sellerPayoff p M.f) ∧
    M.sellerPayoff M.cbar M.f < M.sellerPayoff M.cown M.F ∧
    (StrictAntiOn (fun p => M.sellerPayoff p M.f) (Set.Ioc 0 M.cbar) ∧
      ∀ p ∈ Set.Ioc 0 M.cbar, M.sellerPayoff M.cbar M.f ≤ M.sellerPayoff p M.f) ∧
    ∀ p, M.cbar < p → ∀ x ∈ M.J, M.sellerProfit p M.f x < M.sellerPayoff M.cbar M.f := by
  have hcbar : M.cbar ∈ Set.Ioc 0 M.cbar :=
    ⟨by linarith [M.cown_pos, M.cown_lt_c, M.c_lt_cbar], le_rfl⟩
  have hA := sol_ms_payoff_strictAnti M M.f
  have hge : ∀ p ∈ Set.Ioc 0 M.cbar, M.sellerPayoff M.cbar M.f ≤ M.sellerPayoff p M.f :=
    fun p hp => hA.antitoneOn hp hcbar hp.2
  refine ⟨⟨M.assumption1_left, fun p hp => M.assumption1_left.trans_le (hge p hp)⟩,
    M.assumption1_right, ⟨hA, hge⟩, ?_⟩
  intro p hp x hx
  have hx0 : 0 < x := hx.1
  have hle := sol_ms_profit_le_payoff M hcbar M.f hx
  have : M.sellerProfit p M.f x < M.sellerProfit M.cbar M.f x := by
    simp only [Params.sellerProfit]; nlinarith
  linarith
