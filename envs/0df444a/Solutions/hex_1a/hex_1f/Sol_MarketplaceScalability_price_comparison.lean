-- Prove2me | solution 1 for MarketplaceScalability.price_comparison
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:50:23.963098+00:00
-- url     : https://prove2.me/submissions/6b380f46-d870-4422-ba16-3320d28487be

import Mathlib
import Definitions.hex_0c.hex_5a.Def_MarketplaceScalability_Model
import Definitions.hex_91.hex_f0.Def_MarketplaceScalability_Params_pi

open MarketplaceScalability Filter Topology

namespace MSRatio

lemma one_sub_pos (M : Model) : 0 < 1 - M.α := by linarith [M.alpha_lt_one]

lemma D_anti (M : Model) : StrictAntiOn M.D M.J := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact M.deriv_D_neg x hx

/-- The image of `J` under `(1 - α) D` is a neighbourhood of each of its points. -/
lemma image_mem_nhds (M : Model) {x : ℝ} (hx : x ∈ M.J) :
    (fun y => (1 - M.α) * M.D y) '' M.J ∈ 𝓝 ((1 - M.α) * M.D x) := by
  set g := fun y => (1 - M.α) * M.D y with hg
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hx
  obtain ⟨a, ha0, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hbq⟩ := exists_between hx.2
  have haJ : a ∈ M.J := ⟨ha0, hax.trans hx.2⟩
  have hbJ : b ∈ M.J := ⟨hx.1.trans hxb, hbq⟩
  have hxJ : x ∈ M.J := hx
  have hga : g x < g a := by
    have := D_anti M haJ hxJ hax
    simp only [hg]; nlinarith [one_sub_pos M]
  have hgb : g b < g x := by
    have := D_anti M hxJ hbJ hxb
    simp only [hg]; nlinarith [one_sub_pos M]
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro y hy
    have hyJ : y ∈ M.J := ⟨ha0.trans_le hy.1, hy.2.trans_lt hbq⟩
    exact ((M.differentiableAt_D y hyJ).continuousAt.const_mul _).continuousWithinAt
  have hsub : Set.Ioo (g b) (g a) ⊆ g '' M.J := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ :=
      intermediate_value_Icc' (hax.trans hxb).le hcont (Set.Ioo_subset_Icc_self hy)
    exact ⟨z, ⟨ha0.trans_le hz.1, hz.2.trans_lt hbq⟩, hzy⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds hgb hga) hsub

lemma q_spec (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    M.q r ∈ M.J ∧ (1 - M.α) * M.D (M.q r) = r := by
  obtain ⟨x, hxJ, hx⟩ := hr
  have hex : ∃ a ∈ M.J, (fun y => (1 - M.α) * M.D y) a = r := ⟨x, hxJ, hx⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- `q` is continuous at every point of the image. -/
lemma q_continuousAt (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    ContinuousAt M.q r := by
  set g := fun y => (1 - M.α) * M.D y with hg
  obtain ⟨hqJ, hqr⟩ := q_spec M hr
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  have hnhds := image_mem_nhds M hqJ
  have hgq : g (M.q r) = r := hqr
  rw [hqr] at hnhds
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hqJ' : M.q r ∈ Set.Ioo 0 M.qbar := hqJ
  -- pick points a < q r < b inside J within ε
  set a := max (M.q r - ε / 2) (M.q r / 2) with ha
  set b := min (M.q r + ε / 2) ((M.q r + M.qbar) / 2) with hb
  have haJ : a ∈ M.J := by
    rw [hJ]; constructor
    · exact lt_of_lt_of_le (by linarith [hqJ'.1]) (le_max_right _ _)
    · exact max_lt (by linarith [hqJ'.2]) (by linarith [hqJ'.1, hqJ'.2])
  have hbJ : b ∈ M.J := by
    rw [hJ]; constructor
    · exact lt_min (by linarith [hqJ'.1]) (by linarith [hqJ'.1, hqJ'.2])
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hqJ'.2])
  have hax : a < M.q r := max_lt (by linarith) (by linarith [hqJ'.1])
  have hxb : M.q r < b := lt_min (by linarith) (by linarith [hqJ'.2])
  have hga : r < g a := by
    have := D_anti M haJ hqJ hax
    rw [← hgq]; simp only [hg]; nlinarith [one_sub_pos M]
  have hgb : g b < r := by
    have := D_anti M hqJ hbJ hxb
    rw [← hgq]; simp only [hg]; nlinarith [one_sub_pos M]
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min δ0 (min (g a - r) (r - g b)), lt_min hδ0 (lt_min (by linarith) (by linarith)), ?_⟩
  intro s hs
  have hs0 : dist s r < δ0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs1 : |s - r| < min (g a - r) (r - g b) :=
    lt_of_lt_of_le hs (min_le_right _ _)
  rw [abs_lt] at hs1
  have hs1a := lt_of_lt_of_le hs1.2 (min_le_left _ _)
  have hs1b : -(r - g b) < s - r := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs1.1
  obtain ⟨hqsJ, hqs⟩ := q_spec M (hball hs0)
  have hgs : g (M.q s) = s := hqs
  have h1 : a < M.q s := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := D_anti M hqsJ haJ h
      have : g a < g (M.q s) := by simp only [hg]; nlinarith [one_sub_pos M]
      linarith
    · rw [h] at hgs; linarith
  have h2 : M.q s < b := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := D_anti M hbJ hqsJ h
      have : g (M.q s) < g b := by simp only [hg]; nlinarith [one_sub_pos M]
      linarith
    · rw [← h] at hgs; linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : M.q r - ε / 2 ≤ a := le_max_left _ _
    linarith
  · have : b ≤ M.q r + ε / 2 := min_le_left _ _
    linarith

lemma q_hasDerivAt (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    HasDerivAt M.q (1 / ((1 - M.α) * deriv M.D (M.q r))) r := by
  obtain ⟨hqJ, hqr⟩ := q_spec M hr
  have hf : HasDerivAt (fun y => (1 - M.α) * M.D y) ((1 - M.α) * deriv M.D (M.q r)) (M.q r) :=
    (M.differentiableAt_D _ hqJ).hasDerivAt.const_mul _
  have hne : (1 - M.α) * deriv M.D (M.q r) ≠ 0 :=
    mul_ne_zero (one_sub_pos M).ne' (M.deriv_D_neg _ hqJ).ne
  have hev : ∀ᶠ y in 𝓝 r, (fun y => (1 - M.α) * M.D y) (M.q y) = y := by
    obtain ⟨x, hxJ, hx⟩ := hr
    have := image_mem_nhds M hxJ
    rw [show (1 - M.α) * M.D x = r from hx] at this
    filter_upwards [this] with y hy using (q_spec M hy).2
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (q_continuousAt M hr) hf hne hev

lemma ratio (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    HasDerivAt (fun r => deriv M.pi r / deriv M.q r)
      (1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p) p ∧
    0 < 1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
  set S := (fun y => (1 - M.α) * M.D y) '' M.J with hS
  have hpS : p ∈ S := by
    obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
    exact ⟨x, hxJ, hx⟩
  have ha := one_sub_pos M
  have hSn : S ∈ 𝓝 p := by
    obtain ⟨x, hxJ, hx⟩ := hpS
    have := image_mem_nhds M hxJ
    rwa [show (1 - M.α) * M.D x = p from hx] at this
  obtain ⟨hqpJ, hqp⟩ := q_spec M hpS
  -- the derivative of q and of π at every point of S
  have hderq : ∀ r ∈ S, deriv M.q r = 1 / ((1 - M.α) * deriv M.D (M.q r)) :=
    fun r hr => (q_hasDerivAt M hr).deriv
  have hpi : ∀ r ∈ S, HasDerivAt M.pi
      (M.α * (M.D (M.q r) * deriv M.q r) + (1 * M.q r + (r - M.c) * deriv M.q r)) r := by
    intro r hr
    obtain ⟨hqJ, -⟩ := q_spec M hr
    have hq := q_hasDerivAt M hr
    rw [← hq.deriv] at hq
    have hR : HasDerivAt (fun y => M.R (M.q y)) (M.D (M.q r) * deriv M.q r) r :=
      (M.hasDerivAt_R _ hqJ).comp r hq
    have h := (hR.const_mul M.α).add (((hasDerivAt_id r).sub_const M.c).mul hq)
    exact h
  -- near p the ratio has a closed form
  set h : ℝ → ℝ := fun r =>
    M.α * M.D (M.q r) + (1 - M.α) * M.q r * deriv M.D (M.q r) + r - M.c with hh
  have heq : (fun r => deriv M.pi r / deriv M.q r) =ᶠ[𝓝 p] h := by
    filter_upwards [hSn] with r hr
    obtain ⟨hqJ, -⟩ := q_spec M hr
    rw [(hpi r hr).deriv, hderq r hr]
    have hD := (M.deriv_D_neg _ hqJ).ne
    simp only [hh]
    field_simp
    ring
  -- derivative of the closed form
  obtain ⟨hqJ, -⟩ := q_spec M hpS
  have hq := q_hasDerivAt M hpS
  rw [← hq.deriv] at hq
  have hD : HasDerivAt (fun r => M.D (M.q r)) (deriv M.D (M.q p) * deriv M.q p) p :=
    (M.differentiableAt_D _ hqJ).hasDerivAt.comp p hq
  have hD' : HasDerivAt (fun r => deriv M.D (M.q r))
      (deriv (deriv M.D) (M.q p) * deriv M.q p) p :=
    (M.differentiableAt_deriv_D _ hqJ).hasDerivAt.comp p hq
  have hhd := ((((hD.const_mul M.α).add ((hq.const_mul (1 - M.α)).mul hD')).add
    (hasDerivAt_id p)).sub_const M.c)
  have hqd : deriv M.q p = 1 / ((1 - M.α) * deriv M.D (M.q p)) := hderq p hpS
  have hDn := (M.deriv_D_neg _ hqJ).ne
  have hval : M.α * (deriv M.D (M.q p) * deriv M.q p) +
      ((1 - M.α) * deriv M.q p * deriv M.D (M.q p) +
        (1 - M.α) * M.q p * (deriv (deriv M.D) (M.q p) * deriv M.q p)) + 1 =
      1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
    rw [hqd]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have := hhd.congr_of_eventuallyEq heq
    rw [← hval]
    convert this using 1
  · have hqneg : deriv M.q p < 0 := by
      rw [hqd]
      exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg ha (M.deriv_D_neg _ hqJ))
    have hq0 : 0 < M.q p := hqJ.1
    have h2 := M.deriv2_D_nonpos _ hqJ
    have : 0 ≤ (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
      have h3 : (1 - M.α) * deriv (deriv M.D) (M.q p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le h2
      have h4 : (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h3 hq0.le
      exact mul_nonneg_of_nonpos_of_nonpos h4 hqneg.le
    have : 0 < 1 / (1 - M.α) := by positivity
    linarith

lemma S_of_Ioc (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    p ∈ (fun y => (1 - M.α) * M.D y) '' M.J := by
  obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
  exact ⟨x, hxJ, hx⟩

lemma q_deriv_neg (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) : deriv M.q p < 0 := by
  have hS := S_of_Ioc M hp
  rw [(q_hasDerivAt M hS).deriv]
  exact div_neg_of_pos_of_neg one_pos
    (mul_neg_of_pos_of_neg (one_sub_pos M) (M.deriv_D_neg _ (q_spec M hS).1))

lemma pi_differentiableAt (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    DifferentiableAt ℝ M.pi p := by
  have hS := S_of_Ioc M hp
  obtain ⟨hqJ, -⟩ := q_spec M hS
  have hq := q_hasDerivAt M hS
  have hR := (M.hasDerivAt_R _ hqJ).comp p hq
  have h : HasDerivAt M.pi _ p := (hR.const_mul M.α).add (((hasDerivAt_id p).sub_const M.c).mul hq)
  exact h.differentiableAt

lemma strict (M : Model) :
    ∀ p₁ ∈ Set.Ioc 0 M.cbar, ∀ p₂ ∈ Set.Ioc 0 M.cbar, ∀ p₃ ∈ Set.Ioc 0 M.cbar,
      p₁ < p₂ → p₂ < p₃ → min (M.pi p₁) (M.pi p₃) < M.pi p₂ := by
  intro p₁ h1 p₂ h2 p₃ h3 h12 h23
  set g : ℝ → ℝ := fun r => deriv M.pi r / deriv M.q r with hg
  have hmono : StrictMonoOn g (Set.Ioc 0 M.cbar) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 M.cbar)
    · intro x hx
      exact (ratio M hx).1.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx' : x ∈ Set.Ioc 0 M.cbar := Set.Ioo_subset_Ioc_self hx
      rw [(ratio M hx').1.deriv]
      exact (ratio M hx').2
  have hsub : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 M.cbar → b ∈ Set.Ioc 0 M.cbar →
      Set.Icc a b ⊆ Set.Ioc 0 M.cbar := fun ha hb => Set.ordConnected_Ioc.out ha hb
  have hcont : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 M.cbar → b ∈ Set.Ioc 0 M.cbar →
      ContinuousOn M.pi (Set.Icc a b) := fun ha hb x hx =>
    (pi_differentiableAt M (hsub ha hb hx)).continuousAt.continuousWithinAt
  have hdiffOn : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 M.cbar → b ∈ Set.Ioc 0 M.cbar →
      DifferentiableOn ℝ M.pi (Set.Ioo a b) := fun ha hb x hx =>
    (pi_differentiableAt M (hsub ha hb (Set.Ioo_subset_Icc_self hx))).differentiableWithinAt
  have hpi_eq : ∀ x ∈ Set.Ioc 0 M.cbar, deriv M.pi x = g x * deriv M.q x := fun x hx =>
    (div_mul_cancel₀ _ (q_deriv_neg M hx).ne).symm
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope M.pi h12 (hcont h1 h2) (hdiffOn h1 h2)
  obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_slope M.pi h23 (hcont h2 h3) (hdiffOn h2 h3)
  have haI : a ∈ Set.Ioc 0 M.cbar := hsub h1 h2 (Set.Ioo_subset_Icc_self ha)
  have hbI : b ∈ Set.Ioc 0 M.cbar := hsub h2 h3 (Set.Ioo_subset_Icc_self hb)
  have hm1 := min_le_left (M.pi p₁) (M.pi p₃)
  have hm3 := min_le_right (M.pi p₁) (M.pi p₃)
  have hda' : deriv M.pi a ≤ 0 := by
    rw [hda]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hdb' : 0 ≤ deriv M.pi b := by
    rw [hdb]; exact div_nonneg (by linarith) (by linarith)
  rw [hpi_eq a haI] at hda'
  rw [hpi_eq b hbI] at hdb'
  have hqa := q_deriv_neg M haI
  have hqb := q_deriv_neg M hbI
  have hga : 0 ≤ g a := by
    by_contra h
    push Not at h
    linarith [mul_pos_of_neg_of_neg h hqa]
  have hgb : g b ≤ 0 := by
    by_contra h
    push Not at h
    linarith [mul_neg_of_pos_of_neg h hqb]
  have := hmono haI hbI (ha.2.trans hb.1)
  linarith

lemma max_unique (M : Model) {ps : ℝ} (hps : ps ≤ M.cbar) {x y : ℝ}
    (hx : x ∈ Set.Ioc 0 ps) (hy : y ∈ Set.Ioc 0 ps) (hmax : IsMaxOn M.pi (Set.Ioc 0 ps) x)
    (hxy : M.pi x ≤ M.pi y) : x = y := by
  have hsub : Set.Ioc 0 ps ⊆ Set.Ioc 0 M.cbar := Set.Ioc_subset_Ioc_right hps
  have hm : (x + y) / 2 ∈ Set.Ioc 0 ps := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hmax' : M.pi ((x + y) / 2) ≤ M.pi x := hmax hm
  rcases lt_trichotomy x y with h | h | h
  · have := strict M x (hsub hx) _ (hsub hm) y (hsub hy) (by linarith) (by linarith)
    rw [min_eq_left hxy] at this
    linarith
  · exact h
  · have := strict M y (hsub hy) _ (hsub hm) x (hsub hx) (by linarith) (by linarith)
    have hle : min (M.pi y) (M.pi x) ≥ M.pi x := le_min hxy le_rfl
    linarith

end MSRatio

open MSRatio

theorem solution (M : Model) {ps : ℝ} (hps : ps ∈ Set.Ioc 0 M.cbar)
    (hcut : M.sellerPayoff ps M.f = M.sellerPayoff M.cown M.F) {pS pN : ℝ}
    (hpS : pS ∈ Set.Ioc 0 ps) (hS : IsMaxOn M.pi (Set.Ioc 0 ps) pS)
    (hpN : pN ∈ Set.Ioc 0 M.cbar) (hN : IsMaxOn M.pi (Set.Ioc 0 M.cbar) pN) :
    pS ≤ pN ∧ (pN ≤ ps → pS = pN) := by
  have hpS' : pS ∈ Set.Ioc 0 M.cbar := Set.Ioc_subset_Ioc_right hps.2 hpS
  have hle : M.pi pS ≤ M.pi pN := hN hpS'
  have key : pN ≤ ps → pS = pN := fun h => max_unique M hps.2 hpS ⟨hpN.1, h⟩ hS hle
  refine ⟨?_, key⟩
  by_contra hlt
  push Not at hlt
  have := key (hlt.le.trans hpS.2)
  linarith
