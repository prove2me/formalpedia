-- Prove2me | solution 1 for PlatformEntry.Regimes.eq6_eq7_closed_forms
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:02.815476+00:00
-- url     : https://prove2.me/submissions/f10ec0c7-e184-4c7d-9766-21cd8a32135a

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes Filter Topology

namespace EntryProfit

private def den (f β : ℝ) : ℝ := 4 - β * (β * (1 + f))
private def coeff (f β : ℝ) : ℝ := 4 * f + β ^ 2 * (1 - f ^ 2)
private noncomputable def platformQ (f β A t x : ℝ) : ℝ := (A + t - β * (1 + f) * x) / 2

variable {δ f β K A t x y : ℝ}

private lemma fee_bound (hb : InBox δ f β) : β * (1 + f) < 2 := by
  obtain ⟨_, _, hf, hf', _, hb'⟩ := hb
  nlinarith

private lemma den_bounds (hb : InBox δ f β) :
    2 < den f β ∧ 2 * (2 - β) ≤ den f β := by
  have h := fee_bound hb
  obtain ⟨_, _, hf, _, hβ, hβ'⟩ := hb
  unfold den
  have h0 : 0 ≤ β * (1 + f) := by positivity
  constructor
  · linarith only [h, mul_le_mul_of_nonneg_right hβ' h0]
  · linarith only [mul_le_mul_of_nonneg_left h.le hβ]

private lemma platform_pos (hb : InBox δ f β) (hA : 0 < A) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hx' : 2 * x ≤ A + t) : 0 < A + t - β * (1 + f) * x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, mul_zero, sub_zero]
    positivity
  · exact sub_pos.mpr ((mul_lt_mul_of_pos_right (fee_bound hb) h).trans_le hx')

private lemma quadratic_br {c : ℝ} (hx : 0 ≤ x)
    (h : ∀ z : ℝ, 0 ≤ z → z * (c - z) ≤ x * (c - x)) :
    c ≤ 2 * x ∧ (0 < x → c = 2 * x) := by
  rcases le_or_gt 0 c with hc | hc
  · have hs : (c - 2 * x) ^ 2 = 0 := by
      nlinarith only [sq_nonneg (c - 2 * x), h (c / 2) (by positivity)]
    have he := sq_eq_zero_iff.mp hs
    exact ⟨by linarith, fun _ => by linarith⟩
  · refine ⟨by linarith, fun hpos => ?_⟩
    have hneg := mul_neg_of_pos_of_neg hpos (show c - x < 0 by linarith)
    linarith only [hneg, h 0 le_rfl]

private lemma platform_form (δ f β K A t x y : ℝ) :
    platformPayoffE δ f β K A t x y =
      x * (A + δ * t - x) * f + y * (A + t - β * (1 + f) * x - y) - t ^ 2 / 2 - K := by
  unfold platformPayoffE priceS priceP
  ring

private lemma quantity_conditions (hb : InBox δ f β) (hA : 0 < A) (ht : 0 ≤ t)
    (hq : IsQuantityEq δ f β K A t x y) :
    0 ≤ x ∧ y = platformQ f β A t x ∧
    (2 - β) * A + (2 * δ - β) * t ≤ den f β * x ∧
    (0 < x → (2 - β) * A + (2 * δ - β) * t = den f β * x) := by
  obtain ⟨hx, hy, hs, hp⟩ := hq
  have hs' := quadratic_br (c := A + δ * t - β * y) hx (by
    intro z hz
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hb.2.2.2.1)).mp
    have h := hs ⟨z, hz⟩
    change sellerPayoffE δ f β A t z y ≤ sellerPayoffE δ f β A t x y at h
    unfold sellerPayoffE priceS at h
    linarith only [h])
  have hp' := quadratic_br (c := A + t - β * (1 + f) * x) hy (by
    intro z hz
    have h := hp ⟨z, hz⟩
    change platformPayoffE δ f β K A t x z ≤ platformPayoffE δ f β K A t x y at h
    rw [platform_form, platform_form] at h
    linarith only [h])
  have hbound : 2 * x ≤ A + t := by
    rcases hx.eq_or_lt with h | h
    · linarith
    · linarith only [hs'.2 h, mul_nonneg hb.2.2.2.2.1 hy, mul_le_mul_of_nonneg_right hb.2.1 ht]
  have hy' : 0 < y := by
    linarith only [hp'.1, platform_pos hb hA ht hx hbound]
  have hY : y = platformQ f β A t x := by
    unfold platformQ
    linarith only [hp'.2 hy']
  refine ⟨hx, hY, ?_, ?_⟩
  · rw [hY] at hs'
    unfold den
    unfold platformQ at hs'
    linarith only [hs'.1]
  · intro h
    rw [hY] at hs'
    unfold den
    unfold platformQ at hs'
    linarith only [hs'.2 h]

private lemma price_on_line
    (hl : (2 - β) * A + (2 * δ - β) * t = den f β * x) :
    priceS δ β A t x (platformQ f β A t x) = x := by
  unfold den at hl
  unfold priceS platformQ
  linarith only [hl]

private lemma quantity_on_line (hb : InBox δ f β) (hA : 0 < A) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hl : (2 - β) * A + (2 * δ - β) * t = den f β * x) :
    IsQuantityEq δ f β K A t x (platformQ f β A t x) := by
  have hbound : 2 * x ≤ A + t := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 - β by linarith [hb.2.2.2.2.2])).mp
    linarith only [hl, mul_le_mul_of_nonneg_right (den_bounds hb).2 hx,
      mul_le_mul_of_nonneg_right hb.2.1 ht]
  have hy : 0 ≤ platformQ f β A t x :=
    div_nonneg (platform_pos hb hA ht hx hbound).le (by norm_num)
  refine ⟨hx, hy, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    change sellerPayoffE δ f β A t z (platformQ f β A t x) ≤
      sellerPayoffE δ f β A t x (platformQ f β A t x)
    have he := price_on_line hl
    have hz' : priceS δ β A t z (platformQ f β A t x) = 2 * x - z := by
      unfold priceS at he ⊢
      linarith only [he]
    unfold sellerPayoffE
    rw [hz', he]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hb.2.2.2.1.le)
    nlinarith only [sq_nonneg (x - z)]
  · rintro ⟨z, hz⟩
    change platformPayoffE δ f β K A t x z ≤ platformPayoffE δ f β K A t x (platformQ f β A t x)
    rw [platform_form, platform_form]
    unfold platformQ
    linarith only [sq_nonneg (z - (A + t - β * (1 + f) * x) / 2)]

-- A strictly excluded seller would let the platform reduce effort to the cutoff.
private lemma entry_on_line (hb : InBox δ f β) (hA : 0 < A)
    (heq : IsEntryEq δ f β K A t x y) :
    0 ≤ x ∧ y = platformQ f β A t x ∧ (2 - β) * A + (2 * δ - β) * t = den f β * x := by
  obtain ⟨ht, hq, opt⟩ := heq
  obtain ⟨hx, hy, hl, he⟩ := quantity_conditions hb hA ht hq
  refine ⟨hx, hy, ?_⟩
  rcases hx.eq_or_lt with hx0 | hx'
  · subst x
    rw [mul_zero] at hl ⊢
    apply le_antisymm hl
    by_contra! hs
    have hu : 0 < 2 - β := by linarith [hb.2.2.2.2.2]
    have hv : 0 < β - 2 * δ := by
      by_contra! h
      linarith only [hs, mul_pos hu hA, mul_nonneg (sub_nonneg.mpr h) ht]
    let r := (2 - β) * A / (β - 2 * δ)
    have hr : (2 - β) * A + (2 * δ - β) * r = den f β * 0 := by
      have h : r * (β - 2 * δ) = (2 - β) * A := div_mul_cancel₀ _ hv.ne'
      linarith only [h]
    have hrA : A ≤ r := by
      apply (le_div_iff₀ hv).mpr
      exact (mul_comm A _).le.trans (mul_le_mul_of_nonneg_right
        (by linarith [hb.1, hb.2.2.2.2.2]) hA.le)
    have hrt : r < t := by
      apply (div_lt_iff₀ hv).mpr
      linarith only [hs]
    have hr0 := hA.le.trans hrA
    have h := opt r 0 _ hr0 (quantity_on_line hb hA hr0 le_rfl hr)
    rw [hy, platform_form, platform_form] at h
    unfold platformQ at h
    linarith only [h, mul_pos (sub_pos.mpr hrt) (show 0 < t + r - 2 * A by linarith)]
  · exact he hx'

-- Four times platform profit net of the fixed-cost term, along the quantity line.
private def value (f β A t x : ℝ) : ℝ :=
  (A + t) ^ 2 - 2 * β * (A + t) * x + coeff f β * x ^ 2 - 2 * t ^ 2

private def slope (δ f β A t x : ℝ) : ℝ :=
  den f β * (A - t - β * x) + (2 * δ - β) * (coeff f β * x - β * (A + t))

private lemma value_on_line
    (hl : (2 - β) * A + (2 * δ - β) * t = den f β * x) :
    4 * (platformPayoffE δ f β K A t x (platformQ f β A t x) + K) = value f β A t x := by
  unfold platformPayoffE
  rw [price_on_line hl]
  unfold priceP platformQ value coeff
  ring

private lemma curvature (δ f β : ℝ) :
    2 * D δ f β = den f β ^ 2 + 2 * β * den f β * (2 * δ - β) -
      coeff f β * (2 * δ - β) ^ 2 := by
  unfold D den coeff
  ring

private lemma slope_identity
    (hl : (2 - β) * A + (2 * δ - β) * t = den f β * x) :
    (2 * δ - β) * slope δ f β A t x = 2 * (N5 δ f β * A - D δ f β * x) := by
  have hn : 2 * N5 δ f β = ((2 - β) + (2 * δ - β)) * den f β +
      β * (2 * δ - β) * ((2 - β) - (2 * δ - β)) := by
    unfold N5 den
    ring
  unfold slope
  linear_combination -(den f β + β * (2 * δ - β)) * hl + x * curvature δ f β - A * hn

private lemma coeff_bounds (hb : InBox δ f β) : 0 ≤ coeff f β ∧ coeff f β ≤ 4 := by
  obtain ⟨_, _, hf, hf', hβ, hβ'⟩ := hb
  have h1 : 0 ≤ 1 - f ^ 2 := by nlinarith
  have h2 : β ^ 2 ≤ 1 := by nlinarith
  unfold coeff
  constructor
  · positivity
  · nlinarith only [mul_le_mul_of_nonneg_right h2 h1, sq_nonneg (1 - f), hf']

private lemma slope_at_zero (hb : InBox δ f β) (hA : 0 < A) (hx : 0 ≤ x)
    (hl : (2 - β) * A + (2 * δ - β) * 0 = den f β * x) :
    0 < slope δ f β A 0 x := by
  have hu : 0 < 2 - β := by linarith [hb.2.2.2.2.2]
  have hβ := hb.2.2.2.2.1
  have hx' : 2 * x ≤ A := by
    apply (mul_le_mul_iff_right₀ hu).mp
    linarith only [hl, mul_le_mul_of_nonneg_right (den_bounds hb).2 hx]
  obtain ⟨hc, hc'⟩ := coeff_bounds hb
  have hv : -β * ((2 - β) * A) ≤ (2 * δ - β) * (coeff f β * x - β * A) := by
    rcases le_or_gt 0 (2 * δ - β) with h | h
    · have hδ : 2 * δ - β ≤ 2 - β := by linarith [hb.2.1]
      linarith only [mul_nonneg h (mul_nonneg hc hx),
        mul_le_mul_of_nonneg_right hδ (mul_nonneg hβ hA.le)]
    · have hm : coeff f β * x - β * A ≤ (2 - β) * A := by
        linarith only [mul_le_mul_of_nonneg_right hc' hx, hx']
      have hδ : -β ≤ 2 * δ - β := by linarith [hb.1]
      exact (mul_le_mul_of_nonneg_right hδ (mul_pos hu hA).le).trans
        (mul_le_mul_of_nonpos_left hm h.le)
  have hgap : 0 < den f β - 2 * β * (2 - β) := by
    linarith only [(den_bounds hb).1, sq_nonneg (1 - β)]
  unfold slope
  linarith only [hv, mul_pos hgap hA, congrArg (β * ·) hl]

-- For a feasible change (t,x) ↦ (t + Ls,x + vs), optimality bounds the quadratic gain.
private lemma gain_bound (hb : InBox δ f β) (hA : 0 < A)
    (heq : IsEntryEq δ f β K A t x (platformQ f β A t x))
    (hl : (2 - β) * A + (2 * δ - β) * t = den f β * x)
    (s : ℝ) (ht : 0 ≤ t + den f β * s) (hx : 0 ≤ x + (2 * δ - β) * s) :
    s * (slope δ f β A t x - D δ f β * s) ≤ 0 := by
  have hl' : (2 - β) * A + (2 * δ - β) * (t + den f β * s) =
      den f β * (x + (2 * δ - β) * s) := by
    linear_combination hl
  have h := heq.2.2 _ _ _ ht (quantity_on_line hb hA ht hx hl')
  have hv : value f β A (t + den f β * s) (x + (2 * δ - β) * s) ≤ value f β A t x := by
    rw [← value_on_line (K := K) hl', ← value_on_line (K := K) hl]
    exact mul_le_mul_of_nonneg_left (add_le_add_left h K) (by norm_num)
  have hd : value f β A (t + den f β * s) (x + (2 * δ - β) * s) - value f β A t x =
      2 * (s * (slope δ f β A t x - D δ f β * s)) := by
    unfold value slope
    linear_combination s ^ 2 * curvature δ f β
  linarith only [hv, hd]

private lemma small_step {a b : ℝ} (ha : 0 ≤ a) (hz : a = 0 → 0 ≤ b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ a + b * r := by
  rcases ha.eq_or_lt with h | h
  · have hb := hz h.symm
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_nonneg ha (mul_nonneg hb (le_of_lt hr))
  · have hc : ContinuousWithinAt (fun r : ℝ => a + b * r) (Set.Ioi 0) 0 := by fun_prop
    exact hc.tendsto.eventually_const_le (by simpa using h)

private lemma stationary {l v g d : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (ht0 : t = 0 → 0 ≤ l * g) (hx0 : x = 0 → 0 ≤ v * g)
    (h : ∀ s : ℝ, 0 ≤ t + l * s → 0 ≤ x + v * s → s * (g - d * s) ≤ 0) :
    g = 0 := by
  by_contra hg
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hd := small_step (b := -d) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  obtain ⟨r, hr', ht', hx', hd'⟩ :=
    (hr.and ((small_step ht ht0).and ((small_step hx hx0).and hd))).exists
  rw [mul_assoc] at ht' hx'
  have h1 : 0 < 1 - d * r := by linarith only [hd']
  have h2 := mul_pos (mul_pos (sq_pos_of_ne_zero hg) hr') h1
  linarith only [h (g * r) ht' hx', h2]

private lemma entry_revenue (hb : InBox δ f β) (h5 : cond5 δ f β)
    (hA : 0 < A) (heq : IsEntryEq δ f β K A t x y) :
    sellerPayoffE δ f β A t x y = H δ f β * (1 - f) * A ^ 2 := by
  obtain ⟨hx, hy, hl⟩ := entry_on_line hb hA heq
  subst y
  have hid := slope_identity hl
  have hn : 0 < N5 δ f β * A := mul_pos h5 hA
  have hs : slope δ f β A t x = 0 := by
    apply stationary heq.1 hx _ _ (gain_bound hb hA heq hl)
    · intro ht
      subst t
      exact mul_nonneg (by linarith [(den_bounds hb).1]) (slope_at_zero hb hA hx hl).le
    · intro hz
      rw [hid, hz, mul_zero, sub_zero]
      positivity
  rw [hs, mul_zero] at hid
  have hd : D δ f β ≠ 0 := by
    intro h
    rw [h, zero_mul] at hid
    linarith only [hn, hid]
  have hx' : x = N5 δ f β / D δ f β * A := by
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linarith only [hid]
  unfold sellerPayoffE H
  rw [price_on_line hl, if_pos h5, ← div_pow, hx']
  ring

end EntryProfit

theorem solution (δ f β cS K a eS eP qS qP : ℝ) (hbox : InBox δ f β)
    (h5 : cond5 δ f β) (hA : 0 < a + eS) (heq : IsEntryEq δ f β K (a + eS) eP qS qP) :
    (∀ q : ℝ, stage1Seller f cS a eS q ≤ stage1Seller f cS a eS ((a + eS) / 2)) ∧
    (∀ q : ℝ, stage2SellerN f (a + eS) q ≤ stage2SellerN f (a + eS) ((a + eS) / 2)) ∧
    profitN δ f β cS a eS =
      stage1Seller f cS a eS ((a + eS) / 2) + stage2SellerN f (a + eS) ((a + eS) / 2) ∧
    profitE δ f β cS a eS =
      stage1Seller f cS a eS ((a + eS) / 2) + sellerPayoffE δ f β (a + eS) eP qS qP := by
  have hmax : ∀ q : ℝ, stage2SellerN f (a + eS) q ≤ stage2SellerN f (a + eS) ((a + eS) / 2) := by
    intro q
    unfold stage2SellerN
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hbox.2.2.2.1.le)
    linarith only [sq_nonneg (q - (a + eS) / 2)]
  refine ⟨fun q => sub_le_sub (hmax q) (le_refl (cS * eS ^ 2)), hmax, ?_, ?_⟩
  · unfold profitN stage1Seller stage2SellerN
    ring
  · rw [EntryProfit.entry_revenue hbox h5 hA heq]
    unfold profitE stage1Seller
    ring
