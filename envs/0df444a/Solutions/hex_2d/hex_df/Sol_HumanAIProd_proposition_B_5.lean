-- Prove2me | solution 1 for HumanAIProd.proposition_B_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:57.035484+00:00
-- url     : https://prove2.me/submissions/fd52ff20-1b94-4382-84f2-f377305bbf27

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma shift {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    (h : ℝ → ℝ → ℝ) (s a : ℝ) (ha : 0 ≤ h s a) :
    effort1 p h γ s a = max (xstar p γ - h s a) 0 ∧
      pstar1 p h γ s a = p (max (xstar p γ) (h s a)) := by
  let x := xstar p γ
  have H : IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ y, 0 ≤ y → p y - γ*y ≤ p t - γ*t} x := by
    apply optimizer
    · exact hp.diff.continuous.sub (continuous_const.mul continuous_id)
    · simpa using growthTail hp 0 (p 0)
  have strict : ∀ y, x < y → p y - γ*y < p x - γ*x := by
    intro y hy
    by_contra! hn
    exact hy.not_ge (H.2 (show y ∈ _ from ⟨H.1.1.trans hy.le, fun z hz => (H.1.2 z hz).trans hn⟩))
  have E : effort1 p h γ s a = max (x - h s a) 0 := by
    rcases le_or_gt (h s a) x with hl | hl
    · rw [max_eq_left (by linarith : 0 ≤ x - h s a)]
      apply identify _ _ (by linarith)
      · intro y hy
        rw [sub_add_cancel]
        linarith [H.1.2 (y+h s a) (add_nonneg hy ha)]
      · intro y hy
        rw [sub_add_cancel]
        linarith [strict (y+h s a) (by linarith)]
    · rw [max_eq_right (by linarith : x - h s a ≤ 0)]
      have dec : ∀ y, 0 < y → p (y+h s a) - γ*y < p (0+h s a) - γ*0 := by
        intro y hy
        have hi := hp.concave.slope_anti_adjacent H.1.1 (show y+h s a ∈ Ici 0 from add_nonneg hy.le ha)
          hl (by linarith)
        have hd : (p (h s a) - p x) / (h s a - x) < γ :=
          (div_lt_iff₀ (sub_pos.mpr hl)).2 (by linarith [strict _ hl])
        have hlt := (div_lt_iff₀ (by linarith : 0 < y+h s a-h s a)).1 (hi.trans_lt hd)
        rw [zero_add]
        linarith
      apply identify _ _ le_rfl _ dec
      intro y hy
      rcases hy.eq_or_lt with rfl | hy
      · exact le_rfl
      · exact (dec y hy).le
  refine ⟨E, ?_⟩
  unfold pstar1
  rw [E, ← max_add_add_right, sub_add_cancel, zero_add]

theorem solution (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lamk : ℕ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hlamk : ∀ k ∈ Finset.Icc 1 N, 0 < lamk k) (hμ : 0 < μ) (hN : 2 ≤ N)
    (hs : ∀ i ∈ Finset.Icc 1 N, 0 ≤ s i) (hmono : ∀ i, 1 ≤ i → i < N → s i ≤ s (i + 1))
    (a : ℝ) (ha : 0 ≤ a) :
    effortExo p h γ lamk μ N s a =
        ∑ i ∈ Finset.Icc 1 N, stationary N lamk μ i * max (xstar p γ - h (s i) a) 0 ∧
      prodExo p h γ lamk μ N s a =
        ∑ i ∈ Finset.Icc 1 N, stationary N lamk μ i * max (p (xstar p γ)) (p (h (s i) a)) := by
  constructor <;> apply Finset.sum_congr rfl <;> intro i hi
  · rw [(shift hp h (s i) a (hh.nonneg _ _ (hs i hi) ha)).1]
  · rw [(shift hp h (s i) a (hh.nonneg _ _ (hs i hi) ha)).2]
    have hx : 0 ≤ xstar p γ := by
      exact (optimizer (fun t => p t - γ*t) (hp.diff.continuous.sub (continuous_const.mul continuous_id))
        (by simpa using growthTail hp 0 (p 0))).1.1
    have h0 := hh.nonneg (s i) a (hs i hi) ha
    rcases le_total (xstar p γ) (h (s i) a) with he | he
    · rw [max_eq_right he, max_eq_right (hp.mono hx h0 he)]
    · rw [max_eq_left he, max_eq_left (hp.mono h0 hx he)]
