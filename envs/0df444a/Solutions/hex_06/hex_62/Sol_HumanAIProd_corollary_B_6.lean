-- Prove2me | solution 1 for HumanAIProd.corollary_B_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:57:00.158503+00:00
-- url     : https://prove2.me/submissions/1cb396d9-ff0d-4d8a-b641-ef89deef05f0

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

private lemma weightPos {N : ℕ} {r : ℕ → ℝ} {μ : ℝ} (hr : ∀ i ∈ Finset.Icc 1 N, 0 < r i)
    (hμ : 0 < μ) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) : 0 < stationary N r μ i := by
  have pos (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : 0 < ∏ j ∈ Finset.Ico 1 k, r j / μ := by
    apply Finset.prod_pos
    intro j hj
    exact div_pos (hr j (by simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega)) hμ
  exact div_pos (pos i hi) (Finset.sum_pos pos ⟨i, hi⟩)

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

theorem solution (p : ℝ → ℝ) (γ : ℝ) (lamk : ℕ → ℝ) (μ : ℝ) (N : ℕ) (s : ℕ → ℝ)
    (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hlamk : ∀ k ∈ Finset.Icc 1 N, 0 < lamk k) (hμ : 0 < μ) (hN : 2 ≤ N)
    (hs : ∀ i ∈ Finset.Icc 1 N, 0 ≤ s i) (hmono : ∀ i, 1 ≤ i → i < N → s i ≤ s (i + 1)) :
    AntitoneOn (effortExo p (fun s a => s + a) γ lamk μ N s) (Ici 0) ∧
      (∃ A0 : ℝ, 0 ≤ A0 ∧ ∀ a, A0 ≤ a → effortExo p (fun s a => s + a) γ lamk μ N s a = 0) ∧
      (∀ a ∈ Icc 0 (max (xstar p γ - s N) 0),
        prodExo p (fun s a => s + a) γ lamk μ N s a = prodExo p (fun s a => s + a) γ lamk μ N s 0) ∧
      MonotoneOn (prodExo p (fun s a => s + a) γ lamk μ N s) (Ici (max (xstar p γ - s N) 0)) := by
  have form (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (a : ℝ) (ha : 0 ≤ a) :=
    shift hp (fun s a => s+a) (s i) a (add_nonneg (hs i hi) ha)
  refine ⟨?_, ⟨max (xstar p γ) 0, le_max_right _ _, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (weightPos hlamk hμ hi).le
    rw [(form i hi a ha).1, (form i hi b hb).1]
    exact max_le_max (sub_le_sub_left (add_le_add_right hab _) _) le_rfl
  · intro a ha
    apply Finset.sum_eq_zero
    intro i hi
    rw [(form i hi a ((le_max_right _ _).trans ha)).1, max_eq_right, mul_zero]
    linarith [hs i hi, (le_max_left _ _).trans ha]
  · intro a ha
    rcases le_or_gt a 0 with h | h
    · rw [le_antisymm h ha.1]
    apply Finset.sum_congr rfl
    intro i hi
    have hle := sorted hmono (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
    have ha' := (le_max_iff.mp ha.2).resolve_right h.not_ge
    rw [(form i hi a ha.1).2, (form i hi 0 le_rfl).2]
    rw [add_zero]
    rw [max_eq_left (by linarith : s i + a ≤ xstar p γ), max_eq_left (by linarith : s i ≤ xstar p γ)]
  · intro a ha b hb hab
    have ha' : 0 ≤ a := (le_max_right _ _).trans ha
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (weightPos hlamk hμ hi).le
    rw [(form i hi a ha').2, (form i hi b (ha'.trans hab)).2]
    exact hp.mono ((add_nonneg (hs i hi) ha').trans (le_max_right _ _))
      ((add_nonneg (hs i hi) (ha'.trans hab)).trans (le_max_right _ _))
      (max_le_max le_rfl (add_le_add_right hab _))
