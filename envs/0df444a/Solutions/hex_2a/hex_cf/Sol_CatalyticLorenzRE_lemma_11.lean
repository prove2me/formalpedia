-- Prove2me | solution 1 for CatalyticLorenzRE.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:20:39.385904+00:00
-- url     : https://prove2.me/submissions/c9dfe028-50d5-4825-aad3-d978aaf1f1c0

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE
namespace L11

lemma tel_Ico (F : ℕ → ℝ) (m N : ℕ) (h : m ≤ N) :
    ∑ k ∈ Finset.Ico m N, (F k - F (k+1)) = F m - F N := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

lemma mono_t (N : ℕ) (t : ℕ → ℝ) (htm : ∀ k, k < N → t k ≤ t (k+1)) :
    ∀ i k, i ≤ k → k ≤ N → t i ≤ t k := by
  intro i k hik hkN
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (htm n (by omega))

lemma find_cell (N : ℕ) (t : ℕ → ℝ) (htm : ∀ k, k < N → t k ≤ t (k+1)) (γ : ℝ)
    (h0 : t 0 ≤ γ) (hN : γ ≤ t N) (hpos : 0 < N) : ∃ j, j < N ∧ t j ≤ γ ∧ γ ≤ t (j+1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; exact ⟨0, by omega, h0, hN⟩
    · by_cases hg : γ ≤ t n
      · obtain ⟨j, hj, h1, h2⟩ := ih (fun k hk => htm k (by omega)) hg (by omega)
        exact ⟨j, by omega, h1, h2⟩
      · exact ⟨n, by omega, (not_le.1 hg).le, hN⟩

lemma curve_lin (X : CPair) (R δ γ : ℝ) (hX : X.InLR R) (hδ : ∀ x, 0 < X.q x → δ * X.q x ≤ X.p x)
    (_h0 : 0 ≤ γ) (_h1 : γ ≤ δ) : X.curve γ = 1 - γ := by
  obtain ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩, _⟩ := hX
  unfold CPair.curve
  have : ∀ i, max (X.p i - γ * X.q i) 0 = X.p i - γ * X.q i := by
    intro i
    apply max_eq_left
    rcases (hq0 i).eq_or_lt with h | h
    · rw [← h]; linarith [hp0 i]
    · have := hδ i h
      nlinarith
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hq1]; ring

lemma pair_of_lines (N : ℕ) (R : ℝ) (t s a : ℕ → ℝ)
    (ht0 : t 0 = 0) (htN : t N = R) (htm : ∀ k, k < N → t k ≤ t (k+1))
    (ha0 : a 0 = 1) (haN : a N = 0) (hsN : s N = 0) (hs0 : -1 ≤ s 0)
    (hsm : ∀ k, k < N → s k ≤ s (k+1))
    (h1 : ∀ k, k < N → a (k+1) + s (k+1) * t k ≤ a k + s k * t k)
    (h2 : ∀ k, k < N → a k + s k * t (k+1) ≤ a (k+1) + s (k+1) * t (k+1)) :
    ∃ X : CPair, X.InLR R ∧
      (∀ γ, ∀ j, j < N → t j ≤ γ → γ ≤ t (j+1) →
        X.curve γ = max (a j + s j * γ) (a (j+1) + s (j+1) * γ)) ∧
      (∀ γ, R ≤ γ → X.curve γ = 0) ∧
      (∀ δ : ℝ, s 0 = -1 → (∀ k, k < N → s k < s (k+1) → ∃ τ, δ ≤ τ ∧
          a (k+1) + s (k+1) * τ ≤ a k + s k * τ) →
        ∀ x, 0 < X.q x → δ * X.q x ≤ X.p x) := by
  have tmono := mono_t N t htm
  have hR : 0 ≤ R := by rw [← htN, ← ht0]; exact tmono 0 N (by omega) le_rfl
  have hsle : ∀ k, k ≤ N → s k ≤ 0 := by
    intro k hk
    have := mono_t N s hsm k N hk le_rfl
    linarith
  let P : ℕ → ℝ := fun i => if i = 0 then 0 else a (i-1) - a i
  let Q : ℕ → ℝ := fun i => if i = 0 then 1 + s 0 else s i - s (i-1)
  have hP : ∀ k, P (k+1) = a k - a (k+1) := by intro k; simp [P]
  have hQ : ∀ k, Q (k+1) = s (k+1) - s k := by intro k; simp [Q]
  have hP0 : P 0 = 0 := by simp [P]
  have hQ0 : Q 0 = 1 + s 0 := by simp [Q]
  -- key facts
  have hD1 : ∀ k, k < N → ∀ τ, τ ≤ t k → 0 ≤ (a k + s k * τ) - (a (k+1) + s (k+1) * τ) := by
    intro k hk τ hτ
    have := h1 k hk
    have := hsm k hk
    nlinarith [mul_nonneg (sub_nonneg.2 (hsm k hk)) (sub_nonneg.2 hτ)]
  have hD2 : ∀ k, k < N → ∀ τ, t (k+1) ≤ τ → (a k + s k * τ) - (a (k+1) + s (k+1) * τ) ≤ 0 := by
    intro k hk τ hτ
    have := h2 k hk
    nlinarith [mul_nonneg (sub_nonneg.2 (hsm k hk)) (sub_nonneg.2 hτ)]
  have hq : ∀ k, k < N → 0 ≤ Q (k+1) := by
    intro k hk; rw [hQ]; linarith [hsm k hk]
  have hp : ∀ k, k < N → 0 ≤ P (k+1) := by
    intro k hk
    have := hD1 k hk (t k) le_rfl
    have h3 : 0 ≤ t k := by rw [← ht0]; exact tmono 0 k (by omega) (by omega)
    rw [hP]
    have := hq k hk; rw [hQ] at this
    nlinarith
  have hpR : ∀ k, k < N → P (k+1) ≤ R * Q (k+1) := by
    intro k hk
    have h3 := hD2 k hk (t (k+1)) le_rfl
    have h4 : t (k+1) ≤ R := by rw [← htN]; exact tmono (k+1) N (by omega) le_rfl
    have := hq k hk; rw [hQ] at this ⊢
    rw [hP]
    nlinarith
  have hsumQ : ∑ i : Fin (N+1), Q i.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i) (N+1), Finset.sum_range_succ', hQ0]
    simp only [hQ]
    rw [Finset.sum_range_sub (fun i => s i)]
    linarith
  have hsumP : ∑ i : Fin (N+1), P i.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => P i) (N+1), Finset.sum_range_succ', hP0]
    simp only [hP]
    rw [Finset.sum_range_sub' (fun i => a i)]
    linarith
  have hcurve : ∀ γ, 0 ≤ γ → (⟨N+1, fun i => P i.val, fun i => Q i.val⟩ : CPair).curve γ
      = ∑ k ∈ Finset.range N, max ((a k + s k * γ) - (a (k+1) + s (k+1) * γ)) 0 := by
    intro γ hγ
    unfold CPair.curve
    simp only
    rw [Fin.sum_univ_eq_sum_range (fun i => max (P i - γ * Q i) 0) (N+1), Finset.sum_range_succ']
    have e0 : max (P 0 - γ * Q 0) 0 = 0 := by
      rw [hP0, hQ0]
      apply max_eq_right
      have := hsle 0 (by omega)
      nlinarith
    rw [e0, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [hP, hQ]; congr 1; ring
  refine ⟨⟨N+1, fun i => P i.val, fun i => Q i.val⟩, ⟨⟨?_, hsumP⟩, ⟨?_, hsumQ⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val < N+1 := i.2
    rcases Nat.eq_zero_or_pos i.val with h | h
    · simp only [h, hP0]; exact le_rfl
    · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      simp only [hk]; exact hp k (by omega)
  · intro i
    have hi : i.val < N+1 := i.2
    rcases Nat.eq_zero_or_pos i.val with h | h
    · simp only [h, hQ0]; linarith
    · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      simp only [hk]; exact hq k (by omega)
  · intro i
    have hi : i.val < N+1 := i.2
    rcases Nat.eq_zero_or_pos i.val with h | h
    · simp only [h, hP0, hQ0]; nlinarith [hsle 0 (by omega)]
    · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      simp only [hk]; exact hpR k (by omega)
  · -- cell formula
    intro γ j hj hjγ hγj
    have hγ0 : 0 ≤ γ := by rw [← ht0]; exact (tmono 0 j (by omega) (by omega)).trans hjγ
    rw [hcurve γ hγ0]
    set F : ℕ → ℝ := fun k => a k + s k * γ with hF
    have hf : ∀ k ∈ Finset.range N, max ((a k + s k * γ) - (a (k+1) + s (k+1) * γ)) 0
        = if k < j then 0 else if k = j then max (F j - F (j+1)) 0 else F k - F (k+1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hkj : k < j
      · have := hD2 k hk γ ((tmono (k+1) j (by omega) (by omega)).trans hjγ)
        simp only [hkj, if_true]; exact max_eq_right this
      · by_cases hkj' : k = j
        · subst hkj'; simp [hkj, hF]
        · have := hD1 k hk γ (hγj.trans (tmono (j+1) k (by omega) (by omega)))
          simp only [hkj, hkj', if_false]; exact max_eq_left this
    rw [Finset.sum_congr rfl hf]
    rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ N by omega)]
    rw [Finset.sum_eq_sum_Ico_succ_bot (show j < N by omega)]
    have e1 : ∑ k ∈ Finset.range j, (if k < j then (0:ℝ) else if k = j then max (F j - F (j+1)) 0
        else F k - F (k+1)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk; rw [Finset.mem_range] at hk; simp [hk]
    have e2 : ∑ k ∈ Finset.Ico (j+1) N, (if k < j then (0:ℝ) else if k = j then max (F j - F (j+1)) 0
        else F k - F (k+1)) = F (j+1) - F N := by
      rw [← tel_Ico F (j+1) N (by omega)]
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_Ico] at hk
      have : ¬ k < j := by omega
      have : k ≠ j := by omega
      simp [*]
    rw [e1, e2]
    simp only [lt_irrefl, if_false, if_true]
    have hFN : F N = 0 := by simp [hF, haN, hsN]
    rw [hFN]
    simp only [hF] 
    rcases le_total ((a j + s j * γ) - (a (j+1) + s (j+1) * γ)) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  · intro γ hγ
    have hγ0 : 0 ≤ γ := by
      have : 0 ≤ R := hR
      linarith
    rw [hcurve γ hγ0]
    apply Finset.sum_eq_zero
    intro k hk; rw [Finset.mem_range] at hk
    apply max_eq_right
    exact hD2 k hk γ ((tmono (k+1) N (by omega) le_rfl).trans (htN ▸ hγ))
  · intro δ hs0' hδ x hx
    rcases Nat.eq_zero_or_pos x.val with h | h
    · simp only [h, hQ0, hs0'] at hx; norm_num at hx
    · obtain ⟨k, hk⟩ : ∃ k, x.val = k + 1 := ⟨x.val - 1, by omega⟩
      have hx2 : x.val < N+1 := x.2
      have hkN : k < N := by omega
      simp only [hk, hP, hQ] at hx ⊢
      have hlt : s k < s (k+1) := by linarith
      obtain ⟨τ, hτ, hτ'⟩ := hδ k hkN hlt
      have := hD2 k hkN
      nlinarith [hlt]

structure HF (h : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ x → 0 ≤ h x
  conv : ConvexOn ℝ (Set.Ici 0) h
  anti : ∀ x y, 0 ≤ x → x ≤ y → h y ≤ h x
  lip : ∀ x y, 0 ≤ x → x ≤ y → h x - h y ≤ y - x
  h0 : h 0 = 1

lemma HF_of_adm (h : ℝ → ℝ) (hh : IsAdmissible h) : HF h := by
  obtain ⟨hm, hc, ha, hl, h0, _⟩ := hh
  refine ⟨fun x hx => (hm x hx).1, hc, fun x y hx hxy => ha hx (le_trans hx hxy) hxy, ?_, h0⟩
  intro x y hx hxy
  have := hl.dist_le_mul x (Set.mem_Ici.2 hx) y (Set.mem_Ici.2 (le_trans hx hxy))
  rw [Real.dist_eq, Real.dist_eq] at this
  have h2 := (abs_le.1 this).2
  rw [abs_of_nonpos (by linarith)] at h2
  simp at h2; linarith

lemma chord_ge (h : ℝ → ℝ) (hf : HF h) (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : x < z) : h y * (z - x) ≤ (z - y) * h x + (y - x) * h z := by
  have hzx : 0 < z - x := by linarith
  have := hf.conv.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (le_trans hx (hxy.trans hyz)))
    (show 0 ≤ (z - y) / (z - x) by apply div_nonneg <;> linarith)
    (show 0 ≤ (y - x) / (z - x) by apply div_nonneg <;> linarith)
    (show (z - y) / (z - x) + (y - x) / (z - x) = 1 by field_simp; ring)
  have hne : z - x ≠ 0 := hzx.ne'
  have e : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at this
  simp only [smul_eq_mul] at this
  have h3 := mul_le_mul_of_nonneg_right this hzx.le
  have e2 : ((z - y) / (z - x) * h x + (y - x) / (z - x) * h z) * (z - x)
      = (z - y) * h x + (y - x) * h z := by field_simp
  linarith

lemma conv3 (h : ℝ → ℝ) (hf : HF h) (x y z : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    (h y - h x) * (z - y) ≤ (h z - h y) * (y - x) := by
  have := chord_ge h hf x y z hx hxy.le hyz.le (by linarith)
  nlinarith

lemma subgrad (h : ℝ → ℝ) (hf : HF h) (t : ℝ) (ht : 0 ≤ t) :
    ∃ σ : ℝ, -1 ≤ σ ∧ σ ≤ 0 ∧ (∀ x, 0 ≤ x → h t + σ * (x - t) ≤ h x) ∧
      ((∀ x, 0 ≤ x → x < t → h t + (-1) * (x - t) ≤ h x) → σ = -1) := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨-1, le_rfl, by norm_num, ?_, fun _ => rfl⟩
    intro x hx
    have := hf.lip 0 x le_rfl hx
    rw [hf.h0] at this ⊢; linarith
  · let S : Set ℝ := {r | ∃ x, 0 ≤ x ∧ x < t ∧ r = (h t - h x) / (t - x)}
    have hne : S.Nonempty := ⟨_, 0, le_rfl, hpos, rfl⟩
    have hS0 : ∀ r ∈ S, r ≤ 0 := by
      rintro r ⟨x, hx, hxt, rfl⟩
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith [hf.anti x t hx hxt.le]
      · linarith
    have hSm : ∀ r ∈ S, -1 ≤ r := by
      rintro r ⟨x, hx, hxt, rfl⟩
      rw [le_div_iff₀ (by linarith)]
      linarith [hf.lip x t hx hxt.le]
    have hbdd : BddAbove S := ⟨0, hS0⟩
    refine ⟨sSup S, ?_, csSup_le hne hS0, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hne
      exact (hSm r hr).trans (le_csSup hbdd hr)
    · intro x hx
      rcases lt_trichotomy x t with hxt | hxt | hxt
      · have : (h t - h x) / (t - x) ≤ sSup S := le_csSup hbdd ⟨x, hx, hxt, rfl⟩
        rw [div_le_iff₀ (by linarith)] at this
        nlinarith
      · subst hxt; simp
      · have : sSup S ≤ (h x - h t) / (x - t) := by
          apply csSup_le hne
          rintro r ⟨y, hy, hyt, rfl⟩
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have := conv3 h hf y t x hy hyt hxt
          nlinarith
        rw [le_div_iff₀ (by linarith)] at this
        nlinarith
    · intro hc
      have : sSup S ≤ -1 := by
        apply csSup_le hne
        rintro r ⟨y, hy, hyt, rfl⟩
        rw [div_le_iff₀ (by linarith)]
        have := hc y hy hyt
        nlinarith
      linarith [hSm _ hne.some_mem, le_csSup hbdd hne.some_mem]

noncomputable def node (n : ℕ) (δ R : ℝ) (k : ℕ) : ℝ :=
  if k ≤ n then δ * k / n else δ + (R - δ) * ((k : ℝ) - n) / n

lemma node_props (n : ℕ) (hn : 0 < n) (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R) :
    node n δ R 0 = 0 ∧ node n δ R (2*n) = R ∧ node n δ R n = δ ∧
    (∀ k, k < 2*n → node n δ R k < node n δ R (k+1)) ∧
    (∀ k, k < 2*n → node n δ R (k+1) - node n δ R k ≤ R / n) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [node]
  · have : ¬ (2*n ≤ n) := by omega
    simp only [node, this, if_false]
    push_cast; field_simp; ring
  · simp only [node, le_refl, if_true]; field_simp
  · intro k hk
    by_cases h1 : k + 1 ≤ n
    · have h2 : k ≤ n := by omega
      simp only [node, h1, h2, if_true]; push_cast
      rw [div_lt_div_iff_of_pos_right hnr]; nlinarith
    · by_cases h2 : k ≤ n
      · have : k = n := by omega
        subst this
        simp only [node, h1, h2, if_true, if_false]
        have : (↑k:ℝ) - k = 0 := by ring
        push_cast
        have e : δ * k / k = δ := by field_simp
        have e2 : (R - δ) * (((k:ℝ) + 1) - k) / k > 0 := by
          apply div_pos _ hnr; nlinarith
        rw [e]; linarith
      · simp only [node, h1, h2, if_false]; push_cast
        have : (R - δ) * ((k:ℝ) + 1 - n) / n - (R - δ) * ((k:ℝ) - n) / n = (R - δ) / n := by
          field_simp; ring
        have h3 : 0 < (R - δ) / n := div_pos (by linarith) hnr
        linarith
  · intro k hk
    by_cases h1 : k + 1 ≤ n
    · have h2 : k ≤ n := by omega
      simp only [node, h1, h2, if_true]; push_cast
      have : δ * ((k:ℝ) + 1) / n - δ * k / n = δ / n := by field_simp; ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hnr.le
    · by_cases h2 : k ≤ n
      · have : k = n := by omega
        subst this
        simp only [node, h1, h2, if_true, if_false]
        push_cast
        have e : δ * k / k = δ := by field_simp
        have : (R - δ) * (((k:ℝ) + 1) - k) / k = (R - δ) / k := by field_simp; ring
        rw [e, this]
        have : δ + (R - δ) / k - δ = (R - δ) / k := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by linarith) hnr.le
      · simp only [node, h1, h2, if_false]; push_cast
        have : δ + (R - δ) * ((k:ℝ) + 1 - n) / n - (δ + (R - δ) * ((k:ℝ) - n) / n) = (R - δ) / n := by
          field_simp; ring
        rw [this]; exact div_le_div_of_nonneg_right (by linarith) hnr.le


lemma upper_br (h : ℝ → ℝ) (hf : HF h) (R δ : ℝ) (n : ℕ) (hn : 0 < n) (hδ0 : 0 < δ)
    (hδR : δ < R) (hR : ∀ γ, R ≤ γ → h γ = 0) :
    ∃ X : CPair, X.InLR R ∧ (∀ γ, 0 ≤ γ → h γ ≤ X.curve γ ∧ X.curve γ ≤ h γ + R / n) ∧
      ((∀ γ, 0 ≤ γ → γ ≤ δ → h γ = 1 - γ) → ∀ x, 0 < X.q x → δ * X.q x ≤ X.p x) := by
  obtain ⟨ht0, htN, htn, htlt, htw⟩ := node_props n hn δ R hδ0 hδR
  set N := 2*n with hN
  set t := node n δ R with ht
  have htm : ∀ k, k < N → t k ≤ t (k+1) := fun k hk => (htlt k hk).le
  have tmono := mono_t N t htm
  have tnn : ∀ k, k ≤ N → 0 ≤ t k := fun k hk => by rw [← ht0]; exact tmono 0 k (by omega) hk
  have hNpos : 0 < N := by omega
  let m : ℕ → ℝ := fun k => (h (t (k+1)) - h (t k)) / (t (k+1) - t k)
  have hΔ : ∀ k, k < N → 0 < t (k+1) - t k := fun k hk => sub_pos.2 (htlt k hk)
  have hmd : ∀ k, k < N → h (t (k+1)) - h (t k) = m k * (t (k+1) - t k) := by
    intro k hk; have := (hΔ k hk).ne'; simp only [m]; field_simp
  have hm1 : ∀ k, k < N → -1 ≤ m k := by
    intro k hk
    have := hf.lip (t k) (t (k+1)) (tnn k hk.le) (htm k hk)
    have h2 := hmd k hk; have h3 := hΔ k hk
    by_contra hc; push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) h3]
  have hm0 : ∀ k, k < N → m k ≤ 0 := by
    intro k hk
    have := hf.anti (t k) (t (k+1)) (tnn k hk.le) (htm k hk)
    have h2 := hmd k hk; have h3 := hΔ k hk
    by_contra hc; push_neg at hc
    nlinarith [mul_pos hc h3]
  have hmm : ∀ k, k + 1 < N → m k ≤ m (k+1) := by
    intro k hk
    have := conv3 h hf (t k) (t (k+1)) (t (k+1+1)) (tnn k (by omega)) (htlt k (by omega))
      (htlt (k+1) hk)
    rw [hmd k (by omega), hmd (k+1) hk] at this
    have h3 := hΔ k (by omega); have h4 := hΔ (k+1) hk
    by_contra hc; push_neg at hc
    nlinarith [mul_pos (mul_pos h3 h4) (sub_pos.2 hc)]
  let s : ℕ → ℝ := fun k => if k < N then m k else 0
  let a : ℕ → ℝ := fun k => if k < N then h (t k) - m k * t k else 0
  have hL : ∀ k, k < N → ∀ x, a k + s k * x = h (t k) + m k * (x - t k) := by
    intro k hk x; simp only [a, s, hk, if_true]; ring
  have hLN : ∀ x, a N + s N * x = 0 := by intro x; simp [a, s]
  have hhN : h (t N) = 0 := by rw [htN]; exact hR R le_rfl
  have hnode : ∀ k, k < N → a k + s k * t (k+1) = h (t (k+1)) ∧
      a (k+1) + s (k+1) * t (k+1) = h (t (k+1)) := by
    intro k hk
    refine ⟨?_, ?_⟩
    · rw [hL k hk]; have := hmd k hk; linarith
    · by_cases hk1 : k + 1 < N
      · rw [hL (k+1) hk1]; ring
      · have : k + 1 = N := by omega
        rw [this, hLN, hhN]
  have hs0' : s 0 = m 0 := by simp [s, hNpos]
  have hsm : ∀ k, k < N → s k ≤ s (k+1) := by
    intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [s, hk, hk1, if_true]; exact hmm k hk1
    · simp only [s, hk, hk1, if_true, if_false]; exact hm0 k hk
  obtain ⟨X, hX, hcell, hout, hdel⟩ := pair_of_lines N R t s a ht0 htN htm
    (by simp [a, hNpos, ht0, hf.h0]) (by simp [a]) (by simp [s]) (by rw [hs0']; exact hm1 0 hNpos)
    hsm
    (by
      intro k hk
      have h1 := (hnode k hk).2
      have h2 : a k + s k * t k = h (t k) := by rw [hL k hk]; ring
      rw [h2]
      by_cases hk1 : k + 1 < N
      · rw [hL (k+1) hk1]
        have := hmm k hk1; have := hmd k hk; have := hΔ k hk
        nlinarith [mul_nonneg (sub_nonneg.2 (hmm k hk1)) (hΔ k hk).le]
      · have : k + 1 = N := by omega
        rw [this, hLN]; exact hf.nn _ (tnn k hk.le))
    (by
      intro k hk
      rw [(hnode k hk).1, (hnode k hk).2])
  refine ⟨X, hX, ?_, ?_⟩
  · intro γ hγ
    by_cases hγR : R ≤ γ
    · rw [hout γ hγR, hR γ hγR]; simp only [le_refl, zero_add, true_and]; exact div_nonneg (show (0:ℝ) ≤ R by linarith) (Nat.cast_nonneg n)
    · push_neg at hγR
      obtain ⟨j, hj, hj1, hj2⟩ := find_cell N t htm γ (by rw [ht0]; exact hγ)
        (by rw [htN]; exact hγR.le) hNpos
      rw [hcell γ j hj hj1 hj2]
      have hD := hΔ j hj
      have hw := htw j hj
      have hjN : t j ≤ γ := hj1
      refine ⟨?_, max_le ?_ ?_⟩
      · apply le_max_of_le_left
        rw [hL j hj]
        have key := chord_ge h hf (t j) γ (t (j+1)) (tnn j hj.le) hj1 hj2 (htlt j hj)
        have := hmd j hj
        by_contra hc; push_neg at hc
        nlinarith [mul_pos (sub_pos.2 hc) hD]
      · rw [hL j hj]
        have := hf.lip (t j) γ (tnn j hj.le) hj1
        have := hm0 j hj
        nlinarith [mul_nonneg (neg_nonneg.2 (hm0 j hj)) (sub_nonneg.2 hj1)]
      · by_cases hj1' : j + 1 < N
        · rw [hL (j+1) hj1']
          have := hf.anti γ (t (j+1)) hγ hj2
          have := hm1 (j+1) hj1'
          have := hm0 (j+1) hj1'
          have h5 := htw (j) hj
          nlinarith [mul_nonneg (sub_nonneg.2 (hm1 (j+1) hj1')) (sub_nonneg.2 hj2)]
        · have : j + 1 = N := by omega
          rw [this, hLN]
          have := hf.nn γ hγ
          have := div_nonneg (show (0:ℝ) ≤ R by linarith [tnn N le_rfl, htN]) (Nat.cast_nonneg n)
          linarith
  · intro hlin
    have hmlin : ∀ k, k < N → t (k+1) ≤ δ → m k = -1 := by
      intro k hk hk1
      have e1 := hlin (t k) (tnn k hk.le) ((htm k hk).trans hk1)
      have e2 := hlin (t (k+1)) (tnn (k+1) hk) hk1
      have := hmd k hk
      have h3 := hΔ k hk
      have : (m k + 1) * (t (k+1) - t k) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    apply hdel δ
    · rw [hs0']; exact hmlin 0 hNpos (by rw [← htn]; exact tmono 1 n (by omega) (by omega))
    · intro k hk hlt
      refine ⟨t (k+1), ?_, ?_⟩
      · by_contra hc; push_neg at hc
        have hk2 : k + 1 < n := by
          by_contra hc2; push_neg at hc2
          have := tmono n (k+1) hc2 (by omega)
          linarith
        have hk1N : k + 1 < N := by omega
        have e1 := hmlin k hk hc.le
        have e2 := hmlin (k+1) hk1N (by rw [← htn]; exact tmono (k+1+1) n (by omega) (by omega))
        simp only [s, hk, hk1N, if_true] at hlt
        linarith
      · rw [(hnode k hk).1, (hnode k hk).2]

lemma lower_br (h : ℝ → ℝ) (hf : HF h) (R δ : ℝ) (n : ℕ) (hn : 0 < n) (hδ0 : 0 < δ)
    (hδR : δ < R) (hR : ∀ γ, R ≤ γ → h γ = 0) :
    ∃ X : CPair, X.InLR R ∧ (∀ γ, 0 ≤ γ → h γ - R / n ≤ X.curve γ ∧ X.curve γ ≤ h γ) ∧
      ((∀ γ, 0 ≤ γ → γ ≤ δ → h γ = 1 - γ) → ∀ x, 0 < X.q x → δ * X.q x ≤ X.p x) := by
  obtain ⟨ht0, htN, htn, htlt, htw⟩ := node_props n hn δ R hδ0 hδR
  set N := 2*n with hN
  set t := node n δ R with ht
  have htm : ∀ k, k < N → t k ≤ t (k+1) := fun k hk => (htlt k hk).le
  have tmono := mono_t N t htm
  have tnn : ∀ k, k ≤ N → 0 ≤ t k := fun k hk => by rw [← ht0]; exact tmono 0 k (by omega) hk
  have hNpos : 0 < N := by omega
  have hΔ : ∀ k, k < N → 0 < t (k+1) - t k := fun k hk => sub_pos.2 (htlt k hk)
  have hsg : ∀ k : ℕ, k ≤ N → ∃ σ : ℝ, -1 ≤ σ ∧ σ ≤ 0 ∧
      (∀ x, 0 ≤ x → h (t k) + σ * (x - t k) ≤ h x) ∧
      ((∀ x, 0 ≤ x → x < t k → h (t k) + (-1) * (x - t k) ≤ h x) → σ = -1) :=
    fun k hk => subgrad h hf (t k) (tnn k hk)
  choose! sg hsg1 hsg2 hsg3 hsg4 using hsg
  let s : ℕ → ℝ := fun k => if k < N then sg k else 0
  let a : ℕ → ℝ := fun k => if k < N then h (t k) - sg k * t k else 0
  have hL : ∀ k, k < N → ∀ x, a k + s k * x = h (t k) + sg k * (x - t k) := by
    intro k hk x; simp only [a, s, hk, if_true]; ring
  have hLN : ∀ x, a N + s N * x = 0 := by intro x; simp [a, s]
  have hhN : h (t N) = 0 := by rw [htN]; exact hR R le_rfl
  have hLle : ∀ k, k ≤ N → ∀ x, 0 ≤ x → a k + s k * x ≤ h x := by
    intro k hk x hx
    by_cases hkN : k < N
    · rw [hL k hkN]; exact hsg3 k hk x hx
    · have : k = N := by omega
      subst this; rw [hLN]; exact hf.nn x hx
  have hLnode : ∀ k, k ≤ N → a k + s k * t k = h (t k) := by
    intro k hk
    by_cases hkN : k < N
    · rw [hL k hkN]; ring
    · have : k = N := by omega
      subst this; rw [hLN, hhN]
  have hs0' : s 0 = sg 0 := by simp [s, hNpos]
  have hsm : ∀ k, k < N → s k ≤ s (k+1) := by
    intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [s, hk, hk1, if_true]
      have e1 := hsg3 k hk.le (t (k+1)) (tnn (k+1) hk)
      have e2 := hsg3 (k+1) hk1.le (t k) (tnn k hk.le)
      have h3 := hΔ k hk
      by_contra hc; push_neg at hc
      nlinarith [mul_pos (sub_pos.2 hc) h3]
    · simp only [s, hk, hk1, if_true, if_false]; exact hsg2 k hk.le
  obtain ⟨X, hX, hcell, hout, hdel⟩ := pair_of_lines N R t s a ht0 htN htm
    (by simp [a, hNpos, ht0, hf.h0]) (by simp [a]) (by simp [s]) (by rw [hs0']; exact hsg1 0 hNpos.le)
    hsm
    (by
      intro k hk
      rw [hLnode k hk.le]
      have := hLle (k+1) (by omega) (t k) (tnn k hk.le)
      exact this)
    (by
      intro k hk
      rw [hLnode (k+1) (by omega)]
      exact hLle k hk.le (t (k+1)) (tnn (k+1) hk))
  have hRn : 0 ≤ R / n := div_nonneg (show (0:ℝ) ≤ R by linarith) (Nat.cast_nonneg n)
  refine ⟨X, hX, ?_, ?_⟩
  · intro γ hγ
    by_cases hγR : R ≤ γ
    · rw [hout γ hγR, hR γ hγR]; constructor <;> linarith
    · push_neg at hγR
      obtain ⟨j, hj, hj1, hj2⟩ := find_cell N t htm γ (by rw [ht0]; exact hγ)
        (by rw [htN]; exact hγR.le) hNpos
      rw [hcell γ j hj hj1 hj2]
      have hw := htw j hj
      refine ⟨?_, max_le (hLle j hj.le γ hγ) (hLle (j+1) (by omega) γ hγ)⟩
      apply le_max_of_le_left
      rw [hL j hj]
      have := hf.anti (t j) γ (tnn j hj.le) hj1
      have := hsg1 j hj.le
      have := hf.anti (t j) γ (tnn j hj.le) hj1
      nlinarith [mul_nonneg (sub_nonneg.2 (hsg1 j hj.le)) (sub_nonneg.2 hj1)]
  · intro hlin
    have hs1 : ∀ k, k ≤ N → t k ≤ δ → sg k = -1 := by
      intro k hk hkδ
      apply hsg4 k hk
      intro x hx hxt
      have e1 := hlin x hx (by linarith)
      have e2 := hlin (t k) (tnn k hk) hkδ
      linarith
    apply hdel δ
    · rw [hs0']; exact hs1 0 hNpos.le (by rw [ht0]; exact hδ0.le)
    · intro k hk hlt
      refine ⟨t k, ?_, ?_⟩
      · by_contra hc; push_neg at hc
        have hk2 : k < n := by
          by_contra hc2; push_neg at hc2
          have := tmono n k hc2 (by omega)
          linarith
        have hk1N : k + 1 < N := by omega
        have e1 := hs1 k hk.le hc.le
        have e2 := hs1 (k+1) hk1N.le (by rw [← htn]; exact tmono (k+1) n (by omega) (by omega))
        simp only [s, hk, hk1N, if_true] at hlt
        linarith
      · have := hLle (k+1) (by omega) (t k) (tnn k hk.le)
        rw [hLnode k hk.le]
        exact this

lemma brackets (h : ℝ → ℝ) (hf : HF h) (R δ : ℝ) (hδ0 : 0 < δ) (hδR : δ < R)
    (hR : ∀ γ, R ≤ γ → h γ = 0) :
    ∃ Xm Xp : ℕ → CPair, (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
      (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
      UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0) ∧
      ((∀ γ, 0 ≤ γ → γ ≤ δ → h γ = 1 - γ) →
        (∀ n, ∀ γ ∈ Set.Icc (0 : ℝ) δ, (Xm n).curve γ = 1 - γ ∧ (Xp n).curve γ = 1 - γ) ∧
        (∀ n x, 0 < (Xm n).q x → δ * (Xm n).q x ≤ (Xm n).p x) ∧
        (∀ n x, 0 < (Xp n).q x → δ * (Xp n).q x ≤ (Xp n).p x)) := by
  choose Xp hXp1 hXp2 hXp3 using fun n : ℕ => upper_br h hf R δ (n+1) (Nat.succ_pos n) hδ0 hδR hR
  choose Xm hXm1 hXm2 hXm3 using fun n : ℕ => lower_br h hf R δ (n+1) (Nat.succ_pos n) hδ0 hδR hR
  refine ⟨Xm, Xp, fun n => ⟨hXm1 n, hXp1 n⟩, fun n γ hγ => ⟨(hXm2 n γ hγ).2, (hXp2 n γ hγ).1⟩,
    ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / ε)
    refine ⟨N, fun n hn γ hγ => ?_⟩
    have h1 := hXp2 n γ hγ
    have h2 := hXm2 n γ hγ
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h3 : 2 * R / ε < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    rw [div_lt_iff₀ hε] at h3
    have h4 : 2 * (R / ((n + 1 : ℕ) : ℝ)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hpos]; linarith
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro hlin
    have hrat1 : ∀ n x, 0 < (Xm n).q x → δ * (Xm n).q x ≤ (Xm n).p x := fun n => hXm3 n hlin
    have hrat2 : ∀ n x, 0 < (Xp n).q x → δ * (Xp n).q x ≤ (Xp n).p x := fun n => hXp3 n hlin
    refine ⟨fun n γ hγ => ⟨?_, ?_⟩, hrat1, hrat2⟩
    · exact curve_lin _ R δ γ (hXm1 n) (hrat1 n) hγ.1 hγ.2
    · exact curve_lin _ R δ γ (hXp1 n) (hrat2 n) hγ.1 hγ.2

theorem main (h : ℝ → ℝ) (R : ℝ) (hh : IsAdmissible h) (hR : VanishesFrom h R) :
    (∃ Xm Xp : ℕ → CPair, (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
      (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
      UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → (∀ γ ∈ Set.Icc (0 : ℝ) δ, h γ = 1 - γ) →
      ∃ Xm Xp : ℕ → CPair, (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
        (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
        UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0) ∧
        (∀ n, ∀ γ ∈ Set.Icc (0 : ℝ) δ, (Xm n).curve γ = 1 - γ ∧ (Xp n).curve γ = 1 - γ) ∧
        (∀ n x, 0 < (Xm n).q x → δ * (Xm n).q x ≤ (Xm n).p x) ∧
        (∀ n x, 0 < (Xp n).q x → δ * (Xp n).q x ≤ (Xp n).p x) := by
  have hf := HF_of_adm h hh
  have hR' : ∀ γ, R ≤ γ → h γ = 0 := hR
  have hR0 : 0 ≤ R := by
    by_contra hc; push_neg at hc
    have := hR' 0 hc.le
    rw [hf.h0] at this; norm_num at this
  have hR1 : 1 ≤ R := by
    have := hf.lip 0 R le_rfl hR0
    rw [hf.h0, hR' R le_rfl] at this; linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨Xm, Xp, h1, h2, h3, _⟩ := brackets h hf R (R/2) (by linarith) (by linarith) hR'
    exact ⟨Xm, Xp, h1, h2, h3⟩
  · intro δ hδ0 hδ1 hlin
    obtain ⟨Xm, Xp, h1, h2, h3, h4⟩ := brackets h hf R δ hδ0 (by linarith) hR'
    obtain ⟨h5, h6, h7⟩ := h4 (fun γ hγ hγδ => hlin γ ⟨hγ, hγδ⟩)
    exact ⟨Xm, Xp, h1, h2, h3, h5, h6, h7⟩

end L11
end CatalyticLorenzRE

theorem solution (h : ℝ → ℝ) (R : ℝ) (hh : CatalyticLorenzRE.IsAdmissible h)
    (hR : CatalyticLorenzRE.VanishesFrom h R) :
    (∃ Xm Xp : ℕ → CatalyticLorenzRE.CPair,
      (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
      (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
      CatalyticLorenzRE.UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → (∀ γ ∈ Set.Icc (0 : ℝ) δ, h γ = 1 - γ) →
      ∃ Xm Xp : ℕ → CatalyticLorenzRE.CPair,
        (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
        (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
        CatalyticLorenzRE.UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0) ∧
        (∀ n, ∀ γ ∈ Set.Icc (0 : ℝ) δ, (Xm n).curve γ = 1 - γ ∧ (Xp n).curve γ = 1 - γ) ∧
        (∀ n x, 0 < (Xm n).q x → δ * (Xm n).q x ≤ (Xm n).p x) ∧
        (∀ n x, 0 < (Xp n).q x → δ * (Xp n).q x ≤ (Xp n).p x) :=
  CatalyticLorenzRE.L11.main h R hh hR
