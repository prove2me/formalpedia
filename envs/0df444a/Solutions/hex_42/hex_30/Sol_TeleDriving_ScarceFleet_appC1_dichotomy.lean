-- Prove2me | solution 1 for TeleDriving.ScarceFleet.appC1_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:50:49.397682+00:00
-- url     : https://prove2.me/submissions/9b0da045-1f3c-43ca-9d8b-9b7380c5954f

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.ScarceFleet.Aux

theorem stepB (g r1 r2 : ℝ) (hg : 0 < g) (hr1 : 0 < r1) (h : g < 1 + g * r1) (h2 : r1 ≤ r2) :
    1 + g * r1 < 1 + (1 + g * r1) * r2 := by
  have h1 : 0 < 1 + g * r1 := by positivity
  have : 0 < r1 * (1 + g * (r1 - 1)) := mul_pos hr1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 h1.le]

theorem stepC (g r1 r2 : ℝ) (hg : 0 < g) (hr1 : 0 < r1) (h : 1 + g * r1 ≤ g) (h2 : r2 < r1) :
    1 + (1 + g * r1) * r2 < 1 + g * r1 := by
  have h1 : 0 < 1 + g * r1 := by positivity
  have : r1 * (1 + g * (r1 - 1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr1.le (by linarith)
  nlinarith [mul_lt_mul_of_pos_left h2 h1]

theorem abstract (G r : ℕ → ℝ) (m : ℕ) (hr : ∀ n, 1 ≤ n → n ≤ m → 0 < r n)
    (hG0 : G 0 = 1) (hrec : ∀ n, n + 1 ≤ m → G (n + 1) = 1 + G n * r (n + 1))
    (hunim : ∀ j, 1 ≤ j → j + 2 ≤ m → r (j + 1) < r j → r (j + 2) < r (j + 1)) :
    (∀ n, 1 ≤ n → n + 1 ≤ m → G n < G (n + 1)) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ m ∧ (∀ n, 1 ≤ n → n < k → G n < G (n + 1)) ∧
        G (k + 1) ≤ G k ∧ (∀ n, k + 1 ≤ n → n + 1 ≤ m → G (n + 1) < G n) := by
  have hGpos : ∀ n, n ≤ m → 0 < G n := by
    intro n
    induction n with
    | zero => intro _; rw [hG0]; exact one_pos
    | succ n ih =>
      intro hn
      rw [hrec n hn]
      have := ih (by omega)
      have : 0 < r (n + 1) := hr (n + 1) (by omega) hn
      positivity
  by_cases hex : ∃ n, 1 ≤ n ∧ n + 1 ≤ m ∧ G (n + 1) ≤ G n
  · right
    classical
    let k := Nat.find hex
    obtain ⟨hk1, hkm, hkle⟩ := Nat.find_spec hex
    have hmin : ∀ n, 1 ≤ n → n < k → G n < G (n + 1) := by
      intro n h1 hn
      have := Nat.find_min hex hn
      by_contra hc
      exact this ⟨h1, by omega, not_lt.mp hc⟩
    refine ⟨k, hk1, hkm, hmin, hkle, ?_⟩
    -- r (k+1) < r k
    have hdec : r (k + 1) < r k := by
      by_contra hc
      push Not at hc
      have hgk : 0 < G (k - 1) := hGpos _ (by omega)
      have hpos : G (k - 1) < G k := by
        by_cases hk : k - 1 = 0
        · have e : G k = 1 + G (k-1) * r k := by
            have := hrec (k - 1) (by omega)
            have e2 : k - 1 + 1 = k := by omega
            rw [e2] at this; exact this
          rw [e]
          have : 0 < r k := hr k hk1 (by omega)
          rw [hk, hG0]; nlinarith
        · have := hmin (k - 1) (by omega) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
      have e1 : G k = 1 + G (k-1) * r k := by
        have := hrec (k - 1) (by omega)
        have e2 : k - 1 + 1 = k := by omega
        rw [e2] at this; exact this
      have e3 : G (k+1) = 1 + G k * r (k+1) := hrec k hkm
      have := stepB (G (k-1)) (r k) (r (k+1)) hgk (hr k hk1 (by omega)) (by rw [← e1]; exact hpos) hc
      rw [← e1, ← e3] at this
      linarith
    have claim : ∀ d, k + d + 1 ≤ m → r (k + d + 1) < r (k + d) ∧ G (k + d + 1) ≤ G (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨hdec, hkle⟩
      | succ d ih =>
        intro hd
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hr2 : r (k + d + 2) < r (k + d + 1) := hunim (k + d) (by omega) (by omega) ih1
        refine ⟨by simpa [add_assoc] using hr2, ?_⟩
        have hgp : 0 < G (k + d) := hGpos _ (by omega)
        have e3 : G (k+d+1) = 1 + G (k+d) * r (k+d+1) := hrec (k+d) (by omega)
        have e4 : G (k+d+2) = 1 + G (k+d+1) * r (k+d+2) := hrec (k+d+1) (by omega)
        have := stepC (G (k+d)) (r (k+d+1)) (r (k+d+2)) hgp (hr _ (by omega) (by omega))
          (by rw [← e3]; exact ih2) hr2
        rw [← e3, ← e4] at this
        have e5 : k + (d + 1) + 1 = k + d + 2 := by omega
        have e6 : k + (d + 1) = k + d + 1 := by omega
        rw [e5, e6]; exact this.le
    intro n hn hnm
    have hprev := claim (n - 1 - k) (by omega)
    have e1 : k + (n - 1 - k) = n - 1 := by omega
    have hn1 : n - 1 + 1 = n := by omega
    have hr2 := hprev.1
    have hle := hprev.2
    rw [e1, hn1] at hr2 hle
    have hgp : 0 < G (n - 1) := hGpos _ (by omega)
    have e3 : G n = 1 + G (n-1) * r n := by
      have := hrec (n - 1) (by omega); rw [hn1] at this; exact this
    have e4 : G (n+1) = 1 + G n * r (n+1) := hrec n hnm
    have hu : r (n + 1) < r n := by
      have := hunim (n - 1) (by omega) (by omega) (by rw [hn1]; exact hr2)
      have e7 : n - 1 + 2 = n + 1 := by omega
      rw [e7, hn1] at this; exact this
    have := stepC (G (n-1)) (r n) (r (n+1)) hgp (hr n (by omega) (by omega))
      (by rw [← e3]; exact hle) hu
    rw [← e3, ← e4] at this
    exact this
  · left
    intro n h1 hn
    push Not at hex
    exact hex n h1 hn


theorem lt_of_step (G : ℕ → ℝ) (a b : ℕ) (h : ∀ n, a ≤ n → n < b → G n < G (n + 1)) (hab : a < b) :
    G a < G b := by
  induction b, hab using Nat.le_induction with
  | base => exact h a le_rfl (Nat.lt_succ_self a)
  | succ b hb ih =>
    exact (ih (fun n h1 h2 => h n h1 (by omega))).trans (h b (Nat.le_of_succ_le hb) (Nat.lt_succ_self b))

end TeleDriving.ScarceFleet.Aux

namespace TeleDriving.ScarceFleet
open TeleDriving.ScarceFleet.Aux

theorem main (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ) (hA1 : Assumption1 mu s)
    (hA2 : Assumption2 mu mbar) (hsize : StandingSize mu s mbar m lam) :
    StrictAntiOn (fun n : ℕ => piMN mu lam m n n) (Set.Icc 1 m) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ m ∧
        StrictAntiOn (fun n : ℕ => piMN mu lam m n n) (Set.Icc 1 k) ∧
        piMN mu lam m k k ≤ piMN mu lam m (k + 1) (k + 1) ∧
        StrictMonoOn (fun n : ℕ => piMN mu lam m n n) (Set.Icc (k + 1) m) := by
  obtain ⟨hs, hmupos, -, -, -, -, -⟩ := hA1
  obtain ⟨-, hA2'⟩ := hA2
  obtain ⟨hmbm, hlam, -⟩ := hsize
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam
  have hrho : ∀ n : ℕ, 1 ≤ n → n ≤ m → 0 < rho mu lam m (n : ℝ) := by
    intro n h1 h2
    have := hmupos m (n : ℝ) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    unfold rho
    have : (0:ℝ) < n := by exact_mod_cast h1
    positivity
  have hw : ∀ n : ℕ, n ≤ m → 0 < weight mu lam m n := by
    intro n hn
    unfold weight
    apply Finset.prod_pos
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hrho k hk.1 (by omega)
  let G : ℕ → ℝ := fun n => (1 + ∑ i ∈ Finset.Icc 1 n, weight mu lam m i) / weight mu lam m n
  let r : ℕ → ℝ := fun n => 1 / rho mu lam m (n : ℝ)
  have hr : ∀ n, 1 ≤ n → n ≤ m → 0 < r n := fun n h1 h2 => by
    have := hrho n h1 h2; simp only [r]; positivity
  have hG0 : G 0 = 1 := by simp [G, weight]
  have hrec : ∀ n, n + 1 ≤ m → G (n + 1) = 1 + G n * r (n + 1) := by
    intro n hn
    have h1 := hw n (by omega)
    have h2 := hrho (n + 1) (by omega) hn
    have hwe : weight mu lam m (n + 1) = weight mu lam m n * rho mu lam m ((n + 1 : ℕ) : ℝ) := by
      unfold weight; rw [Finset.prod_Icc_succ_top (by omega)]
    simp only [G, r]
    rw [Finset.sum_Icc_succ_top (by omega), hwe]
    push_cast at h2 ⊢
    field_simp
    ring
  have hunim : ∀ j, 1 ≤ j → j + 2 ≤ m → r (j + 1) < r j → r (j + 2) < r (j + 1) := by
    intro j hj hjm hlt
    obtain ⟨qhat, hq, hmono, hanti⟩ := hA2' m (by omega)
    have hrr : ∀ n : ℕ, r n = (n : ℝ) * mu m (n : ℝ) / lam := by
      intro n; simp only [r, rho]; rw [one_div_div]
    rw [hrr, hrr] at hlt
    rw [hrr, hrr]
    have hlt' : ((j + 1 : ℕ) : ℝ) * mu m ((j + 1 : ℕ) : ℝ) < (j : ℝ) * mu m (j : ℝ) :=
      (div_lt_div_iff_of_pos_right hlam0).mp hlt
    have hq1 : qhat < ((j + 1 : ℕ) : ℝ) := by
      by_contra hc
      push Not at hc
      have h1 : (j : ℝ) ∈ Set.Icc (1 : ℝ) qhat := ⟨by exact_mod_cast hj, by push_cast at hc ⊢; linarith⟩
      have h2 : ((j + 1 : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) qhat := ⟨by push_cast; linarith [(by exact_mod_cast hj : (1:ℝ) ≤ j)], hc⟩
      have := hmono h1 h2 (by push_cast; linarith)
      simp only at this
      exact absurd hlt' (not_lt.mpr this.le)
    have h1 : ((j + 1 : ℕ) : ℝ) ∈ Set.Icc qhat (m : ℝ) := ⟨hq1.le, by exact_mod_cast (by omega : j + 1 ≤ m)⟩
    have h2 : ((j + 2 : ℕ) : ℝ) ∈ Set.Icc qhat (m : ℝ) :=
      ⟨by push_cast at hq1 ⊢; linarith, by exact_mod_cast hjm⟩
    have := hanti h1 h2 (by push_cast; linarith)
    simp only at this
    exact (div_lt_div_iff_of_pos_right hlam0).mpr this
  have hGpos : ∀ n, n ≤ m → 0 < G n := by
    intro n hn
    have := hw n hn
    have : 0 < 1 + ∑ i ∈ Finset.Icc 1 n, weight mu lam m i := by
      have : 0 ≤ ∑ i ∈ Finset.Icc 1 n, weight mu lam m i :=
        Finset.sum_nonneg (fun i hi => (hw i (by rw [Finset.mem_Icc] at hi; omega)).le)
      linarith
    exact div_pos this (hw n hn)
  have hf : ∀ n, piMN mu lam m n n = 1 / G n := by
    intro n; simp only [piMN, G]; rw [one_div_div]
  have hanti : ∀ K, K ≤ m → (∀ n, 1 ≤ n → n < K → G n < G (n + 1)) →
      StrictAntiOn (fun n : ℕ => piMN mu lam m n n) (Set.Icc 1 K) := by
    intro K hK hstep a ha b hb hab
    simp only [hf]
    have := lt_of_step G a b (fun n h1 h2 => hstep n (by have := ha.1; omega) (by have := hb.2; omega)) hab
    exact one_div_lt_one_div_of_lt (hGpos a (by have := ha.2; omega)) this
  rcases abstract G r m hr hG0 hrec hunim with h | ⟨k, hk1, hkm, hst, hle, hmo⟩
  · left
    exact hanti m le_rfl (fun n h1 h2 => h n h1 (by omega))
  · right
    refine ⟨k, hk1, hkm, hanti k (by omega) hst, ?_, ?_⟩
    · rw [hf, hf]
      exact one_div_le_one_div_of_le (hGpos _ (by omega)) hle
    · intro a ha b hb hab
      simp only [hf]
      have := lt_of_step (fun n => - G n) a b (fun n h1 h2 => by
        have := hmo n (by have := ha.1; omega) (by have := hb.2; omega)
        show -G n < -G (n+1)
        linarith) hab
      have h3 : G b < G a := by simpa using this
      exact one_div_lt_one_div_of_lt (hGpos b (by have := hb.2; omega)) h3

end TeleDriving.ScarceFleet

theorem solution (mu : ℕ → ℝ → ℝ) (s lam : ℝ) (mbar m : ℕ)
    (hA1 : TeleDriving.ScarceFleet.Assumption1 mu s)
    (hA2 : TeleDriving.ScarceFleet.Assumption2 mu mbar)
    (hsize : TeleDriving.ScarceFleet.StandingSize mu s mbar m lam) :
    StrictAntiOn (fun n : ℕ => TeleDriving.ScarceFleet.piMN mu lam m n n) (Set.Icc 1 m) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ m ∧
        StrictAntiOn (fun n : ℕ => TeleDriving.ScarceFleet.piMN mu lam m n n) (Set.Icc 1 k) ∧
        TeleDriving.ScarceFleet.piMN mu lam m k k ≤ TeleDriving.ScarceFleet.piMN mu lam m (k + 1) (k + 1) ∧
        StrictMonoOn (fun n : ℕ => TeleDriving.ScarceFleet.piMN mu lam m n n) (Set.Icc (k + 1) m) :=
  TeleDriving.ScarceFleet.main mu s lam mbar m hA1 hA2 hsize
