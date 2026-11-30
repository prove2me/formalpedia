-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:52:48.16495+00:00
-- url     : https://prove2.me/submissions/0ecd2299-aeea-4790-9014-2854ca87be5f

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_7d.hex_68.Thm_ExtremalForrelation_Nonadaptive_lemma_2
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical
namespace ExtremalForrelation.Nonadaptive.Lemma5Aux
open ExtremalForrelation.Nonadaptive

lemma minBin_mem {n : ℕ} (s : Finset (V n)) (hs : s.Nonempty) : minBin s ∈ s := by
  unfold minBin; rw [dif_pos hs]; exact (s.exists_min_image binVal hs).choose_spec.1

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have h := minBin_mem (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp⟩
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_comm {n : ℕ} (a b : V n) : dot a b = dot b a := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma dot_zero_left {n : ℕ} (a : V n) : dot 0 a = 0 := by simp [dot]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma add_self' {n : ℕ} (a : V n) : a + a = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a k = x; fin_cases x <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  rcases Nat.even_or_odd (a.val + b.val) with h | h
  · rw [h.neg_one_pow, (Nat.even_iff.mp h ▸ (by norm_num : Even 0) : Even ((a.val + b.val) % 2)).neg_one_pow]
  · rw [h.neg_one_pow, (Nat.odd_iff.mp h ▸ (by norm_num : Odd 1) : Odd ((a.val + b.val) % 2)).neg_one_pow]

lemma neg_one_pow_sq (a : ZMod 2) : (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ a.val = 1 := by
  rw [← neg_one_pow_add, zmod2_add_self]; simp

lemma mk_eq_iff_add_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (x y : V n) :
    (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk y ↔ x + y ∈ W := by
  rw [Submodule.Quotient.eq, sub_eq_add']

lemma two_rpow_neg_half {n : ℕ} (hn : 2 ∣ n) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k) / 2 = k by omega, show (-((2 * k : ℕ) : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

end ExtremalForrelation.Nonadaptive.Lemma5Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma5Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (π : (V n ⧸ K) ≃ (V n ⧸ orth K))
    (h : V n ⧸ K → ZMod 2) (s : ZMod 2) (y : V n) :
    fourier (chi (fFun K π h)) y =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * (-1 : ℝ) ^ s.val * chi (gFun K π (hbarOf K π h s)) y := by
  set C0 : V n ⧸ K := π.symm (Submodule.Quotient.mk y) with hC0
  unfold ExtremalForrelation.Nonadaptive.fourier
  rw [← Finset.sum_fiberwise Finset.univ (fun x : V n => (Submodule.Quotient.mk x : V n ⧸ K))]
  -- each fiber
  have hfib : ∀ C : V n ⧸ K,
      ∑ x ∈ Finset.univ.filter (fun x : V n => (Submodule.Quotient.mk x : V n ⧸ K) = C),
        chi (fFun K π h) x * (-1 : ℝ) ^ (dot x y).val =
      (-1 : ℝ) ^ (h C).val * (if C = C0 then
        (-1 : ℝ) ^ (dot (rep K C) (rep (orth K) (π C) + y)).val * (Nat.card K : ℝ) else 0) := by
    intro C
    have e1 : ∀ x ∈ Finset.univ.filter (fun x : V n => (Submodule.Quotient.mk x : V n ⧸ K) = C),
        chi (fFun K π h) x * (-1 : ℝ) ^ (dot x y).val =
        (-1 : ℝ) ^ (h C).val * (-1 : ℝ) ^ (dot x (rep (orth K) (π C) + y)).val := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      unfold chi fFun
      rw [hx, dot_add_right, neg_one_pow_add, neg_one_pow_add]; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    congr 1
    have l2 := lemma_2 hn K (rep K C) (rep (orth K) (π C) + y)
    rw [rep_mk] at l2
    rw [l2]
    have hiff : rep (orth K) (π C) + y ∈ orth K ↔ C = C0 := by
      rw [← mk_eq_iff_add_mem, rep_mk, hC0, Equiv.eq_symm_apply]
    by_cases hc : C = C0
    · rw [if_pos (hiff.2 hc), if_pos hc]
    · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]
  rw [Finset.sum_congr rfl (fun C _ => hfib C)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- now compute
  have hcard : (Nat.card K : ℝ) = (2 : ℝ) ^ (n / 2) := by
    rw [(orth_basics K).2.2.1, hK]; push_cast; ring
  rw [hcard, two_rpow_neg_half (dvd_trans (by norm_num) hn)]
  have hπ : π C0 = Submodule.Quotient.mk y := by rw [hC0, Equiv.apply_symm_apply]
  unfold chi gFun hbarOf
  rw [← hC0, hπ]
  set φ := rep K C0
  set ψ := rep (orth K) (Submodule.Quotient.mk y : V n ⧸ orth K)
  rw [dot_add_right, neg_one_pow_add, neg_one_pow_add, neg_one_pow_add, neg_one_pow_add]
  have h2n : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ := by
    have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hs2 := neg_one_pow_sq s
  calc ((2 : ℝ) ^ n)⁻¹ * ((-1 : ℝ) ^ (h C0).val *
        ((-1 : ℝ) ^ (dot φ ψ).val * (-1 : ℝ) ^ (dot φ y).val * (2 : ℝ) ^ (n / 2)))
      = (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n / 2)) * ((-1 : ℝ) ^ (h C0).val *
        (-1 : ℝ) ^ (dot φ ψ).val * (-1 : ℝ) ^ (dot φ y).val) := by ring
    _ = ((2 : ℝ) ^ (n / 2))⁻¹ * (-1 : ℝ) ^ s.val *
        ((-1 : ℝ) ^ (dot φ y).val * ((-1 : ℝ) ^ (h C0).val * (-1 : ℝ) ^ (dot φ ψ).val *
          (-1 : ℝ) ^ s.val)) := by
        rw [h2n]
        calc ((2 : ℝ) ^ (n / 2))⁻¹ * ((-1 : ℝ) ^ (h C0).val * (-1 : ℝ) ^ (dot φ ψ).val *
              (-1 : ℝ) ^ (dot φ y).val)
            = ((2 : ℝ) ^ (n / 2))⁻¹ * ((-1 : ℝ) ^ (h C0).val * (-1 : ℝ) ^ (dot φ ψ).val *
              (-1 : ℝ) ^ (dot φ y).val) * ((-1 : ℝ) ^ s.val * (-1 : ℝ) ^ s.val) := by
                rw [hs2, mul_one]
          _ = _ := by ring
