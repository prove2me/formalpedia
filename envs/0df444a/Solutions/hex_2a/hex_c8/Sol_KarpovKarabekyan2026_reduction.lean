-- Prove2me | solution 1 for KarpovKarabekyan2026.reduction
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T09:01:33.022517+00:00
-- url     : https://prove2.me/submissions/f3c06d2c-8e14-44fc-ad8e-6a901e5200b7

import Theorems.hex_ac.hex_60.Thm_KarpovKarabekyan2026_attainable_add_two_mul
import Theorems.hex_a9.hex_1c.Thm_KarpovKarabekyan2026_attainable_append
import Theorems.hex_a4.hex_7a.Thm_KarpovKarabekyan2026_scaling_lemma
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKReductionAux

open KarpovKarabekyan2026

/-- Number of odd entries. -/
def nOdd (S : List ℕ) : ℕ := S.countP (fun s => decide (s % 2 = 1))

lemma nOdd_append (A B : List ℕ) : nOdd (A ++ B) = nOdd A + nOdd B := by
  simp [nOdd, List.countP_append]

lemma nOdd_cons (a : ℕ) (S : List ℕ) :
    nOdd (a :: S) = nOdd S + (if a % 2 = 1 then 1 else 0) := by
  simp only [nOdd, List.countP_cons]
  split_ifs <;> simp_all

lemma sum_mod_two (S : List ℕ) : S.sum % 2 = nOdd S % 2 := by
  induction S with
  | nil => simp [nOdd]
  | cons a S ih =>
    rw [List.sum_cons, nOdd_cons]
    split_ifs <;> omega

/-- A prefix with exactly `k` odd entries. -/
lemma split_odd : ∀ (S : List ℕ) (k : ℕ), k ≤ nOdd S →
    ∃ A B : List ℕ, S = A ++ B ∧ nOdd A = k := by
  intro S
  induction S with
  | nil =>
    intro k hk
    exact ⟨[], [], rfl, by simp [nOdd] at hk ⊢; omega⟩
  | cons a S ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨[], a :: S, rfl, by simp [nOdd]⟩
    rw [nOdd_cons] at hk
    by_cases ha : a % 2 = 1
    · obtain ⟨A, B, rfl, hA⟩ := ih (k - 1) (by rw [if_pos ha] at hk; omega)
      exact ⟨a :: A, B, rfl, by rw [nOdd_cons, if_pos ha]; omega⟩
    · obtain ⟨A, B, rfl, hA⟩ := ih k (by rw [if_neg ha] at hk; omega)
      exact ⟨a :: A, B, rfl, by rw [nOdd_cons, if_neg ha]; omega⟩

lemma listGcd_dvd (L : List ℕ) : ∀ x ∈ L, listGcd L ∣ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro x hx
    simp only [listGcd, List.foldr_cons] at *
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih x hx)

lemma dvd_listGcd (L : List ℕ) (d : ℕ) (h : ∀ x ∈ L, d ∣ x) : d ∣ listGcd L := by
  induction L with
  | nil => simp [listGcd]
  | cons a L ih =>
    simp only [listGcd, List.foldr_cons] at *
    exact Nat.dvd_gcd (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma sum_map_mul (N : ℕ) (L : List ℕ) : (L.map (N * ·)).sum = N * L.sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

/-- One block: exactly two odd entries. -/
lemma block (hbasic : ∀ L : List ℕ, IsBasic L → IsCHPattern L) (μ : ℕ) (hμ : 1 ≤ μ)
    (S : List ℕ) (hpos : ∀ s ∈ S, 0 < s) (h2 : nOdd S = 2) :
    Attainable 3 (S.map (2 ^ μ * ·)) := by
  have hB : IsBasic (S.map (2 * ·)) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact ⟨by have := hpos s hs; omega, ⟨s, by ring⟩⟩
    · rw [← List.countP_eq_length_filter, List.countP_map]
      refine Eq.trans ?_ h2
      unfold nOdd
      apply List.countP_congr
      intro s _
      simp only [Function.comp, decide_eq_true_eq]
      omega
  have hCH := scaling_lemma _ (hbasic _ hB) (2 ^ (μ - 1)) (Nat.one_le_two_pow)
  rw [List.map_map] at hCH
  have e : ((2 ^ (μ - 1) * ·) ∘ (2 * ·)) = (2 ^ μ * ·) := by
    funext s
    simp only [Function.comp]
    obtain ⟨k, rfl⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
    rw [pow_succ]; simp; ring
  rw [e] at hCH
  obtain ⟨h, -, P, -, hP⟩ := hCH
  exact ⟨P, hP⟩

/-- Every list with a positive even number of odd entries splits into such blocks. -/
lemma blocks (hbasic : ∀ L : List ℕ, IsBasic L → IsCHPattern L) (μ : ℕ) (hμ : 1 ≤ μ) :
    ∀ c : ℕ, ∀ S : List ℕ, (∀ s ∈ S, 0 < s) → nOdd S = 2 * (c + 1) →
      Attainable 3 (S.map (2 ^ μ * ·)) := by
  intro c
  induction c with
  | zero => intro S hpos hS; exact block hbasic μ hμ S hpos (by omega)
  | succ c ih =>
    intro S hpos hS
    obtain ⟨A, B, rfl, hA⟩ := split_odd S 2 (by omega)
    rw [nOdd_append] at hS
    rw [List.map_append]
    exact attainable_append (by norm_num)
      (block hbasic μ hμ A (fun s hs => hpos s (by simp [hs])) hA)
      (ih B (fun s hs => hpos s (by simp [hs])) (by omega))

end KKReductionAux

open KarpovKarabekyan2026 KKReductionAux in
theorem solution (hbasic : ∀ L : List ℕ, IsBasic L → IsCHPattern L) (L : List ℕ) (hL : L ≠ [])
    (hpos : ∀ x ∈ L, 0 < x) (heven : ∀ x ∈ L, Even x) (hI : Even (index L)) (n : ℕ)
    (hn : Odd n) (hn3 : 3 ≤ n) : Attainable n L := by
  set g := listGcd L with hg
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hL
  have hg0 : g ≠ 0 := by
    intro h0
    have hd := listGcd_dvd L a ha
    rw [← hg, h0] at hd
    have hpa := hpos a ha
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
  set μ := padicValNat 2 g with hμdef
  have h2g : 2 ∣ g := dvd_listGcd L 2 (fun x hx => even_iff_two_dvd.mp (heven x hx))
  have hμ : 1 ≤ μ := by
    rw [hμdef]
    exact one_le_padicValNat_of_dvd hg0 h2g
  have hpow : 2 ^ μ ∣ g := pow_padicValNat_dvd
  have hnpow : ¬ 2 ^ (μ + 1) ∣ g := pow_succ_padicValNat_not_dvd hg0
  have hdvd : ∀ x ∈ L, 2 ^ μ ∣ x := fun x hx => hpow.trans (listGcd_dvd L x hx)
  set S := L.map (· / 2 ^ μ) with hS
  have hLS : L = S.map (2 ^ μ * ·) := by
    rw [hS, List.map_map]
    conv_lhs => rw [← List.map_id L]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp, id]
    exact (Nat.mul_div_cancel' (hdvd x hx)).symm
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact Nat.div_pos (Nat.le_of_dvd (hpos x hx) (hdvd x hx)) (by positivity)
  have hsum : L.sum = 2 ^ μ * S.sum := by
    conv_lhs => rw [hLS]
    exact sum_map_mul _ _
  have hindex : index L = S.sum := by
    unfold index
    rw [← hg, ← hμdef, hsum, Nat.mul_div_cancel_left _ (by positivity)]
  -- the number of odd entries is even and positive
  have hev : nOdd S % 2 = 0 := by
    rw [← sum_mod_two, ← hindex]; exact Nat.even_iff.mp hI
  have hposOdd : 0 < nOdd S := by
    by_contra h0
    have h0 : nOdd S = 0 := by omega
    apply hnpow
    apply dvd_listGcd
    intro x hx
    have hsx : x / 2 ^ μ ∈ S := List.mem_map.mpr ⟨x, hx, rfl⟩
    have heven' : (x / 2 ^ μ) % 2 = 0 := by
      unfold nOdd at h0
      rw [List.countP_eq_zero] at h0
      have := h0 _ hsx
      simp at this; omega
    obtain ⟨q, hq⟩ : 2 ∣ x / 2 ^ μ := Nat.dvd_of_mod_eq_zero heven'
    rw [← Nat.mul_div_cancel' (hdvd x hx), hq, pow_succ]
    exact ⟨q, by ring⟩
  obtain ⟨c, hc⟩ : ∃ c, nOdd S = 2 * (c + 1) := ⟨nOdd S / 2 - 1, by omega⟩
  have h3 : Attainable 3 L := by
    rw [hLS]; exact blocks hbasic μ hμ c S hSpos hc
  obtain ⟨k, hk⟩ : ∃ k, n = 3 + 2 * k := by
    obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
  rw [hk]
  exact attainable_add_two_mul h3 k
