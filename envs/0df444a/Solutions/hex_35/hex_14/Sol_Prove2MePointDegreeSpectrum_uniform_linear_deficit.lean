-- Prove2me | solution 1 for Prove2MePointDegreeSpectrum.uniform_linear_deficit
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:14:00.361911+00:00
-- url     : https://prove2.me/submissions/43141d28-55e4-4b38-a337-a6e1e7ff48bb

import Definitions.hex_7c.hex_6d.Def_Prove2MePointDegreeSpectrum
import Mathlib

namespace PDSSol

open Prove2MePointDegreeSpectrum Finset

/-- Abstract per-line inequality, summed and combined with Cauchy–Schwarz. -/
theorem abstract {ι : Type*} (s : Finset ι) (a b r : ι → ℤ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hr : ∀ i ∈ s, a i + b i ≤ r i) (hr2 : ∀ i ∈ s, 2 ≤ r i) :
    0 ≤ ∑ i ∈ s, (a i + b i * (r i - 2) - a i * b i) ∧
    (0 ≤ ∑ i ∈ s, a i * (b i - 1) → (∑ i ∈ s, a i * (b i - 1)) ^ 2 ≤
      (∑ i ∈ s, a i * (a i - 1) + ∑ i ∈ s, (a i + b i * (r i - 2) - a i * b i)) *
        ∑ i ∈ s, (a i + b i * (r i - 2) - a i * b i)) := by
  classical
  set S := ∑ i ∈ s, (a i + b i * (r i - 2) - a i * b i) with hS
  have hs0 : ∀ i ∈ s, 0 ≤ a i + b i * (r i - 2) - a i * b i := by
    intro i hi
    have h1 := ha i hi; have h2 := hb i hi; have h3 := hr i hi; have h4 := hr2 i hi
    rcases le_or_gt (a i) 0 with h | h
    · have : a i = 0 := le_antisymm h h1
      rw [this]; nlinarith
    · have key : b i * (b i - 2) ≤ b i * (r i - 2 - a i) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
      nlinarith [sq_nonneg (b i - 1)]
  have hSnn : 0 ≤ S := sum_nonneg hs0
  refine ⟨hSnn, fun hX => ?_⟩
  set E := s.filter (fun i => 1 ≤ a i ∧ 2 ≤ b i) with hE
  have hEsub : E ⊆ s := filter_subset _ _
  have hsE : ∀ i ∈ E, a i ≤ a i + b i * (r i - 2) - a i * b i ∧
      (b i - 1) ^ 2 ≤ a i + b i * (r i - 2) - a i * b i := by
    intro i hi
    obtain ⟨his, h5, h6⟩ := mem_filter.1 hi
    have h1 := ha i his; have h2 := hb i his; have h3 := hr i his; have h4 := hr2 i his
    have key : b i * (b i - 2) ≤ b i * (r i - 2 - a i) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    constructor <;> nlinarith
  have hsplit : ∑ i ∈ s, a i * (b i - 1) ≤ ∑ i ∈ E, a i * (b i - 1) := by
    rw [← sum_filter_add_sum_filter_not s (fun i => 1 ≤ a i ∧ 2 ≤ b i)]
    have : ∑ i ∈ s.filter (fun i => ¬ (1 ≤ a i ∧ 2 ≤ b i)), a i * (b i - 1) ≤ 0 := by
      apply sum_nonpos
      intro i hi
      obtain ⟨his, hn⟩ := mem_filter.1 hi
      have h1 := ha i his; have h2 := hb i his
      rcases le_or_gt (a i) 0 with h | h
      · have : a i = 0 := le_antisymm h h1
        rw [this]; simp
      · have : b i ≤ 1 := by by_contra hc; exact hn ⟨by omega, by omega⟩
        nlinarith
    linarith
  have hCS := sum_mul_sq_le_sq_mul_sq E (fun i => a i) (fun i => b i - 1)
  have hA2 : ∑ i ∈ E, a i ^ 2 ≤ ∑ i ∈ s, a i * (a i - 1) + S := by
    have e1 : ∑ i ∈ E, a i ^ 2 = ∑ i ∈ E, a i * (a i - 1) + ∑ i ∈ E, a i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ E, a i * (a i - 1) ≤ ∑ i ∈ s, a i * (a i - 1) :=
      sum_le_sum_of_subset_of_nonneg hEsub fun i hi _ => by
        have := ha i hi
        rcases le_or_gt (a i) 0 with h | h
        · have : a i = 0 := le_antisymm h this
          rw [this]; simp
        · nlinarith
    have e3 : ∑ i ∈ E, a i ≤ ∑ i ∈ E, (a i + b i * (r i - 2) - a i * b i) :=
      sum_le_sum fun i hi => (hsE i hi).1
    have e4 : ∑ i ∈ E, (a i + b i * (r i - 2) - a i * b i) ≤ S :=
      sum_le_sum_of_subset_of_nonneg hEsub fun i hi _ => hs0 i hi
    linarith
  have hB2 : ∑ i ∈ E, (b i - 1) ^ 2 ≤ S := by
    have e3 : ∑ i ∈ E, (b i - 1) ^ 2 ≤ ∑ i ∈ E, (a i + b i * (r i - 2) - a i * b i) :=
      sum_le_sum fun i hi => (hsE i hi).2
    have e4 : ∑ i ∈ E, (a i + b i * (r i - 2) - a i * b i) ≤ S :=
      sum_le_sum_of_subset_of_nonneg hEsub fun i hi _ => hs0 i hi
    linarith
  have hBnn : 0 ≤ ∑ i ∈ E, (b i - 1) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hP : 0 ≤ ∑ i ∈ s, a i * (a i - 1) + S := by
    have : 0 ≤ ∑ i ∈ E, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    linarith
  calc (∑ i ∈ s, a i * (b i - 1)) ^ 2 ≤ (∑ i ∈ E, a i * (b i - 1)) ^ 2 := by
        apply pow_le_pow_left₀ hX hsplit
    _ ≤ (∑ i ∈ E, a i ^ 2) * ∑ i ∈ E, (b i - 1) ^ 2 := hCS
    _ ≤ (∑ i ∈ s, a i * (a i - 1) + S) * S := mul_le_mul hA2 hB2 hBnn hP

theorem final_ineq (t M A S : ℤ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hA : 2 * A ≤ t * (t + 1) + 2 * t * M) (hS0 : 0 ≤ S) (hSM : S ≤ t * M)
    (hX : 0 ≤ t * t - A → (t * t - A) ^ 2 ≤ (t * (t - 1) + S) * S) : t ≤ 8 * M + 1 := by
  by_contra hc
  push Not at hc
  have h1 : t * (t - 1 - 2 * M) ≤ 2 * (t * t - A) := by nlinarith
  have h2 : 0 < t * (t - 1 - 2 * M) := by apply mul_pos <;> linarith
  have hX0 : 0 ≤ t * t - A := by linarith
  have h3 := hX hX0
  have h4 : (t * (t - 1) + S) * S ≤ (t * (t - 1) + t * M) * (t * M) := by
    apply mul_le_mul (by linarith) hSM hS0
    nlinarith
  have h5 : (t * (t - 1 - 2 * M)) ^ 2 ≤ 4 * (t * t - A) ^ 2 := by
    have := mul_le_mul h1 h1 h2.le (by linarith)
    nlinarith
  have h6 : (t - 1 - 2 * M) ^ 2 ≤ 4 * ((t - 1 + M) * M) := by
    have h7 : t ^ 2 * (t - 1 - 2 * M) ^ 2 ≤ t ^ 2 * (4 * ((t - 1 + M) * M)) := by nlinarith
    exact le_of_mul_le_mul_left h7 (pow_pos (by linarith) 2)
  nlinarith

variable {n : ℕ} {lines : Finset (Finset (Fin n))}

def ind (y : Fin n) (ℓ : Finset (Fin n)) : ℤ := if y ∈ ℓ then 1 else 0

theorem ind_nonneg (y : Fin n) (ℓ : Finset (Fin n)) : 0 ≤ ind y ℓ := by
  unfold ind; split_ifs <;> simp

theorem ind_mul_self (y : Fin n) (ℓ : Finset (Fin n)) : ind y ℓ * ind y ℓ = ind y ℓ := by
  unfold ind; split_ifs <;> simp

theorem sum_ind_mul (y : Fin n) (g : Finset (Fin n) → ℤ) :
    ∑ ℓ ∈ lines, ind y ℓ * g ℓ = ∑ ℓ ∈ lines.filter (y ∈ ·), g ℓ := by
  rw [sum_filter]; refine sum_congr rfl fun ℓ _ => ?_; unfold ind; split_ifs <;> simp

theorem sum_ind (x : Fin n) : ∑ ℓ ∈ lines, ind x ℓ = (degree lines x : ℤ) := by
  unfold degree ind; rw [card_filter]; push_cast; rfl

theorem card_filter_eq (L ℓ : Finset (Fin n)) :
    ∑ x ∈ L, ind x ℓ = ((L.filter (· ∈ ℓ)).card : ℤ) := by
  unfold ind; rw [card_filter]; push_cast; rfl

theorem pair_count (h : LinearSpace lines) {x y : Fin n} (hxy : x ≠ y) :
    ∑ ℓ ∈ lines, ind x ℓ * ind y ℓ = 1 := by
  obtain ⟨L, ⟨hL, hx, hy⟩, huniq⟩ := h.2 x y hxy
  rw [sum_eq_single L]
  · simp [ind, hx, hy]
  · intro ℓ hℓ hne
    unfold ind
    by_cases hxl : x ∈ ℓ
    · by_cases hyl : y ∈ ℓ
      · exact absurd (huniq ℓ ⟨hℓ, hxl, hyl⟩) hne
      · simp [hyl]
    · simp [hxl]
  · intro h'; exact absurd hL h'

theorem sum_prod (L H : Finset (Fin n)) :
    ∑ ℓ ∈ lines, (∑ x ∈ L, ind x ℓ) * (∑ y ∈ H, ind y ℓ) =
      ∑ x ∈ L, ∑ y ∈ H, ∑ ℓ ∈ lines, ind x ℓ * ind y ℓ := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

theorem point_sum_nat (h : LinearSpace lines) (y : Fin n) :
    ∑ ℓ ∈ lines.filter (y ∈ ·), (ℓ.card - 1) = n - 1 := by
  classical
  have hcover : univ.erase y = (lines.filter (y ∈ ·)).biUnion (fun ℓ => ℓ.erase y) := by
    ext z
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_filter]
    constructor
    · intro hz
      obtain ⟨L, ⟨hL, hy, hz'⟩, -⟩ := h.2 y z (Ne.symm hz)
      exact ⟨L, ⟨hL, hy⟩, hz, hz'⟩
    · rintro ⟨L, -, hz, -⟩; exact hz
  have hdisj : (↑(lines.filter (y ∈ ·)) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun ℓ => ℓ.erase y) := by
    intro L1 hL1 L2 hL2 hne
    simp only [coe_filter, Set.mem_setOf_eq] at hL1 hL2
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_erase] at hz1 hz2
    obtain ⟨L, -, huniq⟩ := h.2 y z (Ne.symm hz1.1)
    exact hne ((huniq L1 ⟨hL1.1, hL1.2, hz1.2⟩).trans (huniq L2 ⟨hL2.1, hL2.2, hz2.2⟩).symm)
  have := congrArg card hcover
  rw [card_biUnion hdisj, card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin] at this
  rw [this]
  refine sum_congr rfl fun ℓ hℓ => ?_
  rw [card_erase_of_mem (mem_filter.1 hℓ).2]

theorem point_sum_int (h : LinearSpace lines) (hn : 1 ≤ n) (y : Fin n) :
    ∑ ℓ ∈ lines, ind y ℓ * ((ℓ.card : ℤ) - 2) = (n : ℤ) - 1 - degree lines y := by
  rw [sum_ind_mul]
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (point_sum_nat h y)
  rw [Nat.cast_sum, Nat.cast_sub hn, Nat.cast_one] at h1
  have h2 : ∑ ℓ ∈ lines.filter (y ∈ ·), ((ℓ.card : ℤ) - 1) = (n : ℤ) - 1 := by
    rw [← h1]
    refine sum_congr rfl fun ℓ hℓ => ?_
    have := (h.1 ℓ (mem_filter.1 hℓ).1).1
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : ∑ ℓ ∈ lines.filter (y ∈ ·), ((ℓ.card : ℤ) - 2) =
      ∑ ℓ ∈ lines.filter (y ∈ ·), ((ℓ.card : ℤ) - 1) - (lines.filter (y ∈ ·)).card := by
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    push_cast; ring
  rw [h3, h2]
  rfl

theorem degree_le (h : LinearSpace lines) (y : Fin n) : degree lines y ≤ n - 1 := by
  have h1 := point_sum_nat h y
  have h2 := card_nsmul_le_sum (lines.filter (y ∈ ·)) (fun ℓ => ℓ.card - 1) 1
    (fun ℓ hℓ => by have := (h.1 ℓ (mem_filter.1 hℓ).1).1; omega)
  simp only [smul_eq_mul, mul_one] at h2
  unfold degree
  omega

/-- Key inequality for two disjoint sets of `t` points. -/
theorem two_sets (h : LinearSpace lines) (hn : 1 ≤ n) (L H : Finset (Fin n))
    (hLH : Disjoint L H) (t : ℕ) (hL : L.card = t) (hH : H.card = t) :
    let A : ℤ := ∑ x ∈ L, (degree lines x : ℤ)
    let B : ℤ := ∑ y ∈ H, ((n : ℤ) - 1 - degree lines y)
    0 ≤ A + B - t * t ∧
      (0 ≤ (t : ℤ) * t - A → ((t : ℤ) * t - A) ^ 2 ≤ (t * (t - 1) + (A + B - t * t)) * (A + B - t * t)) := by
  intro A B
  set a : Finset (Fin n) → ℤ := fun ℓ => ∑ x ∈ L, ind x ℓ with ha
  set b : Finset (Fin n) → ℤ := fun ℓ => ∑ y ∈ H, ind y ℓ with hb
  set r : Finset (Fin n) → ℤ := fun ℓ => (ℓ.card : ℤ) with hr
  have F1 : ∑ ℓ ∈ lines, a ℓ = A := by
    simp only [ha]; rw [sum_comm]; exact sum_congr rfl fun x _ => sum_ind x
  have F2 : ∑ ℓ ∈ lines, a ℓ * b ℓ = (t : ℤ) * t := by
    simp only [ha, hb]; rw [sum_prod]
    have hpc : ∀ x ∈ L, ∀ y ∈ H, ∑ ℓ ∈ lines, ind x ℓ * ind y ℓ = 1 := by
      intro x hx y hy
      refine pair_count h fun e => Finset.disjoint_left.1 hLH hx ?_
      rw [e]; exact hy
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => hpc x hx y hy]
    simp [hL, hH]
  have F3 : ∑ ℓ ∈ lines, a ℓ * a ℓ = A + (t : ℤ) * (t - 1) := by
    simp only [ha]; rw [sum_prod]
    have : ∀ x ∈ L, ∑ y ∈ L, ∑ ℓ ∈ lines, ind x ℓ * ind y ℓ =
        (degree lines x : ℤ) + ((t : ℤ) - 1) := by
      intro x hx
      rw [← add_sum_erase L _ hx]
      congr 1
      · simp_rw [ind_mul_self]; exact sum_ind x
      · rw [sum_congr rfl (fun y hy => pair_count h (Ne.symm (ne_of_mem_erase hy)))]
        rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one, hL]
        have : 1 ≤ t := by rw [← hL]; exact card_pos.2 ⟨x, hx⟩
        rw [Nat.cast_sub this, Nat.cast_one]
    rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul, hL]
  have F4 : ∑ ℓ ∈ lines, b ℓ * (r ℓ - 2) = B := by
    simp only [hb, hr, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun y _ => point_sum_int h hn y
  have hnn : ∀ ℓ ∈ lines, 0 ≤ a ℓ := fun ℓ _ => sum_nonneg fun x _ => ind_nonneg x ℓ
  have hnn' : ∀ ℓ ∈ lines, 0 ≤ b ℓ := fun ℓ _ => sum_nonneg fun x _ => ind_nonneg x ℓ
  have hab : ∀ ℓ ∈ lines, a ℓ + b ℓ ≤ r ℓ := by
    intro ℓ _
    simp only [ha, hb, hr, card_filter_eq]
    have hsub : L.filter (· ∈ ℓ) ∪ H.filter (· ∈ ℓ) ⊆ ℓ := by
      intro z hz; simp only [mem_union, mem_filter] at hz; tauto
    have := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_filter_filter hLH)] at this
    exact_mod_cast this
  have hr2 : ∀ ℓ ∈ lines, 2 ≤ r ℓ := by
    intro ℓ hℓ; simp only [hr]; exact_mod_cast (h.1 ℓ hℓ).1
  obtain ⟨hS, hX⟩ := abstract lines a b r hnn hnn' hab hr2
  have eS : ∑ ℓ ∈ lines, (a ℓ + b ℓ * (r ℓ - 2) - a ℓ * b ℓ) = A + B - t * t := by
    rw [sum_sub_distrib, sum_add_distrib, F1, F2, F4]
  have eX : ∑ ℓ ∈ lines, a ℓ * (b ℓ - 1) = (t : ℤ) * t - A := by
    rw [← F1, ← F2, ← sum_sub_distrib]; exact sum_congr rfl fun ℓ _ => by ring
  have eP : ∑ ℓ ∈ lines, a ℓ * (a ℓ - 1) = (t : ℤ) * (t - 1) := by
    have : ∑ ℓ ∈ lines, a ℓ * (a ℓ - 1) = ∑ ℓ ∈ lines, a ℓ * a ℓ - ∑ ℓ ∈ lines, a ℓ := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun ℓ _ => by ring
    rw [this, F3, F1]; ring
  rw [eS, eX, eP] at hX
  rw [eS] at hS
  exact ⟨hS, hX⟩

theorem hsumk : ∀ t : ℕ, 2 * ∑ k ∈ range t, (k : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
  intro t
  induction t with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem main (n : ℕ) (hn : 3 ≤ n) (lines : Finset (Finset (Fin n))) (h : LinearSpace lines) :
    17 * degreeSpectrum lines + 13 ≤ 16 * n := by
  classical
  have hdeg1 : ∀ x : Fin n, 1 ≤ degree lines x := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ x := by
      by_cases h0 : x.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
      · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    obtain ⟨L, ⟨hL, hx, -⟩, -⟩ := h.2 x y (Ne.symm hy)
    unfold degree
    exact card_pos.2 ⟨L, mem_filter.2 ⟨hL, hx⟩⟩
  have hdegn : ∀ x : Fin n, degree lines x ≤ n - 1 := degree_le h
  set D := (univ : Finset (Fin n)).image (degree lines) with hD
  set f := D.card with hf
  have hfspec : degreeSpectrum lines = f := rfl
  rw [hfspec]
  set u := D.orderEmbOfFin (rfl : D.card = f) with hu
  set U : ℕ → ℕ := fun k => if hk : k < f then u ⟨k, hk⟩ else 0 with hU
  have hUmem : ∀ k, k < f → U k ∈ D := by
    intro k hk; simp only [hU, dif_pos hk]; exact orderEmbOfFin_mem D _ _
  have hUmono : ∀ j k, j < k → k < f → U j < U k := by
    intro j k hjk hk
    simp only [hU, dif_pos hk, dif_pos (lt_trans hjk hk)]
    exact u.strictMono (Fin.mk_lt_mk.2 hjk)
  have hex : ∀ k : ℕ, ∃ x : Fin n, k < f → degree lines x = U k := by
    intro k
    by_cases hk : k < f
    · obtain ⟨x, -, hx⟩ := mem_image.1 (hUmem k hk); exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨0, by omega⟩, fun h' => absurd h' hk⟩
  choose P hP using hex
  have hf1 : 1 ≤ f := by
    rw [hf]; exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin n))⟩
  have hU0 : 1 ≤ U 0 := by rw [← hP 0 (by omega)]; exact hdeg1 _
  have hUlast : U (f - 1) ≤ n - 1 := by rw [← hP (f - 1) (by omega)]; exact hdegn _
  have hgap : ∀ j d, j + d < f → U j + d ≤ U (j + d) := by
    intro j d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hjd
      have h1 := ih (by omega)
      have h2 := hUmono (j + d) (j + d + 1) (by omega) (by omega)
      have e : j + (d + 1) = j + d + 1 := by omega
      rw [e]; omega
  have hfn : f ≤ n - 1 := by
    have := hgap 0 (f - 1) (by omega); simp only [zero_add] at this; omega
  set t := f / 2 with ht
  have hPinj : ∀ j k, j < f → k < f → P j = P k → j = k := by
    intro j k hj hk he
    have : U j = U k := by rw [← hP j hj, ← hP k hk, he]
    rcases lt_trichotomy j k with c | c | c
    · exact absurd this (ne_of_lt (hUmono j k c hk))
    · exact c
    · exact absurd this (ne_of_gt (hUmono k j c hj))
  set L := (range t).image P with hL
  set H := (range t).image (fun k => P (f - 1 - k)) with hH
  have hinjL : Set.InjOn P ↑(range t) := by
    intro j hj k hk he
    simp only [coe_range, Set.mem_Iio] at hj hk
    exact hPinj j k (by omega) (by omega) he
  have hinjH : Set.InjOn (fun k => P (f - 1 - k)) ↑(range t) := by
    intro j hj k hk he
    simp only [coe_range, Set.mem_Iio] at hj hk
    have := hPinj _ _ (by omega) (by omega) he
    omega
  have hLc : L.card = t := by rw [hL, card_image_of_injOn hinjL, card_range]
  have hHc : H.card = t := by rw [hH, card_image_of_injOn hinjH, card_range]
  have hdisj : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro x hxL hxH
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hxL
    obtain ⟨k, hk, hk'⟩ := mem_image.1 hxH
    rw [mem_range] at hj hk
    have := hPinj _ _ (by omega) (by omega) hk'
    omega
  obtain ⟨hS0, hX⟩ := two_sets h (by omega) L H hdisj t hLc hHc
  have eA : ∑ x ∈ L, (degree lines x : ℤ) = ∑ k ∈ range t, (U k : ℤ) := by
    rw [hL, sum_image hinjL]
    exact sum_congr rfl fun k hk => by rw [hP k (by rw [mem_range] at hk; omega)]
  have eB : ∑ y ∈ H, ((n : ℤ) - 1 - degree lines y) =
      ∑ k ∈ range t, ((n : ℤ) - 1 - U (f - 1 - k)) := by
    rw [hH, sum_image hinjH]
    exact sum_congr rfl fun k hk => by rw [hP (f - 1 - k) (by omega)]
  rw [eA, eB] at hS0 hX
  set M : ℤ := (n : ℤ) - 1 - f with hM
  have hM0 : 0 ≤ M := by rw [hM]; omega
  have hA : 2 * ∑ k ∈ range t, (U k : ℤ) ≤ t * (t + 1) + 2 * t * M := by
    have : ∑ k ∈ range t, (U k : ℤ) ≤ ∑ k ∈ range t, ((n : ℤ) - f + k) := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      have := hgap k (f - 1 - k) (by omega)
      have e : k + (f - 1 - k) = f - 1 := by omega
      rw [e] at this
      omega
    have e2 : ∑ k ∈ range t, ((n : ℤ) - f + k) = t * ((n : ℤ) - f) + ∑ k ∈ range t, (k : ℤ) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have e3 := hsumk t
    rw [hM]; nlinarith
  have hAB : ∑ k ∈ range t, (U k : ℤ) + ∑ k ∈ range t, ((n : ℤ) - 1 - U (f - 1 - k)) ≤
      t * t + t * M := by
    rw [← sum_add_distrib]
    have : ∑ k ∈ range t, ((U k : ℤ) + ((n : ℤ) - 1 - U (f - 1 - k))) ≤
        ∑ k ∈ range t, ((n : ℤ) - f + 2 * k) := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      have := hgap k (f - 1 - 2 * k) (by omega)
      have e : k + (f - 1 - 2 * k) = f - 1 - k := by omega
      rw [e] at this
      omega
    have e2 : ∑ k ∈ range t, ((n : ℤ) - f + 2 * k) = t * ((n : ℤ) - f) + 2 * ∑ k ∈ range t, (k : ℤ) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    have e3 := hsumk t
    rw [hM]; nlinarith
  have key := final_ineq (t : ℤ) M (∑ k ∈ range t, (U k : ℤ))
    (∑ k ∈ range t, (U k : ℤ) + ∑ k ∈ range t, ((n : ℤ) - 1 - U (f - 1 - k)) - t * t)
    (by positivity) hM0 hA hS0 (by linarith) hX
  rw [hM] at key
  omega

end PDSSol

theorem solution (n : ℕ) (hn : 3 ≤ n) (lines : Finset (Finset (Fin n)))
    (h : Prove2MePointDegreeSpectrum.LinearSpace lines) :
    17 * Prove2MePointDegreeSpectrum.degreeSpectrum lines + 13 ≤ 16 * n :=
  PDSSol.main n hn lines h
