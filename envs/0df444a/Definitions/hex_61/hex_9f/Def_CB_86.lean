-- Prove2me | Definitions.hex_61.hex_9f.Def_CB_86
-- name    : CB_86
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:18.75661+00:00
-- url     : https://prove2.me/theorems/619f8cb4-4ff1-5c9f-a212-033e56add3c9
-- title:
--   Coordinating Boundaries library, part 86
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.CCount` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_85`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_2b.hex_f1.Def_CB_85

section
namespace CoordBoundaries.Throughput.M2.CC
open Alg Smp
abbrev colourful (S : Finset ℕ) (ρ : List ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ρ.getD a 0 = ρ.getD b 0 → a = b
theorem card_inj {n L : ℕ} (S' : Finset (Fin n)) :
    Fintype.card {u : Fin n → Fin L // ∀ i ∈ S', ∀ j ∈ S', u i = u j → i = j} =
      L.descFactorial S'.card * L ^ (n - S'.card) := by
  classical
  have e : {u : Fin n → Fin L // ∀ i ∈ S', ∀ j ∈ S', u i = u j → i = j} ≃
      {f : {i // i ∈ S'} → Fin L // Function.Injective f} × ({i // ¬ i ∈ S'} → Fin L) := by
    refine (Equiv.subtypeEquiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S') (fun _ => Fin L))
      ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd
    intro u
    simp only [Equiv.piEquivPiSubtypeProd_apply]
    constructor
    · intro h a b hab
      exact Subtype.ext (h a.1 a.2 b.1 b.2 hab)
    · intro h i hi j hj hij
      exact congrArg Subtype.val (h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_congr
    (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq, Fintype.card_fun]
  simp only [Fintype.card_coe, Fintype.card_fin]
  congr 1
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
theorem desc_ge (L s : ℕ) (h : s ≤ L) : s.factorial * L ^ s ≤ L.descFactorial s * s ^ s := by
  have h1 : s.factorial * L ^ s = ∏ i ∈ Finset.range s, ((s - i) * L) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_self]
  have h2 : L.descFactorial s * s ^ s = ∏ i ∈ Finset.range s, ((L - i) * s) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range]
  rw [h1, h2]
  refine Finset.prod_le_prod' fun i hi => ?_
  rw [Finset.mem_range] at hi
  have : i * s ≤ i * L := Nat.mul_le_mul_left _ h
  zify [le_of_lt hi, le_trans (le_of_lt hi) h]
  push_cast
  nlinarith
theorem frac_ge {n L : ℕ} (S' : Finset (Fin n)) (hL : S'.card ≤ L) (hL0 : 0 < L) :
    Real.exp (-(S'.card : ℝ)) ≤
      (Fintype.card {u : Fin n → Fin L // ∀ i ∈ S', ∀ j ∈ S', u i = u j → i = j} : ℝ) / (L : ℝ) ^ n := by
  set s := S'.card with hs
  have hsn : s ≤ n := by
    have := S'.card_le_univ; simpa using this
  rw [card_inj]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL0
  · have hpow : (L : ℝ) ^ n = (L : ℝ) ^ s * (L : ℝ) ^ (n - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hsn]
    have hpos2 : (0 : ℝ) < (L : ℝ) ^ (n - s) := by positivity
    have hpos1 : (0 : ℝ) < (L : ℝ) ^ s := by positivity
    push_cast
    rw [hpow, mul_div_mul_right _ _ (ne_of_gt hpos2)]
    have hd := desc_ge L s hL
    have hd' : (s.factorial : ℝ) * (L : ℝ) ^ s ≤ (L.descFactorial s : ℝ) * (s : ℝ) ^ s := by
      exact_mod_cast hd
    have hex := Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg _) s
    have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [← hs, h0]; simp
    · have hss : (0 : ℝ) < (s : ℝ) ^ s := by positivity
      have h3 : Real.exp (-(s : ℝ)) * Real.exp (s : ℝ) = 1 := by
        rw [← Real.exp_add]; simp
      rw [le_div_iff₀ hpos1]
      have h4 : (s : ℝ) ^ s ≤ Real.exp s * s.factorial := by
        rwa [div_le_iff₀ hfac] at hex
      have h5 : Real.exp (-(s : ℝ)) * (s : ℝ) ^ s ≤ s.factorial := by
        calc Real.exp (-(s : ℝ)) * (s : ℝ) ^ s ≤ Real.exp (-(s : ℝ)) * (Real.exp s * s.factorial) :=
              mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
          _ = s.factorial := by rw [← mul_assoc, h3, one_mul]
      have h6 : Real.exp (-(s : ℝ)) * (s : ℝ) ^ s * (L : ℝ) ^ s ≤ (L.descFactorial s : ℝ) * (s : ℝ) ^ s :=
        le_trans (mul_le_mul_of_nonneg_right h5 hpos1.le) hd'
      nlinarith
end CoordBoundaries.Throughput.M2.CC
end


