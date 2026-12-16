-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.C2_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:14:53.91547+00:00
-- url     : https://prove2.me/submissions/2ee50592-c61c-489e-8a16-4d4122593e28

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
open AfifurrahmanWicaksono2026

open Polynomial

theorem solution (H α : ℕ) (h : α ≤ H) : C2 H α = 4 * H + 1 + 4 * M (H - α) H := by
  classical
  have hcp : ∀ A : Matrix (Fin 2) (Fin 2) ℤ, A.charpoly = (Polynomial.X - Polynomial.C ((α : ℕ) : ℤ)) ^ 2 ↔
      (A 0 0 + A 1 1 = 2 * (α : ℤ) ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = (α : ℤ) ^ 2) := by
    intro A
    have e : (Polynomial.X - Polynomial.C ((α : ℕ) : ℤ)) ^ 2 = Polynomial.X ^ 2 - Polynomial.C (2 * (α : ℤ)) * Polynomial.X + Polynomial.C ((α : ℤ) ^ 2) := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, e]
    constructor
    · intro hA
      have h1 := congrArg (fun p => Polynomial.coeff p 1) hA
      have h0 := congrArg (fun p => Polynomial.coeff p 0) hA
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h1 h0
      norm_num at h1 h0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h0⟩
      rw [h1, h0]
  set B := Finset.Icc (-(H : ℤ)) (H : ℤ) with hB
  set S := (B ×ˢ B ×ˢ B ×ˢ B).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
    x.1 + x.2.2.2 = 2 * (α : ℤ) ∧ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = (α : ℤ) ^ 2) with hS
  have hC : C2 H α = S.card := by
    unfold C2
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact
      { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1), by
          obtain ⟨A, hb, hc⟩ := A
          rw [hcp] at hc
          have := hb 0 0; have := hb 0 1; have := hb 1 0; have := hb 1 1
          simp only [abs_le] at *
          simp only [hS, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hc⟩⟩
        invFun := fun x => ⟨!![x.1.1, x.1.2.1; x.1.2.2.1, x.1.2.2.2], by
          obtain ⟨⟨a, b, c, d⟩, hx⟩ := x
          simp only [hS, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
          refine ⟨?_, ?_⟩
          · intro i j
            rw [abs_le]
            fin_cases i <;> fin_cases j <;> simp <;> omega
          · rw [hcp]; simpa using hx.2⟩
        left_inv := fun A => by
          apply Subtype.ext
          simp only
          exact (Matrix.eta_fin_two A.1).symm
        right_inv := fun x => by
          apply Subtype.ext
          simp }
  rw [hC, ← Finset.card_filter_add_card_filter_not (p := fun x : ℤ × ℤ × ℤ × ℤ => x.1 = (α : ℤ))]
  congr 1
  · -- p = 0 part
    set U := (B ×ˢ B).filter (fun y : ℤ × ℤ => y.1 * y.2 = 0) with hU
    have h1 : (S.filter (fun x : ℤ × ℤ × ℤ × ℤ => x.1 = α)).card = U.card := by
      apply Finset.card_nbij' (fun x => (x.2.1, x.2.2.1)) (fun y => ((α : ℤ), y.1, y.2, (α : ℤ)))
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hU, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx ⊢
        obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩, h1, h2⟩, h3⟩ := hx
        subst h3
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
        have : d = α := by omega
        subst this
        nlinarith
      · rintro ⟨b, c⟩ hy
        simp only [hS, hU, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hy ⊢
        obtain ⟨⟨⟨_, _⟩, _, _⟩, h0⟩ := hy
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, by ring, ?_⟩, trivial⟩
        rw [h0]; ring
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx
        obtain ⟨⟨_, ⟨h1, _⟩⟩, h3⟩ := hx
        simp only [Prod.mk.injEq]
        refine ⟨h3.symm, trivial, trivial, by omega⟩
      · rintro ⟨b, c⟩ _
        rfl
    rw [h1]
    have h2 : U.card = ∑ b ∈ B, (1 + if b = 0 then 2 * H else 0) := by
      rw [hU, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      by_cases hb0 : b = 0
      · subst hb0
        simp only [zero_mul, if_true]
        rw [Finset.sum_const, smul_eq_mul, mul_one, hB, Int.card_Icc]
        omega
      · simp only [hb0, if_false, mul_eq_zero, false_or, add_zero]
        rw [Finset.sum_ite_eq']
        simp only [hB, Finset.mem_Icc]
        rw [if_pos (by omega)]
    rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [hB, Finset.mem_Icc, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
    rw [if_pos (by omega)]
    omega
  · -- p ≠ 0 part
    unfold M
    set Mf := (Finset.Icc 1 (H - α) ×ˢ Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
      (fun x : ℕ × ℕ × ℕ => x.1 ^ 2 = x.2.1 * x.2.2) with hMf
    have key : (S.filter (fun x : ℤ × ℤ × ℤ × ℤ => ¬ x.1 = (α : ℤ))).card
        = ((Finset.univ : Finset (Bool × Bool)) ×ˢ Mf).card := by
      apply Finset.card_nbij'
        (fun x : ℤ × ℤ × ℤ × ℤ => ((decide (0 < x.1 - α), decide (0 < x.2.1)),
          ((x.1 - α).natAbs, x.2.1.natAbs, x.2.2.1.natAbs)))
        (fun y : (Bool × Bool) × ℕ × ℕ × ℕ =>
          ((α : ℤ) + (if y.1.1 then (y.2.1 : ℤ) else -(y.2.1 : ℤ)),
           (if y.1.2 then (y.2.2.1 : ℤ) else -(y.2.2.1 : ℤ)),
           (if y.1.2 then -(y.2.2.2 : ℤ) else (y.2.2.2 : ℤ)),
           (α : ℤ) - (if y.1.1 then (y.2.1 : ℤ) else -(y.2.1 : ℤ))))
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx
        obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hd1, hd2⟩, ht, hdet⟩, hne⟩ := hx
        have hd : d = 2 * α - a := by omega
        subst hd
        have hbc : b * c = -(a - α) ^ 2 := by linear_combination (-1 : ℤ) * hdet
        have hne' : a - α ≠ 0 := sub_ne_zero.mpr hne
        have hpos : 0 < (a - α) ^ 2 := by positivity
        have hb0 : b ≠ 0 := by rintro rfl; simp at hbc; linarith
        have hc0 : c ≠ 0 := by rintro rfl; simp at hbc; linarith
        simp only [hMf, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_Icc, Finset.mem_coe]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
        rw [← Int.natAbs_mul, ← Int.natAbs_pow, hbc, Int.natAbs_neg]
      · rintro ⟨⟨s1, s2⟩, ⟨p, q, r⟩⟩ hy
        simp only [hMf, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_Icc, Finset.mem_coe] at hy
        obtain ⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hr1, hr2⟩, hpqr⟩ := hy
        have hpqr' : (p : ℤ) ^ 2 = q * r := by exact_mod_cast hpqr
        cases s1 <;> cases s2 <;>
          simp only [hS, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe,
            if_true, if_false, Bool.false_eq_true] <;>
          exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩,
            by ring, by linear_combination (-1 : ℤ) * hpqr'⟩, by omega⟩
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx
        obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hd1, hd2⟩, ht, hdet⟩, hne⟩ := hx
        have hd : d = 2 * α - a := by omega
        subst hd
        have hbc : b * c = -(a - α) ^ 2 := by linear_combination (-1 : ℤ) * hdet
        have hne' : a - α ≠ 0 := sub_ne_zero.mpr hne
        have hpos : 0 < (a - α) ^ 2 := by positivity
        have hneg : b * c < 0 := by linarith
        simp only [Prod.mk.injEq, decide_eq_true_eq]
        rcases mul_neg_iff.mp hneg with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · split_ifs <;> omega
        · split_ifs <;> omega
      · rintro ⟨⟨s1, s2⟩, ⟨p, q, r⟩⟩ hy
        simp only [hMf, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_Icc, Finset.mem_coe] at hy
        obtain ⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hr1, hr2⟩, hpqr⟩ := hy
        cases s1 <;> cases s2 <;> simp [Prod.ext_iff] <;> omega
    rw [key, Finset.card_product]
    simp


