-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.N2_eq_Mtup
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:29:32.405338+00:00
-- url     : https://prove2.me/submissions/ecbcf6be-8cd9-4b1d-922b-ec335ee67232

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
open AfifurrahmanWicaksono2026

open Polynomial

theorem solution (H : ℕ) : N 2 H = 4 * H * (2 * H + 1) + 4 * Mtup H := by
  have diag_iff : ∀ A : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsDiagonalizableC A ↔ ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 = 0 ∧
      ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1)) := by
    intro A
    set a := A 0 0 with ha
    set b := A 0 1 with hb
    set c := A 1 0 with hc
    set d := A 1 1 with hd
    have hB : toC A = !![(a : ℂ), b; c, d] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toC, ha, hb, hc, hd]
    constructor
    · intro hnd
      by_contra hcon
      apply hnd
      unfold IsDiagonalizableC
      rw [hB]
      by_cases hbc : b = 0 ∧ c = 0
      · refine ⟨1, isUnit_one, ![(a : ℂ), d], ?_⟩
        rw [hbc.1, hbc.2]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · have hdisc : (a - d) ^ 2 + 4 * b * c ≠ 0 := by
          intro h0; apply hcon; refine ⟨h0, ?_⟩; rintro ⟨h1, h2, _⟩; exact hbc ⟨h1, h2⟩
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (((a : ℂ) - d) ^ 2 + 4 * b * c)
        have hs0 : s ≠ 0 := by
          rintro rfl; apply hdisc; exact_mod_cast (by simpa using hs : ((a : ℂ) - d) ^ 2 + 4 * b * c = 0)
        set l1 : ℂ := ((a : ℂ) + d + s) / 2 with hl1
        set l2 : ℂ := ((a : ℂ) + d - s) / 2 with hl2
        have r1 : l1 ^ 2 - ((a : ℂ) + d) * l1 + ((a : ℂ) * d - (b : ℂ) * c) = 0 := by
          rw [hl1]; linear_combination (1/4 : ℂ) * hs.symm
        have r2 : l2 ^ 2 - ((a : ℂ) + d) * l2 + ((a : ℂ) * d - (b : ℂ) * c) = 0 := by
          rw [hl2]; linear_combination (1/4 : ℂ) * hs.symm
        have hl12 : l1 - l2 = s := by rw [hl1, hl2]; ring
        by_cases hc0 : c = 0
        · have hb0 : b ≠ 0 := fun h => hbc ⟨h, hc0⟩
          have hcC : (c : ℂ) = 0 := by exact_mod_cast hc0
          have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
          let P : Matrix (Fin 2) (Fin 2) ℂ := !![l1 - d, b; l2 - d, b]
          have hdet : P.det ≠ 0 := by
            simp only [P, Matrix.det_fin_two_of]
            have : (l1 - d) * b - b * (l2 - d) = b * s := by rw [← hl12]; ring
            rw [this]; exact mul_ne_zero hbC hs0
          have hPA : P * !![(a : ℂ), b; c, d] = Matrix.diagonal ![l1, l2] * P := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Matrix.mul_apply, Fin.sum_univ_two, hcC] <;>
              first
              | ring1
              | linear_combination r1
              | linear_combination r2
              | linear_combination (-1 : ℂ) * r1
              | linear_combination (-1 : ℂ) * r2
              | linear_combination (-1 : ℂ) * r1 - (b : ℂ) * hcC
              | linear_combination (-1 : ℂ) * r2 - (b : ℂ) * hcC
              | linear_combination r1 + (b : ℂ) * hcC
              | linear_combination r2 + (b : ℂ) * hcC
          refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr (IsUnit.mk0 _ hdet), ![l1, l2], ?_⟩
          rw [hPA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdet), Matrix.mul_one]
        · have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
          let P : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), l1 - a; c, l2 - a]
          have hdet : P.det ≠ 0 := by
            simp only [P, Matrix.det_fin_two_of]
            have : (c : ℂ) * (l2 - a) - (l1 - a) * c = -(c * s) := by rw [← hl12]; ring
            rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hcC hs0)
          have hPA : P * !![(a : ℂ), b; c, d] = Matrix.diagonal ![l1, l2] * P := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;>
              first
              | ring1
              | linear_combination r1
              | linear_combination r2
              | linear_combination (-1 : ℂ) * r1
              | linear_combination (-1 : ℂ) * r2
              | linear_combination (-1 : ℂ) * r1 - (b : ℂ) * hcC
              | linear_combination (-1 : ℂ) * r2 - (b : ℂ) * hcC
              | linear_combination r1 + (b : ℂ) * hcC
              | linear_combination r2 + (b : ℂ) * hcC
          refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr (IsUnit.mk0 _ hdet), ![l1, l2], ?_⟩
          rw [hPA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdet), Matrix.mul_one]
    · rintro ⟨hdisc, hns⟩ ⟨P, hP, dd, hPD⟩
      rw [hB] at hPD
      set Bm : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), b; c, d] with hBm
      have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
      have htr : (Matrix.diagonal dd).trace = Bm.trace := by
        rw [← hPD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
      have hdt : (Matrix.diagonal dd).det = Bm.det := by
        rw [← hPD, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_comm, ← mul_assoc,
          Ring.inverse_mul_cancel _ hPdet, one_mul]
      simp [Matrix.trace_fin_two, Matrix.det_fin_two, hBm, Fin.prod_univ_two] at htr hdt
      have hdiscC : ((a : ℂ) - d) ^ 2 + 4 * b * c = 0 := by exact_mod_cast hdisc
      have heq : dd 0 = dd 1 := by
        have : (dd 0 - dd 1) ^ 2 = 0 := by
          linear_combination (dd 0 + dd 1 + (a + d)) * htr - 4 * hdt + hdiscC
        exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
      have hdiag : Matrix.diagonal dd = (dd 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
      have hBeq : Bm = (dd 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have : Bm = P⁻¹ * (P * Bm * P⁻¹) * P := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul,
            Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
        rw [this, hPD, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.nonsing_inv_mul _ hPdet]
      have e01 := congrFun (congrFun hBeq 0) 1
      have e10 := congrFun (congrFun hBeq 1) 0
      have e00 := congrFun (congrFun hBeq 0) 0
      have e11 := congrFun (congrFun hBeq 1) 1
      simp [hBm] at e01 e10 e00 e11
      apply hns
      refine ⟨e01, e10, ?_⟩
      have : (a : ℂ) = d := by rw [e00, e11]
      exact_mod_cast this
  classical
  set B := Finset.Icc (-(H : ℤ)) (H : ℤ) with hBdef
  have toFin : ∀ (Q : ℤ × ℤ × ℤ × ℤ → Prop) [DecidablePred Q] (R : Matrix (Fin 2) (Fin 2) ℤ → Prop),
      (∀ A, R A ↔ Q (A 0 0, A 0 1, A 1 0, A 1 1)) →
      Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ // InBox H A ∧ R A} = ((B ×ˢ B ×ˢ B ×ˢ B).filter Q).card := by
    intro Q _ R hR
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact
      { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1), by
          obtain ⟨A, hb, hc⟩ := A
          rw [hR] at hc
          have h00 := hb 0 0; have h01 := hb 0 1; have h10 := hb 1 0; have h11 := hb 1 1
          rw [abs_le] at h00 h01 h10 h11
          simp only [hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hc⟩⟩
        invFun := fun x => ⟨!![x.1.1, x.1.2.1; x.1.2.2.1, x.1.2.2.2], by
          obtain ⟨⟨a, b, c, d⟩, hx⟩ := x
          simp only [hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
          refine ⟨?_, ?_⟩
          · intro i j
            rw [abs_le]
            fin_cases i <;> fin_cases j <;> simp <;> omega
          · rw [hR]; simpa using hx.2⟩
        left_inv := fun A => by
          apply Subtype.ext
          simp only
          exact (Matrix.eta_fin_two A.1).symm
        right_inv := fun x => by
          apply Subtype.ext
          simp }
  set S := (B ×ˢ B ×ˢ B ×ˢ B).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      (x.1 - x.2.2.2) ^ 2 + 4 * x.2.1 * x.2.2.1 = 0 ∧ ¬ (x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.1 = x.2.2.2)) with hS
  have hN : N 2 H = S.card := by
    unfold N
    apply toFin _ (fun A => ¬ IsDiagonalizableC A)
    intro A
    rw [diag_iff]
  rw [hN, ← Finset.card_filter_add_card_filter_not (p := fun x : ℤ × ℤ × ℤ × ℤ => x.1 = x.2.2.2)]
  congr 1
  · set U := ({(0 : ℤ)} ×ˢ B.erase 0) ∪ (B.erase 0 ×ˢ {(0 : ℤ)}) with hU
    have hUc : U.card = 4 * H := by
      rw [hU, Finset.card_union_of_disjoint]
      · rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_erase_of_mem,
          hBdef, Int.card_Icc]
        · omega
        · rw [hBdef, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.1.1 h1.1
    have : (S.filter (fun x : ℤ × ℤ × ℤ × ℤ => x.1 = x.2.2.2)).card = (B ×ˢ U).card := by
      apply Finset.card_nbij' (fun x => (x.1, x.2.1, x.2.2.1)) (fun y => (y.1, y.2.1, y.2.2, y.1))
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hU, hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe,
          Finset.mem_union, Finset.mem_singleton, Finset.mem_erase] at hx ⊢
        obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hd1, hd2⟩, hdisc, hns⟩, had⟩ := hx
        subst had
        have hbc : b * c = 0 := by nlinarith
        refine ⟨⟨ha1, ha2⟩, ?_⟩
        rcases mul_eq_zero.mp hbc with h | h
        · subst h
          left; refine ⟨rfl, fun hc0 => hns ⟨rfl, hc0, rfl⟩, by omega, by omega⟩
        · subst h
          right; refine ⟨⟨fun hb0 => hns ⟨hb0, rfl, rfl⟩, by omega, by omega⟩, rfl⟩
      · rintro ⟨a, b, c⟩ hy
        simp only [hS, hU, hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe,
          Finset.mem_union, Finset.mem_singleton, Finset.mem_erase] at hy ⊢
        obtain ⟨⟨ha1, ha2⟩, h⟩ := hy
        rcases h with ⟨rfl, hc0, hc1, hc2⟩ | ⟨⟨hb0, hb1, hb2⟩, rfl⟩
        · refine ⟨⟨⟨⟨ha1, ha2⟩, ⟨by omega, by omega⟩, ⟨hc1, hc2⟩, ha1, ha2⟩, by ring, ?_⟩, trivial⟩
          rintro ⟨_, h, _⟩; exact hc0 h
        · refine ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨by omega, by omega⟩, ha1, ha2⟩, by ring, ?_⟩, trivial⟩
          rintro ⟨h, _, _⟩; exact hb0 h
      · rintro ⟨a, b, c, d⟩ hx
        simp only [Finset.mem_coe, Finset.mem_filter] at hx
        simp only [Prod.mk.injEq]
        exact ⟨trivial, trivial, trivial, hx.2⟩
      · intro y _; rfl
    rw [this, Finset.card_product, hUc, hBdef, Int.card_Icc]
    have : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
    rw [this]; ring
  · unfold Mtup
    set Mf := (Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
      Finset.Icc (1 : ℤ) (H : ℤ)).filter
      (fun x => x.2.2.2 ^ 2 = x.2.1 * x.2.2.1 ∧ x.2.2.2 ≤ (H : ℤ) - (x.1.natAbs : ℤ)) with hMf
    have key : (S.filter (fun x : ℤ × ℤ × ℤ × ℤ => ¬ x.1 = x.2.2.2)).card
        = ((Finset.univ : Finset (Bool × Bool)) ×ˢ Mf).card := by
      apply Finset.card_nbij'
        (fun x : ℤ × ℤ × ℤ × ℤ => ((decide (0 < x.1 - x.2.2.2), decide (0 < x.2.1)),
          ((x.1 + x.2.2.2) / 2, (x.2.1.natAbs : ℤ), (x.2.2.1.natAbs : ℤ), (((x.1 - x.2.2.2) / 2).natAbs : ℤ))))
        (fun y : (Bool × Bool) × ℤ × ℤ × ℤ × ℤ =>
          (y.2.1 + (if y.1.1 then y.2.2.2.2 else -y.2.2.2.2),
           (if y.1.2 then y.2.2.1 else -y.2.2.1),
           (if y.1.2 then -y.2.2.2.1 else y.2.2.2.1),
           y.2.1 - (if y.1.1 then y.2.2.2.2 else -y.2.2.2.2)))
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx
        obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hd1, hd2⟩, hdisc, hns⟩, hne⟩ := hx
        obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (a - d)
        · have hk0 : k ≠ 0 := by rintro rfl; omega
          have hbc : b * c = -k ^ 2 := by
            have : (a - d) ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
            linarith
          have hpos : 0 < k ^ 2 := by positivity
          have hb0 : b ≠ 0 := by
            rintro rfl; apply hk0
            have h0 : k ^ 2 = 0 := by linarith
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
          have hc0 : c ≠ 0 := by
            rintro rfl; apply hk0
            have h0 : k ^ 2 = 0 := by linarith
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
          have hk2 : (a - d) / 2 = k := by omega
          simp only [hMf, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_Icc, Finset.mem_coe, hk2]
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, ?_, by omega⟩
          rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, ← abs_mul, hbc,
            abs_neg, abs_of_nonneg (sq_nonneg k)]
        · exfalso
          have : 4 * (-(b * c) - k * k - k) = 1 := by
            linear_combination (-1 : ℤ) * hdisc + (a - d + 2 * k + 1) * hk
          generalize (-(b * c) - k * k - k) = t at this
          omega
      · rintro ⟨⟨s1, s2⟩, ⟨α, q, r, p⟩⟩ hy
        simp only [hMf, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_Icc, Finset.mem_coe] at hy
        obtain ⟨⟨⟨hα1, hα2⟩, ⟨hq1, hq2⟩, ⟨hr1, hr2⟩, hp1, hp2⟩, hpqr, hpα⟩ := hy
        cases s1 <;> cases s2 <;>
          simp only [hS, hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe,
            if_true, if_false, Bool.false_eq_true] <;>
          refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩,
            by linear_combination 4 * hpqr, by omega⟩, by omega⟩
      · rintro ⟨a, b, c, d⟩ hx
        simp only [hS, hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx
        obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hd1, hd2⟩, hdisc, hns⟩, hne⟩ := hx
        obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (a - d)
        · have hk0 : k ≠ 0 := by rintro rfl; omega
          have hbc : b * c = -k ^ 2 := by
            have : (a - d) ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
            linarith
          have hpos : 0 < k ^ 2 := by positivity
          have hneg : b * c < 0 := by linarith
          have hk2 : (a - d) / 2 = k := by omega
          simp only [Prod.mk.injEq, decide_eq_true_eq, hk2]
          rcases mul_neg_iff.mp hneg with ⟨hb, hc⟩ | ⟨hb, hc⟩
          · split_ifs <;> omega
          · split_ifs <;> omega
        · exfalso
          have : 4 * (-(b * c) - k * k - k) = 1 := by
            linear_combination (-1 : ℤ) * hdisc + (a - d + 2 * k + 1) * hk
          generalize (-(b * c) - k * k - k) = t at this
          omega
      · rintro ⟨⟨s1, s2⟩, ⟨α, q, r, p⟩⟩ hy
        simp only [hMf, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_Icc, Finset.mem_coe] at hy
        obtain ⟨⟨⟨hα1, hα2⟩, ⟨hq1, hq2⟩, ⟨hr1, hr2⟩, hp1, hp2⟩, hpqr, hpα⟩ := hy
        cases s1 <;> cases s2 <;>
          simp only [Prod.mk.injEq, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq,
            decide_eq_false_iff_not, Bool.decide_eq_true, Bool.decide_eq_false] <;> omega
    rw [key, Finset.card_product]
    simp


