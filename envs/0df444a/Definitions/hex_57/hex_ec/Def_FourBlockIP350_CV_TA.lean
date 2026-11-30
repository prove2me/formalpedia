-- Prove2me | Definitions.hex_57.hex_ec.Def_FourBlockIP350_CV_TA
-- name    : FourBlockIP350_CV_TA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:59.112029+00:00
-- url     : https://prove2.me/theorems/57ec9378-a4aa-490c-84fa-f9c462a30ec0
-- title:
--   Convic minimization: size-invariant helpers
-- statement:
--   Auxiliary bounds for the size invariant of the convic minimization algorithm (VGZC20 with LLL).
--
--   1. Integrality and denominator calculus for the shallow-cut update.
--   2. Hadamard's inequality and the adjugate bound $\mathrm{adj}(M)_{ij}^2\,\|\mathrm{col}_i\|^2\le\prod_l\|\mathrm{col}_l\|^2$.
--   3. List formulas for the children of a thin step.
--   4. The total step budget: for a section in the invariant, the run finishes within the padding budget $\mathrm{convNeed}(d)$.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem zipWith_sum_eq {α : Type} [AddCommMonoid α] (f : α → α → α) :
    ∀ (m : ℕ) (a b : List α) (d : α), a.length = m → b.length = m →
      (List.zipWith f a b).sum = ∑ i : Fin m, f (a.getD i d) (b.getD i d)
  | 0, [], [], _, _, _ => by simp
  | m + 1, x :: a, y :: b, d, ha, hb => by
    simp only [List.length_cons, add_left_inj] at ha hb
    rw [Fin.sum_univ_succ]
    simp only [List.zipWith_cons_cons, List.sum_cons, Fin.val_zero, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ]
    rw [zipWith_sum_eq f m a b d ha hb]
theorem dotQ_eq_sum (m : ℕ) (a b : QV) (ha : a.length = m) (hb : b.length = m) :
    dotQ a b = ∑ i : Fin m, a.getD i 0 * b.getD i 0 := by
  unfold dotQ; exact zipWith_sum_eq (· * ·) m a b 0 ha hb
theorem sqNormQ_eq_sum (m : ℕ) (a : QV) (ha : a.length = m) :
    sqNormQ a = ∑ i : Fin m, a.getD i 0 ^ 2 := by
  unfold sqNormQ; rw [dotQ_eq_sum m a a ha ha]; simp [sq]
theorem mvQ_length (A : QM) (v : QV) : (mvQ A v).length = A.length := by simp [mvQ]
theorem mvQ_getD (A : QM) (v : QV) (i : ℕ) (hi : i < A.length) :
    (mvQ A v).getD i 0 = dotQ (A.getD i []) v := by
  unfold mvQ
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]
theorem colZ_length (A : ZM) (j : ℕ) : (colZ A j).length = A.length := by simp [colZ]
theorem castV_eq (a : ZV) : castV a = a.map (fun x : ℤ => (x : ℚ)) := by
  unfold castV
  induction a with
  | nil => rfl
  | cons x a ih => simp_all
theorem castV_length (a : ZV) : (castV a).length = a.length := by simp [castV_eq]
theorem castV_getD (a : ZV) (i : ℕ) : (castV a).getD i 0 = ((a.getD i 0 : ℤ) : ℚ) := by
  rw [castV_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map]
  cases a[i]? <;> simp
theorem colZ_getD (A : ZM) (i j : ℕ) (hi : i < A.length) :
    (colZ A j).getD i 0 = (A.getD i []).getD j 0 := by
  unfold colZ
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]
theorem mvQ_col_entry (m : ℕ) (Bi : QM) (H : ZM) (hBi : IsSqM m Bi) (hH : IsSqM m H)
    (i j : Fin m) :
    (mvQ Bi (castV (colZ H j))).getD i 0 =
      (toMQ m Bi * (toMZ m H).map (Int.cast : ℤ → ℚ)) i j := by
  rw [mvQ_getD _ _ _ (by rw [hBi.1]; exact i.2)]
  have hr : (Bi.getD i []).length = m :=
    hBi.2 _ (by rw [List.getD_eq_getElem _ _ (by rw [hBi.1]; exact i.2)]; exact List.getElem_mem _)
  rw [dotQ_eq_sum m _ _ hr (by rw [castV_length, colZ_length, hH.1])]
  simp only [Matrix.mul_apply, toMQ, toMZ, Matrix.of_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [castV_getD, colZ_getD _ _ _ (by rw [hH.1]; exact l.2)]
theorem tauSq_getD (S : Sec) (H : ZM) (hBi : IsSqM S.m S.Bi) (hH : IsSqM S.m H) (j : Fin S.m) :
    (tauSq S H).getD j 0 =
      ∑ i : Fin S.m, ((toMQ S.m S.Bi * (toMZ S.m H).map (Int.cast : ℤ → ℚ)) i j) ^ 2 := by
  unfold tauSq
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rw [sqNormQ_eq_sum S.m _ (by rw [mvQ_length, hBi.1])]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mvQ_col_entry S.m S.Bi H hBi hH i j]
theorem tauSq_length (S : Sec) (H : ZM) : (tauSq S H).length = S.m := by simp [tauSq]
theorem isThin_false (S : Sec) (H : ZM) (h : isThin S H = false) :
    ∀ x ∈ tauSq S H, x ≤ sigSq S.m := by
  intro x hx
  unfold isThin at h
  have := List.any_eq_false.mp h x hx
  simpa using this
theorem gam_pos (m : ℕ) (hm : 0 < m) : 0 < gam m := by
  unfold gam apar aperp
  have : (1 : ℚ) ≤ m := by exact_mod_cast hm
  apply mul_pos
  · rw [sub_pos, div_lt_one (by positivity)]; linarith
  · positivity
theorem gam_ge_half (m : ℕ) (hm : 0 < m) : (1 : ℚ) / 2 ≤ gam m := by
  unfold gam apar aperp
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hp : (1 : ℚ) ≤ (1 + 1 / (64 * (m : ℚ) ^ 2)) ^ (m - 1) :=
    one_le_pow₀ (by have : (0 : ℚ) ≤ 1 / (64 * (m : ℚ) ^ 2) := by positivity
                    linarith)
  have ha : (1 : ℚ) / 2 ≤ 1 - 1 / (16 * (m : ℚ)) := by
    have : 1 / (16 * (m : ℚ)) ≤ 1 / 16 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    linarith
  calc (1 : ℚ) / 2 = 1 / 2 * 1 := by ring
    _ ≤ _ := mul_le_mul ha hp (by norm_num) (by linarith)
theorem gam_real_le_exp (m : ℕ) (hm : 0 < m) :
    ((gam m : ℚ) : ℝ) ≤ Real.exp (-3 / (64 * (m : ℝ))) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gam apar aperp
  push_cast
  have ha : (1 : ℝ) - 1 / (16 * m) ≤ Real.exp (-(1 / (16 * m))) := by
    have := Real.add_one_le_exp (-(1 / (16 * (m : ℝ)))); linarith
  have hb : (1 + 1 / (64 * (m : ℝ) ^ 2)) ^ (m - 1) ≤ Real.exp (1 / (64 * m)) := by
    have hx : (1 + 1 / (64 * (m : ℝ) ^ 2)) ≤ Real.exp (1 / (64 * (m : ℝ) ^ 2)) := by
      have := Real.add_one_le_exp (1 / (64 * (m : ℝ) ^ 2)); linarith
    calc (1 + 1 / (64 * (m : ℝ) ^ 2)) ^ (m - 1) ≤ Real.exp (1 / (64 * (m : ℝ) ^ 2)) ^ (m - 1) :=
          pow_le_pow_left₀ (by positivity) hx _
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * (1 / (64 * (m : ℝ) ^ 2))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / (64 * m)) := by
          apply Real.exp_le_exp.mpr
          have hc : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
          calc ((m - 1 : ℕ) : ℝ) * (1 / (64 * (m : ℝ) ^ 2)) ≤ m * (1 / (64 * (m : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 1 / (64 * m) := by field_simp
  have ha0 : (0 : ℝ) ≤ 1 - 1 / (16 * m) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  calc (1 - 1 / (16 * (m : ℝ))) * (1 + 1 / (64 * (m : ℝ) ^ 2)) ^ (m - 1)
      ≤ Real.exp (-(1 / (16 * m))) * Real.exp (1 / (64 * m)) :=
        mul_le_mul ha hb (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-3 / (64 * (m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
theorem gam_le_one (m : ℕ) (hm : 0 < m) : gam m ≤ 1 := by
  have h := gam_real_le_exp m hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : Real.exp (-3 / (64 * (m : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  exact_mod_cast h.trans this
theorem gam_pow_le_half (m : ℕ) (hm : 0 < m) : gam m ^ (16 * m) ≤ 1 / 2 := by
  have h := gam_real_le_exp m hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg0 : (0 : ℝ) ≤ ((gam m : ℚ) : ℝ) := by exact_mod_cast (gam_pos m hm).le
  have key : ((gam m : ℚ) : ℝ) ^ (16 * m) ≤ 1 / 2 := by
    calc ((gam m : ℚ) : ℝ) ^ (16 * m) ≤ Real.exp (-3 / (64 * (m : ℝ))) ^ (16 * m) :=
          pow_le_pow_left₀ hg0 h _
      _ = Real.exp (-(3 / 4)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
          rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
  have : ((gam m ^ (16 * m) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact key
  exact_mod_cast this
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
def IM (x : ℚ) (D : ℕ) : Prop := ∃ z : ℤ, x * D = z
theorem IM_int (z : ℤ) (D : ℕ) : IM z D := ⟨z * D, by push_cast; ring⟩
theorem IM_add {x y : ℚ} {D : ℕ} (hx : IM x D) (hy : IM y D) : IM (x + y) D := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by push_cast; rw [← ha, ← hb]; ring⟩
theorem IM_neg {x : ℚ} {D : ℕ} (hx : IM x D) : IM (-x) D := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨-a, by push_cast; rw [← ha]; ring⟩
theorem IM_sub {x y : ℚ} {D : ℕ} (hx : IM x D) (hy : IM y D) : IM (x - y) D := by
  rw [sub_eq_add_neg]; exact IM_add hx (IM_neg hy)
theorem IM_mul {x y : ℚ} {D E : ℕ} (hx : IM x D) (hy : IM y E) : IM (x * y) (D * E) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by push_cast; rw [← ha, ← hb]; ring⟩
theorem IM_dvd {x : ℚ} {D E : ℕ} (hx : IM x D) (h : D ∣ E) : IM x E := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨k, rfl⟩ := h
  exact ⟨a * k, by push_cast; rw [← ha]; ring⟩
theorem IM_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (D : ℕ) (h : ∀ i ∈ s, IM (f i) D) :
    IM (∑ i ∈ s, f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IM_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem IM_ite (p : Prop) [Decidable p] {x y : ℚ} {D : ℕ} (hx : IM x D) (hy : IM y D) :
    IM (if p then x else y) D := by
  split_ifs <;> assumption
theorem IM_zero (D : ℕ) : IM 0 D := ⟨0, by simp⟩
theorem den_dvd_iff_IM (x : ℚ) (D : ℕ) (hD : 0 < D) : x.den ∣ D ↔ IM x D := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨x.num * k, ?_⟩
    rw [hk]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  · rintro ⟨z, hz⟩
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hx : x = Rat.divInt z D := by
      rw [Rat.divInt_eq_div]; push_cast; rw [← hz]; field_simp
    have := Rat.den_dvd z D
    rw [← hx] at this
    exact_mod_cast this
theorem IM_div_nat (a : ℤ) (N : ℕ) : IM ((a : ℚ) / N) (max N 1) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp; exact ⟨0, by simp⟩
  · rw [max_eq_left h]
    exact ⟨a, by have : (N : ℚ) ≠ 0 := by exact_mod_cast h.ne'
                 field_simp⟩
theorem rnd_sub_le (x : ℚ) : |(rnd x : ℚ) - x| ≤ 1 / 2 := by
  unfold rnd
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]; constructor <;> linarith
theorem rnd_sq_le (x : ℚ) : (rnd x : ℚ) ^ 2 ≤ 2 * x ^ 2 + 1 / 2 := by
  have h := rnd_sub_le x
  have h2 : ((rnd x : ℚ) - x) ^ 2 ≤ 1 / 4 := by
    have := sq_abs ((rnd x : ℚ) - x)
    nlinarith [abs_nonneg ((rnd x : ℚ) - x)]
  nlinarith [sq_nonneg ((rnd x : ℚ) - 2 * x)]
theorem pow2Q_eq (e : ℤ) : pow2Q e = (2 : ℚ) ^ e := by
  unfold pow2Q
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), one_div, ← zpow_neg, neg_neg]
theorem szQ_upper (x : ℚ) (hx : 0 < x) : x < (2 : ℚ) ^ (szQ x + 1) := by
  unfold szQ
  have hn : 0 < x.num := Rat.num_pos.mpr hx
  have hnum : (x.num.natAbs : ℚ) < (2 : ℚ) ^ (x.num.natAbs.size) := by
    exact_mod_cast Nat.lt_size_self _
  have hds : 0 < x.den.size := Nat.size_pos.mpr x.den_pos
  have hden : (2 : ℚ) ^ (x.den.size - 1) ≤ x.den := by
    exact_mod_cast Nat.lt_size.mp (by omega : x.den.size - 1 < x.den.size)
  have hxe : x = (x.num.natAbs : ℚ) / x.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)]
    exact (Rat.num_div_den x).symm
  conv_lhs => rw [hxe]
  rw [div_lt_iff₀ (by exact_mod_cast x.den_pos)]
  calc (x.num.natAbs : ℚ) < (2 : ℚ) ^ (x.num.natAbs.size) := hnum
    _ = (2 : ℚ) ^ ((x.num.natAbs.size : ℤ) - (x.den.size : ℤ) + 1) * 2 ^ (x.den.size - 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ x.den.size)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
theorem nu_sq_le (Q : ℚ) (hQ : 0 < Q) :
    pow2Q (-((szQ Q - 1) / 2)) ^ 2 * Q ≤ 8 := by
  rw [pow2Q_eq]
  have h := szQ_upper Q hQ
  set s := szQ Q
  set h2 := (s - 1) / 2
  have hh : s - 2 ≤ 2 * h2 := by omega
  calc ((2 : ℚ) ^ (-h2)) ^ 2 * Q ≤ ((2 : ℚ) ^ (-h2)) ^ 2 * (2 : ℚ) ^ (s + 1) :=
        mul_le_mul_of_nonneg_left h.le (by positivity)
    _ = (2 : ℚ) ^ (-2 * h2 + s + 1) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    _ ≤ (2 : ℚ) ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 8 := by norm_num
section mats
variable {m : ℕ}
def Pm (z : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun a b => ((z a * z b : ℤ) : ℚ) / (∑ l, ((z l : ℚ)) ^ 2)
theorem sum_abs_Pm (z : Fin m → ℤ) (b : Fin m) :
    ∑ a, |Pm z a b| ≤ ((m : ℚ) + 1) / 2 := by
  set N : ℚ := ∑ l, ((z l : ℚ)) ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hN0.eq_or_lt with h0 | hpos
  · simp only [Pm, Matrix.of_apply, ← hN, ← h0, div_zero, abs_zero, Finset.sum_const_zero]
    positivity
  · have hb : ((z b : ℚ)) ^ 2 ≤ N :=
      Finset.single_le_sum (f := fun l => ((z l : ℚ)) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)
    have hterm : ∀ a, |Pm z a b| ≤ (((z a : ℚ)) ^ 2 + ((z b : ℚ)) ^ 2) / (2 * N) := by
      intro a
      simp only [Pm, Matrix.of_apply, ← hN]
      rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by positivity)]
      push_cast
      have : |(z a : ℚ) * z b| * 2 ≤ (z a : ℚ) ^ 2 + (z b : ℚ) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|(z a : ℚ)| - |(z b : ℚ)|), sq_abs (z a : ℚ), sq_abs (z b : ℚ)]
      nlinarith
    calc ∑ a, |Pm z a b| ≤ ∑ a, (((z a : ℚ)) ^ 2 + ((z b : ℚ)) ^ 2) / (2 * N) :=
          Finset.sum_le_sum (fun a _ => hterm a)
      _ = (N + m * ((z b : ℚ)) ^ 2) / (2 * N) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← hN]; simp
      _ ≤ (N + m * N) / (2 * N) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)]
      _ = ((m : ℚ) + 1) / 2 := by field_simp; ring
theorem Pm_symm (z : Fin m → ℤ) (a b : Fin m) : Pm z a b = Pm z b a := by
  simp only [Pm, Matrix.of_apply, mul_comm (z a)]
theorem sum_abs_Pm_row (z : Fin m → ℤ) (a : Fin m) :
    ∑ b, |Pm z a b| ≤ ((m : ℚ) + 1) / 2 := by
  simp_rw [Pm_symm z a]; exact sum_abs_Pm z a
def Nn (z : Fin m → ℤ) : ℕ := max (∑ l, (z l).natAbs ^ 2) 1
theorem Nn_cast (z : Fin m → ℤ) :
    ((∑ l, (z l).natAbs ^ 2 : ℕ) : ℚ) = ∑ l, ((z l : ℚ)) ^ 2 := by
  push_cast
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
theorem IM_Pm (z : Fin m → ℤ) (a b : Fin m) : IM (Pm z a b) (Nn z) := by
  have := IM_div_nat (z a * z b) (∑ l, (z l).natAbs ^ 2)
  simp only [Pm, Matrix.of_apply]
  rw [← Nn_cast]; exact this
def Dc (m N : ℕ) : ℕ := (64 * m ^ 2 + 1) * (16 * m - 1) * (64 * m ^ 2) * N
theorem Dc_le (m N : ℕ) (hm : 0 < m) (hN : N ≤ 2 ^ 21 * m ^ 4) :
    Dc m N ≤ 2 ^ (40 + 10 * m.size) := by
  unfold Dc
  have hs : m ≤ 2 ^ m.size := (Nat.lt_size_self m).le
  have h1 : 64 * m ^ 2 + 1 ≤ 2 ^ 7 * m ^ 2 := by nlinarith
  have h2 : 16 * m - 1 ≤ 2 ^ 4 * m := by omega
  have e : (2 : ℕ) ^ (40 + 10 * m.size) = 2 ^ 2 * (2 ^ m.size) * (2 ^ 38 * (2 ^ m.size) ^ 9) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [e]
  have h3 : m ^ 9 ≤ (2 ^ m.size) ^ 9 := Nat.pow_le_pow_left hs 9
  calc (64 * m ^ 2 + 1) * (16 * m - 1) * (64 * m ^ 2) * N
      ≤ (2 ^ 7 * m ^ 2) * (2 ^ 4 * m) * (64 * m ^ 2) * (2 ^ 21 * m ^ 4) := by
        gcongr
    _ = 2 ^ 38 * m ^ 9 := by ring
    _ ≤ 2 ^ 38 * (2 ^ m.size) ^ 9 := Nat.mul_le_mul_left _ h3
    _ ≤ 2 ^ 2 * (2 ^ m.size) * (2 ^ 38 * (2 ^ m.size) ^ 9) := by
        apply Nat.le_mul_of_pos_left; positivity
def MtM (z : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun a b => (if a = b then aperp m else 0) + (apar m - aperp m) * Pm z a b
def MtiM (z : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun a b => (if a = b then 1 / aperp m else 0) + (1 / apar m - 1 / aperp m) * Pm z a b
theorem sum_abs_ite_add (c t : ℚ) (f : Fin m → ℚ) (b : Fin m) :
    ∑ a, |(if a = b then c else 0) + t * f a| ≤ |c| + |t| * ∑ a, |f a| := by
  calc ∑ a, |(if a = b then c else 0) + t * f a|
      ≤ ∑ a, (|(if a = b then c else 0)| + |t| * |f a|) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        rw [← abs_mul]; exact abs_add_le _ _
    _ = |c| + |t| * ∑ a, |f a| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single b (fun a _ hab => by simp [hab]) (by simp)]; simp
theorem col_sum_Mt (hm : 0 < m) (z : Fin m → ℤ) (b : Fin m) : ∑ a, |MtM z a b| ≤ 2 := by
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have := sum_abs_ite_add (aperp m) (apar m - aperp m) (fun a => Pm z a b) b
  simp only [MtM, Matrix.of_apply]
  refine this.trans ?_
  have hP := sum_abs_Pm z b
  have hc : |aperp m| ≤ 1 + 1 / 64 := by
    unfold aperp
    rw [abs_of_pos (by positivity)]
    have : 1 / (64 * (m : ℚ) ^ 2) ≤ 1 / 64 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
    linarith
  have ht : |apar m - aperp m| = 1 / (16 * m) + 1 / (64 * (m : ℚ) ^ 2) := by
    have e1 : (0 : ℚ) < 1 / (16 * (m : ℚ)) := by positivity
    have e2 : (0 : ℚ) < 1 / (64 * (m : ℚ) ^ 2) := by positivity
    have e3 : apar m - aperp m = -(1 / (16 * m) + 1 / (64 * (m : ℚ) ^ 2)) := by
      unfold apar aperp; ring
    rw [e3, abs_neg, abs_of_pos (by linarith)]
  rw [ht]
  have key : (1 / (16 * (m : ℚ)) + 1 / (64 * (m : ℚ) ^ 2)) * (((m : ℚ) + 1) / 2) ≤ 1 / 2 := by
    rw [show (1 / (16 * (m : ℚ)) + 1 / (64 * (m : ℚ) ^ 2)) * (((m : ℚ) + 1) / 2) =
      (4 * m + 1) * (m + 1) / (128 * m ^ 2) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hnn : 0 ≤ 1 / (16 * (m : ℚ)) + 1 / (64 * (m : ℚ) ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hP hnn]
theorem row_sum_Mti (hm : 0 < m) (z : Fin m → ℤ) (a : Fin m) : ∑ b, |MtiM z a b| ≤ 2 := by
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have := sum_abs_ite_add (1 / aperp m) (1 / apar m - 1 / aperp m) (fun b => Pm z a b) a
  have hs : ∑ b, |MtiM z a b| = ∑ b, |(if b = a then 1 / aperp m else 0) +
      (1 / apar m - 1 / aperp m) * Pm z a b| := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [MtiM, Matrix.of_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hs]
  refine this.trans ?_
  have hP := sum_abs_Pm_row z a
  have hap : 0 < aperp m := by unfold aperp; positivity
  have hpa : 1 / 2 ≤ apar m := by
    unfold apar
    have : 1 / (16 * (m : ℚ)) ≤ 1 / 16 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    linarith
  have hc : |1 / aperp m| ≤ 1 := by
    have e2 : (0 : ℚ) ≤ 1 / (64 * (m : ℚ) ^ 2) := by positivity
    rw [abs_of_pos (by positivity), div_le_one hap]; unfold aperp; linarith
  have hdiff : 0 ≤ aperp m - apar m := by
    have e1 : (0:ℚ) ≤ 1 / (64 * (m : ℚ) ^ 2) := by positivity
    have e2 : (0:ℚ) ≤ 1 / (16 * (m : ℚ)) := by positivity
    unfold aperp apar; linarith
  have ht : |1 / apar m - 1 / aperp m| ≤ 2 * (aperp m - apar m) := by
    have he : 1 / apar m - 1 / aperp m = (aperp m - apar m) / (apar m * aperp m) := by
      field_simp
    rw [he, abs_of_nonneg (by apply div_nonneg hdiff; nlinarith)]
    rw [div_le_iff₀ (by nlinarith)]
    have e2 : (0 : ℚ) ≤ 1 / (64 * (m : ℚ) ^ 2) := by positivity
    have : 1 ≤ aperp m := by unfold aperp; linarith
    have hprod2 : 1 ≤ 2 * (apar m * aperp m) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hprod2 hdiff]
  have hd : aperp m - apar m = 1 / (16 * m) + 1 / (64 * (m : ℚ) ^ 2) := by unfold aperp apar; ring
  have key : 2 * (1 / (16 * (m : ℚ)) + 1 / (64 * (m : ℚ) ^ 2)) * (((m : ℚ) + 1) / 2) ≤ 1 := by
    rw [show 2 * (1 / (16 * (m : ℚ)) + 1 / (64 * (m : ℚ) ^ 2)) * (((m : ℚ) + 1) / 2) =
      (4 * m + 1) * (m + 1) / (64 * m ^ 2) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [hd] at ht
  have hPn : 0 ≤ ∑ b, |Pm z a b| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  nlinarith [mul_le_mul ht hP hPn (by positivity)]
theorem IM_MtM (hm : 0 < m) (z : Fin m → ℤ) (a b : Fin m) : IM (MtM z a b) (Dc m (Nn z)) := by
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  simp only [MtM, Matrix.of_apply]
  have hd : 64 * m ^ 2 * Nn z ∣ Dc m (Nn z) := ⟨(64 * m ^ 2 + 1) * (16 * m - 1), by unfold Dc; ring⟩
  apply IM_add
  · apply IM_ite
    · refine IM_dvd ⟨64 * m ^ 2 + 1, ?_⟩ (dvd_trans (Dvd.intro _ rfl) hd)
      unfold aperp; push_cast; field_simp
    · exact IM_zero _
  · refine IM_dvd (IM_mul (D := 64 * m ^ 2) ⟨-(4 * m + 1), ?_⟩ (IM_Pm z a b)) hd
    unfold apar aperp; push_cast; field_simp; ring
theorem IM_MtiM (hm : 0 < m) (z : Fin m → ℤ) (a b : Fin m) : IM (MtiM z a b) (Dc m (Nn z)) := by
  have h1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h16 : ((16 * m - 1 : ℕ) : ℚ) = 16 * m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h16p : (0 : ℚ) < 16 * m - 1 := by linarith
  simp only [MtiM, Matrix.of_apply]
  have hd : (64 * m ^ 2 + 1) * (16 * m - 1) * Nn z ∣ Dc m (Nn z) :=
    ⟨64 * m ^ 2, by unfold Dc; ring⟩
  apply IM_add
  · apply IM_ite
    · refine IM_dvd (D := 64 * m ^ 2 + 1) ⟨64 * m ^ 2, ?_⟩
        (dvd_trans ⟨(16 * m - 1) * Nn z, by ring⟩ hd)
      unfold aperp; push_cast; field_simp
    · exact IM_zero _
  · refine IM_dvd (IM_mul (D := (64 * m ^ 2 + 1) * (16 * m - 1))
      ⟨16 * m * (64 * m ^ 2 + 1) - 64 * m ^ 2 * (16 * m - 1), ?_⟩ (IM_Pm z a b)) hd
    unfold apar aperp
    push_cast [h16]
    have : (1 : ℚ) - 1 / (16 * m) = (16 * m - 1) / (16 * m) := by field_simp
    rw [this]
    field_simp
end mats
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem getD_lt_mem {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (d' : β) (i : ℕ)
    (h : i < l.length) : (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getD_eq_getElem _ _ h]
theorem getD_zipWith_lt {α : Type} (f : α → α → α) (a b : List α) (d : α) (i : ℕ)
    (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b).getD i d = f (a.getD i d) (b.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simp [ha, hb]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
theorem getD_range' (m i : ℕ) (h : i < m) : (List.range m).getD i 0 = i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range]
theorem vec_forall_iff (m : ℕ) (v : QV) (hv : v.length = m) (P : ℚ → Prop) :
    (∀ x ∈ v, P x) ↔ ∀ i : Fin m, P (v.getD i 0) := by
  constructor
  · intro h i; exact h _ (getD_lt_mem _ _ _ (by rw [hv]; exact i.2))
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have := h ⟨i, hv ▸ hi⟩
    rwa [List.getD_eq_getElem _ _ hi] at this
theorem sq_forall_iff (m : ℕ) (A : QM) (hA : IsSqM m A) (P : ℚ → Prop) :
    (∀ r ∈ A, ∀ x ∈ r, P x) ↔ ∀ i j : Fin m, P (toMQ m A i j) := by
  constructor
  · intro h i j
    have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.2
    have hr := getD_lt_mem A [] i hi
    exact h _ hr _ (getD_lt_mem _ _ _ (by rw [hA.2 _ hr]; exact j.2))
  · intro h r hr x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hrl := hA.2 _ hr
    have := h ⟨i, hA.1 ▸ hi⟩ ⟨j, hrl ▸ hj⟩
    simp only [toMQ, Matrix.of_apply] at this
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
theorem toMQ_mmQ (m : ℕ) (A C : QM) (hA : A.length = m)
    (hAr : ∀ i < m, (A.getD i []).length = m) (hC : C.length = m) :
    toMQ m (mmQ m A C) = toMQ m A * toMQ m C := by
  ext i j
  simp only [toMQ, Matrix.of_apply, Matrix.mul_apply, mmQ]
  rw [getD_map_lt _ _ [] _ _ (by rw [hA]; exact i.2), getD_map_lt _ _ 0 _ _ (by simp),
    getD_range' _ _ j.2]
  rw [dotQ_eq_sum m _ _ (hAr i i.2) (by simp [colQ, hC])]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  congr 1
  unfold colQ; rw [getD_map_lt _ _ [] _ _ (by rw [hC]; exact l.2)]
theorem mvQ_entry (m : ℕ) (A : QM) (v : QV) (hA : IsSqM m A) (hv : v.length = m) (i : Fin m) :
    (mvQ A v).getD i 0 = ∑ l : Fin m, toMQ m A i l * v.getD l 0 := by
  rw [mvQ_getD _ _ _ (by rw [hA.1]; exact i.2)]
  have hr : (A.getD i []).length = m := hA.2 _ (getD_lt_mem _ _ _ (by rw [hA.1]; exact i.2))
  rw [dotQ_eq_sum m _ _ hr hv]; rfl
theorem idQ_entry (m : ℕ) (a : ℚ) (i j : ℕ) (hi : i < m) (hj : j < m) :
    ((idQ m a).getD i []).getD j 0 = if i = j then a else 0 := by
  unfold idQ
  rw [getD_map_lt _ _ 0 _ _ (by simpa using hi), getD_range' m i hi,
    getD_map_lt _ _ 0 _ _ (by simpa using hj), getD_range' m j hj]
theorem idQ_len (m : ℕ) (a : ℚ) : (idQ m a).length = m := by simp [idQ]
theorem idQ_row_len (m : ℕ) (a : ℚ) (i : ℕ) (hi : i < m) : ((idQ m a).getD i []).length = m := by
  unfold idQ; rw [getD_map_lt _ _ 0 _ _ (by simpa using hi)]; simp
def nuC (q : QV) : ℚ := pow2Q (-((szQ (sqNormQ q) - 1) / 2))
def ptC (m : ℕ) (q : QV) : QV := q.map (fun x => (rnd (grid m * nuC q * x) : ℚ) / grid m)
def sC (m : ℕ) (q : QV) : ℚ :=
  if sqNormQ (ptC m q) ≤ 1 then 1 else if sqNormQ (ptC m q) ≤ 4 then 2 else 3
def PrC (m : ℕ) (q : QV) : QM :=
  (ptC m q).map (fun a => (ptC m q).map (fun b => a * b / sqNormQ (ptC m q)))
def MtC (m : ℕ) (q : QV) : QM := addM (idQ m (aperp m)) (smulM (apar m - aperp m) (PrC m q))
def MtiC (m : ℕ) (q : QV) : QM :=
  addM (idQ m (1 / aperp m)) (smulM (1 / apar m - 1 / aperp m) (PrC m q))
def zC (m : ℕ) (q : QV) : Fin m → ℤ := fun i => rnd (grid m * nuC q * q.getD i 0)
theorem cut_X0 (S : Sec) (q : QV) : (cutUpd S q).X0 = S.X0 := rfl
theorem cut_Mc (S : Sec) (q : QV) : (cutUpd S q).Mc = S.Mc := rfl
theorem cut_r0 (S : Sec) (q : QV) : (cutUpd S q).r0 = S.r0 := rfl
theorem cut_kc (S : Sec) (q : QV) : (cutUpd S q).kc = S.kc + 1 := rfl
theorem cut_B (S : Sec) (q : QV) : (cutUpd S q).B = mmQ S.m S.B (MtC S.m q) := rfl
theorem cut_Bi (S : Sec) (q : QV) : (cutUpd S q).Bi = mmQ S.m (MtiC S.m q) S.Bi := rfl
theorem cut_c (S : Sec) (q : QV) :
    (cutUpd S q).c = vsubQ S.c (smulQ (2 * dlt S.m / sC S.m q) (mvQ S.B (ptC S.m q))) := rfl
section
variable {m : ℕ} (q : QV) (hq : q.length = m)
include hq
theorem ptC_len : (ptC m q).length = m := by simp [ptC, hq]
theorem ptC_entry (i : Fin m) : (ptC m q).getD i 0 = (zC m q i : ℚ) / grid m := by
  unfold ptC zC; rw [getD_map_lt _ _ 0 _ _ (by rw [hq]; exact i.2)]
theorem np2_eq : sqNormQ (ptC m q) = (∑ l, ((zC m q l : ℚ)) ^ 2) / grid m ^ 2 := by
  rw [sqNormQ_eq_sum m _ (ptC_len q hq), Finset.sum_div]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [ptC_entry q hq, div_pow]
theorem PrC_len : (PrC m q).length = m := by simp [PrC, ptC_len q hq]
theorem PrC_row (a : ℕ) (ha : a < m) :
    (PrC m q).getD a [] =
      (ptC m q).map (fun b => (ptC m q).getD a 0 * b / sqNormQ (ptC m q)) := by
  unfold PrC; rw [getD_map_lt _ _ 0 _ _ (by rw [ptC_len q hq]; exact ha)]
theorem PrC_entry (hm : 0 < m) (a b : Fin m) :
    ((PrC m q).getD a []).getD b 0 = Pm (zC m q) a b := by
  rw [PrC_row q hq a a.2, getD_map_lt _ _ 0 _ _ (by rw [ptC_len q hq]; exact b.2),
    ptC_entry q hq, ptC_entry q hq, np2_eq q hq]
  simp only [Pm, Matrix.of_apply]
  have hG : grid m ≠ 0 := by unfold grid; have : (0 : ℚ) < m := by exact_mod_cast hm
                             positivity
  set N := ∑ l, ((zC m q l : ℚ)) ^ 2
  rcases eq_or_ne N 0 with h0 | h0
  · rw [h0]; simp
  · push_cast; field_simp
theorem smulPr_row (t : ℚ) (a : ℕ) (ha : a < m) :
    ((smulM t (PrC m q)).getD a []) = smulQ t ((PrC m q).getD a []) := by
  unfold smulM; rw [getD_map_lt _ _ [] _ _ (by rw [PrC_len q hq]; exact ha)]
theorem smulPr_row_len (t : ℚ) (a : ℕ) (ha : a < m) :
    ((smulM t (PrC m q)).getD a []).length = m := by
  rw [smulPr_row q hq t a ha, PrC_row q hq a ha]; simp [smulQ, ptC_len q hq]
theorem smulPr_entry (hm : 0 < m) (t : ℚ) (a b : Fin m) :
    ((smulM t (PrC m q)).getD a []).getD b 0 = t * Pm (zC m q) a b := by
  rw [smulPr_row q hq t a a.2]
  unfold smulQ
  rw [getD_map_lt _ _ 0 _ _ (by rw [PrC_row q hq a a.2]; simp [ptC_len q hq]),
    PrC_entry q hq hm]
theorem addM_row_len (c t : ℚ) (a : ℕ) (ha : a < m) :
    ((addM (idQ m c) (smulM t (PrC m q))).getD a []).length = m := by
  unfold addM
  rw [getD_zipWith_lt _ _ _ _ _ (by rw [idQ_len]; exact ha) (by simp [smulM, PrC_len q hq, ha])]
  simp only [vaddQ, List.length_zipWith]
  rw [idQ_row_len m c a ha, smulPr_row_len q hq t a ha]; simp
theorem addM_len (c t : ℚ) : (addM (idQ m c) (smulM t (PrC m q))).length = m := by
  simp [addM, idQ_len, smulM, PrC_len q hq]
theorem addM_entry (hm : 0 < m) (c t : ℚ) (a b : Fin m) :
    ((addM (idQ m c) (smulM t (PrC m q))).getD a []).getD b 0 =
      (if a = b then c else 0) + t * Pm (zC m q) a b := by
  unfold addM
  rw [getD_zipWith_lt _ _ _ _ _ (by rw [idQ_len]; exact a.2) (by simp [smulM, PrC_len q hq])]
  unfold vaddQ
  rw [getD_zipWith_lt _ _ _ _ _ (by rw [idQ_row_len m c a a.2]; exact b.2)
    (by rw [smulPr_row_len q hq t a a.2]; exact b.2)]
  rw [idQ_entry m c a b a.2 b.2, smulPr_entry q hq hm t a b]
  simp [Fin.ext_iff]
theorem toMQ_MtC (hm : 0 < m) : toMQ m (MtC m q) = MtM (zC m q) := by
  ext a b; simp only [toMQ, Matrix.of_apply, MtM, MtC]; rw [addM_entry q hq hm]
theorem toMQ_MtiC (hm : 0 < m) : toMQ m (MtiC m q) = MtiM (zC m q) := by
  ext a b; simp only [toMQ, Matrix.of_apply, MtiM, MtiC]; rw [addM_entry q hq hm]
end
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
open Module
theorem hadamard_real {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.det| ≤ ∏ j, ‖(WithLp.toLp 2 (fun i => M i j) : EuclideanSpace ℝ (Fin m))‖ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin m)) = m) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let o := b.toBasis.orientation
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 (fun i => M i j)
  have h1 := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v] at h1
  have h2 : b.toBasis.det v = M.det := by
    rw [Basis.det_apply]
    congr 1
  rw [h2] at h1
  exact h1
theorem hadamard_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    M.det ^ 2 ≤ ∏ j, ∑ i, M i j ^ 2 := by
  have h := hadamard_real (M.map (Rat.cast : ℚ → ℝ))
  have hdet : (M.map (Rat.cast : ℚ → ℝ)).det = ((M.det : ℚ) : ℝ) := by
    exact ((Rat.castHom ℝ).map_det M).symm
  rw [hdet] at h
  have hn : ∀ j, ‖(WithLp.toLp 2 (fun i => (M.map (Rat.cast : ℚ → ℝ)) i j) :
      EuclideanSpace ℝ (Fin m))‖ = Real.sqrt (((∑ i, M i j ^ 2 : ℚ)) : ℝ) := by
    intro j
    rw [EuclideanSpace.norm_eq]
    congr 1
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Matrix.map_apply]
    rw [Real.norm_eq_abs, sq_abs]
  simp only [hn] at h
  have h0 : ∀ j, (0 : ℝ) ≤ (((∑ i, M i j ^ 2 : ℚ)) : ℝ) := fun j => by
    exact_mod_cast Finset.sum_nonneg (fun i _ => sq_nonneg (M i j))
  have hsq : (((M.det : ℚ) : ℝ)) ^ 2 ≤ ∏ j, (((∑ i, M i j ^ 2 : ℚ)) : ℝ) := by
    calc (((M.det : ℚ) : ℝ)) ^ 2 = |((M.det : ℚ) : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (∏ j, Real.sqrt (((∑ i, M i j ^ 2 : ℚ)) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ∏ j, (((∑ i, M i j ^ 2 : ℚ)) : ℝ) := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl (fun j _ => Real.sq_sqrt (h0 j))
  exact_mod_cast hsq
def cs {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (l : Fin m) : ℚ := ∑ k, M k l ^ 2
theorem cs_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (l : Fin m) : 0 ≤ cs M l :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem adj_sq_mul_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (i j : Fin m) :
    M.adjugate i j ^ 2 * cs M i ≤ ∏ l, cs M l := by
  have hadj : M.adjugate i j = (M.updateCol i (Pi.single j 1)).det := by
    have h1 : M.adjugate i j = Matrix.transpose M.adjugate j i := rfl
    rw [h1, Matrix.adjugate_transpose, Matrix.adjugate_apply, Matrix.updateRow_transpose,
      Matrix.det_transpose]
  rw [hadj]
  have h := hadamard_sq (M.updateCol i (Pi.single j 1))
  have hc : ∀ l, ∑ k, (M.updateCol i (Pi.single j 1)) k l ^ 2 = if l = i then 1 else cs M l := by
    intro l
    split_ifs with hl
    · subst hl
      simp only [Matrix.updateCol_self]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
      simp
    · simp only [Matrix.updateCol_ne hl]; rfl
  simp only [hc] at h
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h ⊢
  simp only [if_true, one_mul] at h
  have he : ∏ l ∈ Finset.univ.erase i, (if l = i then (1 : ℚ) else cs M l) =
      ∏ l ∈ Finset.univ.erase i, cs M l :=
    Finset.prod_congr rfl (fun l hl => by rw [if_neg (Finset.ne_of_mem_erase hl)])
  rw [he] at h
  rw [mul_comm (cs M i)]
  exact mul_le_mul_of_nonneg_right h (cs_nonneg M i)
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
section
variable {m : ℕ}
theorem Hcol_sq_le (B Bi : Matrix (Fin m) (Fin m) ℚ) (H : Matrix (Fin m) (Fin m) ℤ)
    (hBBi : B * Bi = 1) (Y : ℚ) (hY : ∀ i j, |B i j| ≤ Y) (k i : Fin m) :
    ((H k i : ℤ) : ℚ) ^ 2 ≤ Y ^ 2 * m * cs (Bi * H.map (Int.cast : ℤ → ℚ)) i := by
  set C := Bi * H.map (Int.cast : ℤ → ℚ)
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY k k)
  have hH : H.map (Int.cast : ℤ → ℚ) = B * C := by
    simp only [C]; rw [← Matrix.mul_assoc, hBBi, Matrix.one_mul]
  have he : ((H k i : ℤ) : ℚ) = ∑ l, B k l * C l i := by
    have := congrArg (fun M => M k i) hH
    simpa [Matrix.mul_apply] using this
  have h1 : |((H k i : ℤ) : ℚ)| ≤ Y * ∑ l, |C l i| := by
    rw [he, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hY k l) (abs_nonneg _)
  have h2 : (∑ l, |C l i|) ^ 2 ≤ m * cs C i := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => |C l i|)
    simpa [cs, sq_abs] using this
  have h3 : ((H k i : ℤ) : ℚ) ^ 2 ≤ (Y * ∑ l, |C l i|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ((H k i : ℤ) : ℚ) ^ 2 ≤ (Y * ∑ l, |C l i|) ^ 2 := h3
    _ = Y ^ 2 * (∑ l, |C l i|) ^ 2 := by ring
    _ ≤ Y ^ 2 * (m * cs C i) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring
theorem col_ne_zero (H Hi : Matrix (Fin m) (Fin m) ℤ) (hHHi : H * Hi = 1) (i : Fin m) :
    ∃ k, H k i ≠ 0 := by
  have h : Hi * H = 1 := mul_eq_one_comm.mp hHHi
  by_contra hc
  push Not at hc
  have := congrArg (fun M => M i i) h
  simp [Matrix.mul_apply, hc] at this
theorem tau_lower (B Bi : Matrix (Fin m) (Fin m) ℚ) (H Hi : Matrix (Fin m) (Fin m) ℤ)
    (hBBi : B * Bi = 1) (hHHi : H * Hi = 1) (Y : ℚ) (hY : ∀ i j, |B i j| ≤ Y) (i : Fin m) :
    1 ≤ Y ^ 2 * m * cs (Bi * H.map (Int.cast : ℤ → ℚ)) i := by
  obtain ⟨k, hk⟩ := col_ne_zero H Hi hHHi i
  have h1 : (1 : ℤ) ≤ (H k i) ^ 2 := by
    have := Int.one_le_abs hk
    nlinarith [sq_abs (H k i), abs_nonneg (H k i)]
  have h1' : (1 : ℚ) ≤ ((H k i : ℤ) : ℚ) ^ 2 := by exact_mod_cast h1
  exact h1'.trans (Hcol_sq_le B Bi H hBBi Y hY k i)
theorem detH_sq (H Hi : Matrix (Fin m) (Fin m) ℤ) (hHHi : H * Hi = 1) :
    ((H.map (Int.cast : ℤ → ℚ)).det) ^ 2 = 1 := by
  have h : H.det * Hi.det = 1 := by rw [← Matrix.det_mul, hHHi, Matrix.det_one]
  have hc : (H.map (Int.cast : ℤ → ℚ)).det = ((H.det : ℤ) : ℚ) :=
    ((Int.castRingHom ℚ).map_det H).symm
  rw [hc]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1 <;> rw [h1] <;> norm_num
theorem X_sq_tau_le (B Bi : Matrix (Fin m) (Fin m) ℚ) (H Hi : Matrix (Fin m) (Fin m) ℤ)
    (hBBi : B * Bi = 1) (hHHi : H * Hi = 1)
    (hdef : ∏ j, cs (Bi * H.map (Int.cast : ℤ → ℚ)) j ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2)
    (i j : Fin m) :
    ((Hi.map (Int.cast : ℤ → ℚ) * B) i j) ^ 2 * cs (Bi * H.map (Int.cast : ℤ → ℚ)) i ≤
      2 ^ (2 * m ^ 2) := by
  set H' := H.map (Int.cast : ℤ → ℚ)
  set Hi' := Hi.map (Int.cast : ℤ → ℚ)
  set C := Bi * H'
  set X := Hi' * B
  have hHH' : H' * Hi' = 1 := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix hHHi
    rw [map_mul, map_one] at this
    exact this
  have hBiB : Bi * B = 1 := mul_eq_one_comm.mp hBBi
  have hCX : C * X = 1 := by
    simp only [C, X]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H', hHH', Matrix.one_mul, hBiB]
  have hXC : X * C = 1 := mul_eq_one_comm.mp hCX
  have hadj : C.adjugate = C.det • X := by
    calc C.adjugate = (X * C) * C.adjugate := by rw [hXC, Matrix.one_mul]
      _ = X * (C * C.adjugate) := Matrix.mul_assoc _ _ _
      _ = C.det • X := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hcof := adj_sq_mul_le C i j
  rw [hadj, Matrix.smul_apply, smul_eq_mul] at hcof
  have hdC : C.det ^ 2 = Bi.det ^ 2 := by
    simp only [C]; rw [Matrix.det_mul, mul_pow, detH_sq H Hi hHHi, mul_one]
  have hdB : Bi.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hBBi
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hpos : 0 < Bi.det ^ 2 := by positivity
  have : Bi.det ^ 2 * (X i j ^ 2 * cs C i) ≤ Bi.det ^ 2 * 2 ^ (2 * m ^ 2) := by
    calc Bi.det ^ 2 * (X i j ^ 2 * cs C i) = (C.det * X i j) ^ 2 * cs C i := by rw [← hdC]; ring
      _ ≤ ∏ l, cs C l := hcof
      _ ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2 := hdef
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hpos
theorem X_sq_le (B Bi : Matrix (Fin m) (Fin m) ℚ) (H Hi : Matrix (Fin m) (Fin m) ℤ)
    (hBBi : B * Bi = 1) (hHHi : H * Hi = 1) (Y : ℚ) (hY : ∀ i j, |B i j| ≤ Y)
    (hdef : ∏ j, cs (Bi * H.map (Int.cast : ℤ → ℚ)) j ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2)
    (i j : Fin m) :
    ((Hi.map (Int.cast : ℤ → ℚ) * B) i j) ^ 2 ≤ 2 ^ (2 * m ^ 2) * (Y ^ 2 * m) := by
  have h1 := X_sq_tau_le B Bi H Hi hBBi hHHi hdef i j
  have h2 := tau_lower B Bi H Hi hBBi hHHi Y hY i
  set x := ((Hi.map (Int.cast : ℤ → ℚ) * B) i j) ^ 2
  set t := cs (Bi * H.map (Int.cast : ℤ → ℚ)) i
  have hx : 0 ≤ x := sq_nonneg _
  calc x ≤ x * (Y ^ 2 * m * t) := le_mul_of_one_le_right hx h2
    _ = (x * t) * (Y ^ 2 * m) := by ring
    _ ≤ 2 ^ (2 * m ^ 2) * (Y ^ 2 * m) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
theorem tau_upper (B Bi : Matrix (Fin m) (Fin m) ℚ) (H Hi : Matrix (Fin m) (Fin m) ℤ)
    (hBBi : B * Bi = 1) (hHHi : H * Hi = 1) (Y : ℚ) (hY : ∀ i j, |B i j| ≤ Y)
    (hdef : ∏ j, cs (Bi * H.map (Int.cast : ℤ → ℚ)) j ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2)
    (i : Fin m) :
    cs (Bi * H.map (Int.cast : ℤ → ℚ)) i ≤ 2 ^ (2 * m ^ 2) * Bi.det ^ 2 * (Y ^ 2 * m) ^ (m - 1) := by
  set C := Bi * H.map (Int.cast : ℤ → ℚ)
  have hl := tau_lower B Bi H Hi hBBi hHHi Y hY
  have h1 : 1 ≤ ∏ l ∈ Finset.univ.erase i, (Y ^ 2 * m * cs C l) := by
    calc (1 : ℚ) = ∏ l ∈ Finset.univ.erase i, (1 : ℚ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun l _ => hl l)
  have h2 : ∏ l ∈ Finset.univ.erase i, (Y ^ 2 * m * cs C l) =
      (Y ^ 2 * m) ^ (m - 1) * ∏ l ∈ Finset.univ.erase i, cs C l := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hci := cs_nonneg C i
  calc cs C i ≤ cs C i * ∏ l ∈ Finset.univ.erase i, (Y ^ 2 * m * cs C l) := le_mul_of_one_le_right hci h1
    _ = (Y ^ 2 * m) ^ (m - 1) * ∏ l, cs C l := by
        rw [h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
    _ ≤ (Y ^ 2 * m) ^ (m - 1) * (2 ^ (2 * m ^ 2) * Bi.det ^ 2) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
    _ = _ := by ring
end
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem mem_eraseAt {α : Type} {l : List α} {i : ℕ} {x : α} (h : x ∈ eraseAt l i) : x ∈ l := by
  unfold eraseAt at h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop h
theorem eraseAt_length {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) :
    (eraseAt l i).length = l.length - 1 := by
  unfold eraseAt; simp; omega
theorem forall_mem_zipWith {α β γ : Type} (f : α → β → γ) (P : γ → Prop) :
    ∀ (a : List α) (b : List β), (∀ x ∈ a, ∀ y ∈ b, P (f x y)) → ∀ z ∈ List.zipWith f a b, P z
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: a, y :: b, h => by
    intro z hz
    simp only [List.zipWith_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h x List.mem_cons_self y List.mem_cons_self
    · exact forall_mem_zipWith f P a b
        (fun x' hx y' hy => h x' (List.mem_cons_of_mem _ hx) y' (List.mem_cons_of_mem _ hy)) z hz
theorem abs_dotQ_le (A Bd : ℚ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bd) :
    ∀ (u v : QV), (∀ x ∈ u, |x| ≤ A) → (∀ x ∈ v, |x| ≤ Bd) → |dotQ u v| ≤ u.length * (A * Bd)
  | [], _, _, _ => by simp [dotQ]
  | _ :: _, [], _, _ => by simp [dotQ]; positivity
  | x :: u, y :: v, hu, hv => by
    have ih := abs_dotQ_le A Bd hA0 hB0 u v (fun z hz => hu z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    have hx := hu x List.mem_cons_self
    have hy := hv y List.mem_cons_self
    have e : dotQ (x :: u) (y :: v) = x * y + dotQ u v := by simp [dotQ]
    rw [e]
    have hxy : |x * y| ≤ A * Bd := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA0
    calc |x * y + dotQ u v| ≤ |x * y| + |dotQ u v| := abs_add_le _ _
      _ ≤ A * Bd + u.length * (A * Bd) := add_le_add hxy ih
      _ = _ := by push_cast [List.length_cons]; ring
theorem abs_dotZ_le (A Bd : ℤ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bd) :
    ∀ (u v : ZV), (∀ x ∈ u, |x| ≤ A) → (∀ x ∈ v, |x| ≤ Bd) → |dotZ u v| ≤ u.length * (A * Bd)
  | [], _, _, _ => by simp [dotZ]
  | _ :: _, [], _, _ => by simp [dotZ]; positivity
  | x :: u, y :: v, hu, hv => by
    have ih := abs_dotZ_le A Bd hA0 hB0 u v (fun z hz => hu z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    have hx := hu x List.mem_cons_self
    have hy := hv y List.mem_cons_self
    have e : dotZ (x :: u) (y :: v) = x * y + dotZ u v := by simp [dotZ]
    rw [e]
    have hxy : |x * y| ≤ A * Bd := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA0
    calc |x * y + dotZ u v| ≤ |x * y| + |dotZ u v| := abs_add_le _ _
      _ ≤ A * Bd + u.length * (A * Bd) := add_le_add hxy ih
      _ = _ := by push_cast [List.length_cons]; ring
theorem abs_getD_leZ (l : ZV) (i : ℕ) (A : ℤ) (hA : 0 ≤ A) (h : ∀ x ∈ l, |x| ≤ A) :
    |l.getD i 0| ≤ A := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi, abs_zero]; exact hA
theorem abs_getD_leQ (l : QV) (i : ℕ) (A : ℚ) (hA : 0 ≤ A) (h : ∀ x ∈ l, |x| ≤ A) :
    |l.getD i 0| ≤ A := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi, abs_zero]; exact hA
theorem sumAbsQ_le (A : ℚ) : ∀ l : QV, (∀ x ∈ l, |x| ≤ A) → sumAbsQ l ≤ l.length * A
  | [], _ => by simp [sumAbsQ]
  | x :: l, h => by
    have ih := sumAbsQ_le A l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have e : sumAbsQ (x :: l) = |x| + sumAbsQ l := by simp [sumAbsQ]
    rw [e]; have := h x List.mem_cons_self
    push_cast [List.length_cons]; linarith
theorem argmaxQ_lt (l : QV) (hl : l ≠ []) : argmaxQ l < l.length := by
  unfold argmaxQ
  have key : ∀ (ps : List (ℚ × ℕ)) (acc : ℚ × ℕ), acc.2 < l.length →
      (∀ p ∈ ps, p.2 < l.length) →
      (ps.foldl (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) acc).2 < l.length := by
    intro ps
    induction ps with
    | nil => intro acc h _; simpa using h
    | cons p ps ih =>
      intro acc hacc hps
      simp only [List.foldl_cons]
      apply ih
      · split_ifs
        · exact hps p List.mem_cons_self
        · exact hacc
      · exact fun q hq => hps q (List.mem_cons_of_mem _ hq)
  apply key
  · simp only; exact List.length_pos_of_ne_nil hl
  · intro p hp
    have := List.of_mem_zip hp
    simpa using this.2
theorem mem_idQ {n : ℕ} {a x : ℚ} {r : QV} (hr : r ∈ idQ n a) (hx : x ∈ r) : x = a ∨ x = 0 := by
  unfold idQ at hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  split_ifs <;> simp
theorem isSq_idQ' (n : ℕ) (a : ℚ) : IsSqM n (idQ n a) := by
  refine ⟨idQ_len n a, fun r hr => ?_⟩
  unfold idQ at hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
  simp
theorem toMQ_idQ' (n : ℕ) (a : ℚ) : toMQ n (idQ n a) = a • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  simp only [toMQ, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [idQ_entry n a i j i.2 j.2]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.ext_iff.not.mp h]
def rNof (S : Sec) (Hi : ZM) (i0 : ℕ) : ℕ :=
  (⌈sumAbsQ (eraseAt (mmQ S.m (castM Hi) S.B) i0).flatten⌉).toNat + S.m + 1
section
variable (n : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) (α : ℤ)
theorem child_X0 : (child n S H Hi i0 α).X0 = vaddZ S.X0 (combZ n S.Mc (smulZ α (colZ H i0))) := rfl
theorem child_Mc : (child n S H Hi i0 α).Mc =
    eraseAt ((List.range S.m).map (fun j => combZ n S.Mc (colZ H j))) i0 := rfl
theorem child_c : (child n S H Hi i0 α).c =
    (eraseAt (mvQ (castM Hi) S.c) i0).map (fun x => ((rnd x : ℤ) : ℚ)) := rfl
theorem child_B : (child n S H Hi i0 α).B = idQ (S.m - 1) (rNof S Hi i0 : ℚ) := rfl
theorem child_Bi : (child n S H Hi i0 α).Bi = idQ (S.m - 1) (1 / (rNof S Hi i0 : ℚ)) := rfl
theorem child_r0 : (child n S H Hi i0 α).r0 = rNof S Hi i0 := rfl
theorem child_kc : (child n S H Hi i0 α).kc = 0 := rfl
end
theorem mem_children {n P : ℕ} {S : Sec} {H Hi : ZM} {i0 : ℕ} {S' : Sec}
    (h : S' ∈ children n P S H Hi i0) :
    ∃ k : ℤ, 0 ≤ k ∧ k < 2 * brW S Hi i0 + 2 ∧
      S' = child n S H Hi i0 (⌊dotQ (castV (Hi.getD i0 [])) S.c⌋ - brW S Hi i0 + k) := by
  unfold children at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  refine ⟨k, ?_⟩
  simp only [List.mem_flatMap, List.mem_range, List.pure_def, List.mem_singleton,
    List.bind_eq_flatMap] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  have : a < (2 * brW S Hi i0 + 2).toNat := lt_of_lt_of_le ha (min_le_left _ _)
  refine ⟨by positivity, by omega, rfl⟩
theorem combZ_length (n : ℕ) (Mc : ZM) (y : ZV) : (combZ n Mc y).length = n := by simp [combZ]
theorem combZ_abs_le (n : ℕ) (Mc : ZM) (y : ZV) (A Bd : ℤ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bd)
    (hMc : ∀ col ∈ Mc, ∀ x ∈ col, |x| ≤ A) (hy : ∀ x ∈ y, |x| ≤ Bd) :
    ∀ x ∈ combZ n Mc y, |x| ≤ Mc.length * (A * Bd) := by
  intro x hx
  unfold combZ at hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  have h := abs_dotZ_le A Bd hA0 hB0 (Mc.map (fun col => col.getD t 0)) y ?_ hy
  · simpa using h
  · intro z hz
    obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hz
    exact abs_getD_leZ col t A hA0 (hMc col hcol)
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem sq_forall_iffZ (m : ℕ) (A : ZM) (hA : IsSqM m A) (P : ℤ → Prop) :
    (∀ r ∈ A, ∀ x ∈ r, P x) ↔ ∀ i j : Fin m, P (toMZ m A i j) := by
  constructor
  · intro h i j
    have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.2
    have hr := getD_lt_mem A [] i hi
    exact h _ hr _ (getD_lt_mem _ _ _ (by rw [hA.2 _ hr]; exact j.2))
  · intro h r hr x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hrl := hA.2 _ hr
    have := h ⟨i, hA.1 ▸ hi⟩ ⟨j, hrl ▸ hj⟩
    simp only [toMZ, Matrix.of_apply] at this
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
theorem prod_range_map (f : ℕ → ℚ) : ∀ m, ((List.range m).map f).prod = ∏ j : Fin m, f j
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_map f m,
      Fin.prod_univ_castSucc]
    simp
theorem tau_prod (S : Sec) (H : ZM) (hBi : IsSqM S.m S.Bi) (hH : IsSqM S.m H) :
    (tauSq S H).prod = ∏ j, cs (toMQ S.m S.Bi * (toMZ S.m H).map (Int.cast : ℤ → ℚ)) j := by
  unfold tauSq
  rw [prod_range_map]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have := tauSq_getD S H hBi hH j
  unfold tauSq at this
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range] at this
  rw [this]; rfl
theorem castM_len (A : ZM) : (castM A).length = A.length := by simp [castM]
theorem castM_row (A : ZM) (i : ℕ) (hi : i < A.length) : (castM A).getD i [] = castV (A.getD i []) := by
  unfold castM; rw [getD_map_lt _ _ [] _ _ hi]
theorem toMQ_castM (m : ℕ) (A : ZM) (hA : A.length = m) :
    toMQ m (castM A) = (toMZ m A).map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [toMQ, toMZ, Matrix.of_apply, Matrix.map_apply]
  rw [castM_row A i (by rw [hA]; exact i.2), castV_getD]
theorem toMQ_mm_castM (m : ℕ) (A : ZM) (B : QM) (hA : IsSqM m A) (hB : B.length = m) :
    toMQ m (mmQ m (castM A) B) = (toMZ m A).map (Int.cast : ℤ → ℚ) * toMQ m B := by
  rw [toMQ_mmQ m _ _ (by rw [castM_len, hA.1]) (fun i hi => ?_) hB, toMQ_castM m A hA.1]
  rw [castM_row A i (by rw [hA.1]; exact hi), castV_length]
  exact hA.2 _ (getD_lt_mem _ _ _ (by rw [hA.1]; exact hi))
theorem isSq_mm (m : ℕ) (A C : QM) (hA : A.length = m) : IsSqM m (mmQ m A C) := by
  refine ⟨by simp [mmQ, hA], fun r hr => ?_⟩
  unfold mmQ at hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  simp
theorem child_m (n : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) (α : ℤ) (hHi : Hi.length = S.m)
    (hi0 : i0 < S.m) : (child n S H Hi i0 α).m = S.m - 1 := by
  show (child n S H Hi i0 α).c.length = S.m - 1
  rw [child_c, List.length_map, eraseAt_length _ _ (by simp [mvQ, castM_len, hHi, hi0])]
  simp [mvQ, castM_len, hHi]
theorem rNof_pos (S : Sec) (Hi : ZM) (i0 : ℕ) : 1 ≤ rNof S Hi i0 := by unfold rNof; omega
theorem child_WF (n : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) (α : ℤ) (hS : WF n S)
    (hH : IsSqM S.m H) (hHi : IsSqM S.m Hi) (hi0 : i0 < S.m) : WF n (child n S H Hi i0 α) := by
  have hm' := child_m n S H Hi i0 α hHi.1 hi0
  obtain ⟨hmn, hX0l, hMcl, hcoll, -, -, -⟩ := hS
  have hr : (rNof S Hi i0 : ℚ) ≠ 0 := by have := rNof_pos S Hi i0; positivity
  refine ⟨by rw [hm']; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [child_X0]; simp [vaddZ, combZ_length, hX0l]
  · rw [child_Mc, hm', eraseAt_length _ _ (by simp [hi0])]; simp
  · intro col hcol
    rw [child_Mc] at hcol
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (mem_eraseAt hcol)
    exact combZ_length _ _ _
  · rw [hm', child_B]; exact isSq_idQ' _ _
  · rw [hm', child_Bi]; exact isSq_idQ' _ _
  · rw [hm', child_B, child_Bi, toMQ_idQ', toMQ_idQ', smul_mul_smul_comm, Matrix.one_mul,
      mul_one_div_cancel hr, one_smul]
theorem two_pow_ge (Z : ℕ) : (1 : ℚ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
theorem dotQ_castV_bound (u : ZV) (v : QV) (m Z : ℕ) (hu : u.length = m) (hmZ : (m : ℚ) ≤ 2 ^ Z)
    (hU : ∀ x ∈ u, |x| ≤ 2 ^ Z) (hV : ∀ x ∈ v, |x| ≤ 2 ^ Z) : |dotQ (castV u) v| ≤ 2 ^ (3 * Z) := by
  have h := abs_dotQ_le (2 ^ Z) (2 ^ Z) (by positivity) (by positivity) (castV u) v
    (fun x hx => by
      rw [castV_eq] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast hU y hy) hV
  rw [castV_length, hu] at h
  refine h.trans ?_
  rw [show 3 * Z = Z + Z + Z by ring, pow_add, pow_add]
  have : (0 : ℚ) ≤ 2 ^ Z * 2 ^ Z := by positivity
  nlinarith
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
theorem pow_le_two_pow (M k : ℕ) : M ^ k ≤ 2 ^ (k * M) := by
  rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le k
theorem size_add_one_le_of_le_two_pow (a E : ℕ) (h : a ≤ 2 ^ E) : a.size ≤ E + 1 :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
theorem Rch_size (M r : ℕ) (hM : 1 ≤ M) : (Rch M r).size + 1 ≤ 17 * M ^ 2 * (r.size + 1) := by
  have hr : r ≤ 2 ^ r.size := (Nat.lt_size_self r).le
  have h1 : M ^ 3 * 2 ^ (M ^ 2) * r * 2 ^ (cmax M r + 2) ≤
      2 ^ (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2)) := by
    have := pow_le_two_pow M 3
    calc M ^ 3 * 2 ^ (M ^ 2) * r * 2 ^ (cmax M r + 2)
        ≤ 2 ^ (3 * M) * 2 ^ (M ^ 2) * 2 ^ r.size * 2 ^ (16 * M ^ 2 * r.size + 2) := by
          unfold cmax; gcongr
      _ = _ := by simp only [pow_add]
  have h2 : M + 2 ≤ 2 ^ (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2)) := by
    have : M + 2 < 2 ^ (M + 2) := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have e : 2 ^ (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2) + 1) =
      2 ^ (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2)) +
      2 ^ (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2)) := by
    rw [pow_succ 2 (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2))]; ring
  have h3 : Rch M r ≤ 2 ^ (3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2) + 1) := by
    rw [e]; unfold Rch; omega
  have h4 := size_add_one_le_of_le_two_pow _ _ h3
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have h5 : r.size ≤ M ^ 2 * r.size := Nat.le_mul_of_pos_left _ hM2
  have h6 : 3 * M + 5 ≤ 8 * M ^ 2 := by nlinarith
  have : 3 * M + M ^ 2 + r.size + (16 * M ^ 2 * r.size + 2) + 3 ≤ 17 * M ^ 2 * (r.size + 1) := by
    nlinarith
  omega
theorem Kb_le (M : ℕ) : Kb M ≤ 2 ^ (2 * M ^ 2 + 46) * 2 ^ (16 * M) := by
  unfold Kb
  have h1 := pow_le_two_pow M 16
  have h2 : 6 ≤ 2 ^ (2 * M ^ 2 + 45) := by
    calc 6 ≤ 2 ^ 45 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ (2 * M ^ 2 + 45) * M ^ 16 + 6 ≤ 2 ^ (2 * M ^ 2 + 45) * 2 ^ (16 * M) + 2 ^ (2 * M ^ 2 + 45) * 2 ^ (16 * M) := by
        gcongr; exact h2.trans (Nat.le_mul_of_pos_right _ (by positivity))
    _ = 2 ^ (2 * M ^ 2 + 46) * 2 ^ (16 * M) := by rw [pow_succ]; ring
theorem steps_le : ∀ (m r : ℕ), Steps m r ≤ 2 ^ (72 * m ^ 3) * (r.size + 1)
  | 0, r => by simp [Steps]
  | m + 1, r => by
    have ih := steps_le m (Rch (m + 1) r)
    have hR := Rch_size (m + 1) r (by omega)
    have hK := Kb_le (m + 1)
    set s := r.size
    set M := m + 1 with hMdef
    have hM2 : M ^ 2 ≤ 2 ^ (2 * M) := pow_le_two_pow M 2
    have hc : cmax M r + 3 ≤ 2 ^ 5 * 2 ^ (2 * M) * (s + 1) := by
      unfold cmax
      have : 16 * M ^ 2 * s + 3 ≤ 32 * M ^ 2 * (s + 1) := by nlinarith
      nlinarith
    have hstep : Steps M r = cmax M r + 3 + Kb M * Steps m (Rch M r) := rfl
    rw [hstep]
    have hR' : (Rch M r).size + 1 ≤ 2 ^ 5 * 2 ^ (2 * M) * (s + 1) := by
      refine hR.trans (Nat.mul_le_mul_right _ ?_)
      calc 17 * M ^ 2 ≤ 2 ^ 5 * M ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 5 * 2 ^ (2 * M) := Nat.mul_le_mul_left _ hM2
    have hA : Kb M * Steps m (Rch M r) ≤
        2 ^ (2 * M ^ 2 + 46) * 2 ^ (16 * M) * (2 ^ (72 * m ^ 3) * (2 ^ 5 * 2 ^ (2 * M) * (s + 1))) :=
      Nat.mul_le_mul hK (ih.trans (Nat.mul_le_mul_left _ hR'))
    have hE : 2 * M ^ 2 + 46 + 16 * M + (72 * m ^ 3 + (5 + 2 * M)) + 1 ≤ 72 * M ^ 3 := by
      simp only [hMdef]; nlinarith
    have hfin : 2 ^ 5 * 2 ^ (2 * M) * (s + 1) +
        2 ^ (2 * M ^ 2 + 46) * 2 ^ (16 * M) * (2 ^ (72 * m ^ 3) * (2 ^ 5 * 2 ^ (2 * M) * (s + 1)))
        ≤ 2 ^ (72 * M ^ 3) * (s + 1) := by
      have e : 2 ^ (2 * M ^ 2 + 46) * 2 ^ (16 * M) * (2 ^ (72 * m ^ 3) * (2 ^ 5 * 2 ^ (2 * M) * (s + 1)))
          = 2 ^ (2 * M ^ 2 + 46 + 16 * M + (72 * m ^ 3 + (5 + 2 * M))) * (s + 1) := by
        simp only [pow_add]; ring
      have e2 : 2 ^ 5 * 2 ^ (2 * M) * (s + 1) ≤
          2 ^ (2 * M ^ 2 + 46 + 16 * M + (72 * m ^ 3 + (5 + 2 * M))) * (s + 1) := by
        rw [← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [e]
      calc _ ≤ 2 * (2 ^ (2 * M ^ 2 + 46 + 16 * M + (72 * m ^ 3 + (5 + 2 * M))) * (s + 1)) := by omega
        _ = 2 ^ (2 * M ^ 2 + 46 + 16 * M + (72 * m ^ 3 + (5 + 2 * M)) + 1) * (s + 1) := by
            rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hE)
    omega
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
theorem okZ_of (b : ℕ) (x : ℤ) (E : ℕ) (hE : |x| ≤ 2 ^ E) (hb : E + 1 ≤ b) : okZ b x = true := by
  unfold okZ
  have h : (x.natAbs : ℤ) ≤ 2 ^ E := by rw [Int.natCast_natAbs]; exact hE
  have h' : x.natAbs ≤ 2 ^ E := by exact_mod_cast h
  have := size_add_one_le_of_le_two_pow _ _ h'
  simp only [decide_eq_true_eq]; omega
theorem okQ_of (b : ℕ) (x : ℚ) (D E : ℕ) (hD : x.den ≤ 2 ^ D) (hE : |x| ≤ 2 ^ E)
    (hb : E + D + 1 ≤ b) : okQ b x = true := by
  unfold okQ okZ
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hnum : (x.num.natAbs : ℚ) ≤ 2 ^ (E + D) := by
    have e : (x.num.natAbs : ℚ) = |x| * x.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
        abs_of_pos (by exact_mod_cast x.den_pos : (0 : ℚ) < x.den)]
    rw [e, pow_add]
    exact mul_le_mul hE (by exact_mod_cast hD) (by positivity) (by positivity)
  have h1 := size_add_one_le_of_le_two_pow _ _ (by exact_mod_cast hnum : x.num.natAbs ≤ 2 ^ (E + D))
  have h2 := size_add_one_le_of_le_two_pow _ _ hD
  constructor <;> omega
theorem okZV_iff (b : ℕ) (v : ZV) : okZV b v = true ↔ v.length ≤ b ∧ ∀ x ∈ v, okZ b x = true := by
  simp [okZV, List.all_eq_true]
theorem okQV_iff (b : ℕ) (v : QV) : okQV b v = true ↔ v.length ≤ b ∧ ∀ x ∈ v, okQ b x = true := by
  simp [okQV, List.all_eq_true]
theorem okZM_iff (b : ℕ) (A : ZM) : okZM b A = true ↔ A.length ≤ b ∧ ∀ r ∈ A, okZV b r = true := by
  simp [okZM, List.all_eq_true]
theorem okQM_iff (b : ℕ) (A : QM) : okQM b A = true ↔ A.length ≤ b ∧ ∀ r ∈ A, okQV b r = true := by
  simp [okQM, List.all_eq_true]
theorem levA_le (n L m : ℕ) : levA n L m ≤ levA n L 0 := by
  unfold levA
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by positivity) (by omega)
theorem size_le_self (m : ℕ) : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
def Wb (n L : ℕ) : ℕ :=
  2 * levA n L 0 + (41 + 10 * n) * (16 * n ^ 2 * (levA n L 0 + 1) + 1) + 3 * n + 20
theorem okSec_of_good {n L b : ℕ} (S : Sec) (hG : Good n L S) (hb : Wb n L ≤ b) :
    okSec b S = true := by
  obtain ⟨hWF, hr1, hr2, hm0, hk1, -, hX0, hMc, ⟨DB, hDB0, hDBle, hBent, hcent⟩,
    ⟨DBi, hDBi0, hDBile, hBient⟩, -⟩ := hG
  obtain ⟨hmn, hX0l, hMcl, hcoll, hBsq, hBisq, -⟩ := hWF
  set A0 := levA n L 0
  set A := levA n L S.m
  have hA : A ≤ A0 := levA_le n L S.m
  set K := 16 * n ^ 2 * (A0 + 1) + 1
  set Dx := (40 + 10 * n) * K
  have hr0s : S.r0.size ≤ A + 1 := size_add_one_le_of_le_two_pow _ _ hr2
  have hk : S.kc ≤ K := by
    refine hk1.trans ?_
    unfold cmax
    have : S.m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
    have : 16 * S.m ^ 2 * S.r0.size ≤ 16 * n ^ 2 * (A0 + 1) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega)
    omega
  have hdenB : denB S.m S.kc ≤ 2 ^ Dx := by
    unfold denB
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.mul_le_mul _ hk
    have := (size_le_self S.m).trans hmn
    omega
  have hW : Wb n L = 2 * A0 + (41 + 10 * n) * K + 3 * n + 20 := rfl
  have hKs : (41 + 10 * n) * K = Dx + K := by simp only [Dx]; ring
  have hb' : 2 * A0 + Dx + K + 3 * n + 20 ≤ b := by rw [hW] at hb; omega
  have hWD : A0 + K + Dx + 1 ≤ b := by omega
  have hm3 : 12288 * S.m ^ 3 ≤ 2 ^ (14 + 3 * n) := by
    rw [pow_add]
    apply Nat.mul_le_mul (by norm_num)
    exact (pow_le_two_pow S.m 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnb : n ≤ b := by omega
  unfold okSec
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [okZV_iff]
    refine ⟨by omega, fun x hx => okZ_of b x A (hX0 x hx) (by omega)⟩
  · rw [okZM_iff]
    refine ⟨by omega, fun r hr => ?_⟩
    rw [okZV_iff]
    exact ⟨by rw [hcoll r hr]; omega, fun x hx => okZ_of b x A (hMc r hr x hx) (by omega)⟩
  · rw [okQV_iff]
    refine ⟨by show S.c.length ≤ b; exact (show S.c.length = S.m from rfl) ▸ (by omega), fun x hx => ?_⟩
    obtain ⟨hd, habs⟩ := hcent x hx
    refine okQ_of b x (14 + 3 * n + Dx) (A + K + 1) ?_ ?_ (by omega)
    · have hmpos : 0 < S.m := List.length_pos_of_mem hx
      refine (Nat.le_of_dvd (by positivity) hd).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul hm3 (hDBle.trans hdenB)
    · refine habs.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [okQM_iff]
    refine ⟨by rw [hBsq.1]; omega, fun r hr => ?_⟩
    rw [okQV_iff]
    refine ⟨by rw [hBsq.2 r hr]; omega, fun x hx => ?_⟩
    obtain ⟨hd, habs⟩ := hBent r hr x hx
    refine okQ_of b x Dx (A + K) ?_ ?_ (by omega)
    · exact (Nat.le_of_dvd hDB0 hd).trans (hDBle.trans hdenB)
    · exact habs.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [okQM_iff]
    refine ⟨by rw [hBisq.1]; omega, fun r hr => ?_⟩
    rw [okQV_iff]
    refine ⟨by rw [hBisq.2 r hr]; omega, fun x hx => ?_⟩
    obtain ⟨hd, habs⟩ := hBient r hr x hx
    refine okQ_of b x (A + Dx) K ?_ ?_ (by omega)
    · refine (Nat.le_of_dvd hDBi0 hd).trans (hDBile.trans ?_)
      rw [pow_add]; exact Nat.mul_le_mul hr2 hdenB
    · exact habs.trans (pow_le_pow_right₀ (by norm_num) hk)
  · refine okZ_of b _ A ?_ (by omega)
    have : ((S.r0 : ℤ)) ≤ 2 ^ A := by exact_mod_cast hr2
    rwa [abs_of_nonneg (by positivity)]
  · refine okZ_of b _ K ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    have : S.kc ≤ 2 ^ K := hk.trans Nat.lt_two_pow_self.le
    exact_mod_cast this
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
theorem uL_len {β : Type} (d ρ : β → ℕ) (ctx : β) :
    (uL d ρ ctx).length = 1 + (ρ ctx).size + d ctx := by
  simp [uL, Nat.size_eq_bits_len]; omega
theorem exp_facts (n : ℕ) (hn : 1 ≤ n) :
    72 * n ^ 3 ≤ 2 ^ (4 * n + 16) ∧ 4 * n ^ 2 + 27 * n + 11 + 3 * n ≤ 2 ^ (4 * n + 16) := by
  have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h2 : n ^ 2 ≤ 2 ^ (2 * n) := pow_le_two_pow n 2
  have h3 : n ^ 3 ≤ 2 ^ (3 * n) := pow_le_two_pow n 3
  have hp1 : 2 ^ n ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2 ^ (2 * n) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp0 : 1 ≤ 2 ^ (3 * n) := Nat.one_le_two_pow
  have e : 2 ^ (4 * n + 16) = 2 ^ 16 * 2 ^ n * 2 ^ (3 * n) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hn1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [e]
  constructor <;> nlinarith
theorem Wb_le (n L : ℕ) (hn : 1 ≤ n) : Wb n L ≤ 2 ^ (4 * n ^ 2 + 27 * n + 11) * (L + 1) := by
  unfold Wb levA
  simp only [Nat.sub_zero]
  have hb : (2 ^ 20 * (n + 1) ^ 4) ^ n ≤ 2 ^ ((4 * n + 24) * n) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have := pow_le_two_pow (n + 1) 4
    calc 2 ^ 20 * (n + 1) ^ 4 ≤ 2 ^ 20 * 2 ^ (4 * (n + 1)) := Nat.mul_le_mul_left _ this
      _ = 2 ^ (4 * n + 24) := by rw [← pow_add]; congr 1; ring
  set T := 2 ^ ((4 * n + 24) * n) * (L + 1)
  have hA : (2 ^ 20 * (n + 1) ^ 4) ^ n * (L + 1) ≤ T := Nat.mul_le_mul_right _ hb
  have hT : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set A := (2 ^ 20 * (n + 1) ^ 4) ^ n * (L + 1)
  have h3 : n ^ 3 ≤ 2 ^ (3 * n) := pow_le_two_pow n 3
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hn3 : n ≤ n ^ 3 := by nlinarith
  have s1 : 16 * n ^ 2 * (A + 1) + 1 ≤ 33 * n ^ 2 * T := by nlinarith
  have s2 : 41 + 10 * n ≤ 51 * n := by omega
  have s3 : (41 + 10 * n) * (16 * n ^ 2 * (A + 1) + 1) ≤ 1683 * (n ^ 3 * T) := by
    calc (41 + 10 * n) * (16 * n ^ 2 * (A + 1) + 1) ≤ (51 * n) * (33 * n ^ 2 * T) :=
          Nat.mul_le_mul s2 s1
      _ = 1683 * (n ^ 3 * T) := by ring
  have s4 : 2 * A + 3 * n + 20 ≤ 25 * (n ^ 3 * T) := by
    have : n ≤ n ^ 3 * T := hn3.trans (Nat.le_mul_of_pos_right _ hT)
    have : T ≤ n ^ 3 * T := Nat.le_mul_of_pos_left _ (by positivity)
    have : 1 ≤ n ^ 3 * T := by nlinarith
    omega
  calc 2 * A + (41 + 10 * n) * (16 * n ^ 2 * (A + 1) + 1) + 3 * n + 20
      ≤ 2 ^ 11 * (n ^ 3 * T) := by omega
    _ ≤ 2 ^ 11 * (2 ^ (3 * n) * T) := by gcongr
    _ = 2 ^ (4 * n ^ 2 + 27 * n + 11) * (L + 1) := by
        simp only [T]; rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; ring
theorem rankS_pos {n L : ℕ} (S : Sec) (hG : Good n L S) : 1 ≤ rankS S := by
  obtain ⟨-, -, -, hm0, hk1, -⟩ := hG
  unfold rankS
  rcases h : S.m with _ | M
  · rw [hm0 h]; simp [Steps]
  · rw [h] at hk1
    have : Steps (M + 1) S.r0 = cmax (M + 1) S.r0 + 3 + Kb (M + 1) * Steps M (Rch (M + 1) S.r0) := rfl
    omega
theorem length_le_sum {α : Type} (f : α → ℕ) :
    ∀ (l : List α), (∀ x ∈ l, 1 ≤ f x) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := length_le_sum f l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega
theorem budget_ok' {β : Type} (d ρ : β → ℕ) (e : β × List Unit) (hn : 0 < d e.1)
    (hP : convNeed (d e.1) ≤ e.2.length) :
    Steps (d e.1) (ρ e.1 + 1) ≤ bud d ρ e ∧
    ∀ Lst : List Sec, (∀ S ∈ Lst, Good (d e.1) (ρ e.1 + 1).size S) → rankL Lst ≤ bud d ρ e →
      okSt (bud d ρ e) Lst = true := by
  set n := d e.1
  set P := e.2.length
  set U := (uL d ρ e.1).length
  set L := (ρ e.1 + 1).size
  have hU : U = 1 + (ρ e.1).size + n := uL_len d ρ e.1
  have hL : L ≤ (ρ e.1).size + 1 := by
    apply Nat.size_le.mpr
    have := Nat.lt_size_self (ρ e.1)
    rw [pow_succ]; omega
  have hLU : L + 1 ≤ U := by omega
  have hbud : bud d ρ e = P ^ 2 * U ^ 2 := rfl
  obtain ⟨he1, he2⟩ := exp_facts n hn
  have hPpow : ∀ X, X ≤ 2 ^ (4 * n + 16) → 2 ^ X ≤ P := fun X hX =>
    (Nat.pow_le_pow_right (by norm_num) hX).trans hP
  have hP1 : 1 ≤ P := by have := hPpow 0 (Nat.zero_le _); simpa using this
  have hU1 : 1 ≤ U := by omega
  have hPU : P * U ≤ bud d ρ e := by
    rw [hbud]
    calc P * U ≤ (P * U) * (P * U) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hP1 hU1)
      _ = P ^ 2 * U ^ 2 := by ring
  have hkey : ∀ X, X ≤ 2 ^ (4 * n + 16) → 2 ^ X * (L + 1) ≤ bud d ρ e := fun X hX =>
    (Nat.mul_le_mul (hPpow X hX) hLU).trans hPU
  refine ⟨?_, fun Lst hG hr => ?_⟩
  · exact (steps_le n (ρ e.1 + 1)).trans (hkey _ he1)
  · have hW : Wb n L ≤ bud d ρ e := (Wb_le n L hn).trans (hkey _ (by omega))
    unfold okSt
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, fun S hS => okSec_of_good S (hG S hS) hW⟩
    exact (length_le_sum rankS Lst (fun S hS => rankS_pos S (hG S hS))).trans hr
end FourBlockIP350.CV.T
end
namespace FourBlockIP350.CV
theorem budget_ok : type_of% @FourBlockIP350.CV.T.budget_ok' := @FourBlockIP350.CV.T.budget_ok'
end FourBlockIP350.CV


