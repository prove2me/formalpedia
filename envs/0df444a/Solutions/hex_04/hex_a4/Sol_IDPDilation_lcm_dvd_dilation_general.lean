-- Prove2me | solution 1 for IDPDilation.lcm_dvd_dilation_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:45.918191+00:00
-- url     : https://prove2.me/submissions/0625f06c-7620-4edd-83c0-c3b7719cf3c6

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
open scoped Pointwise
namespace IDPDilation.P22GAux
open FourBlockIP.FPT
theorem sum_digits (Δ N : ℕ) : ∀ m : ℕ, ∑ j : Fin m, (N / Δ ^ (j : ℕ) % Δ) * Δ ^ (j : ℕ) = N % Δ ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_digits Δ N m, Nat.mod_pow_succ (b := Δ) (x := N) (k := m)]
    ring
def encMat (m Δ N : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  if i.val = 0 then ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ)
  else if j.val + 1 = i.val then (Δ : ℤ) else if j = i then -1 else 0
theorem encMat_bound (m Δ N : ℕ) (hΔ : 1 ≤ Δ) : ∀ i j, |encMat m Δ N i j| ≤ (Δ : ℤ) := by
  intro i j
  unfold encMat
  split_ifs
  · have : N / Δ ^ (j : ℕ) % Δ < Δ := Nat.mod_lt _ (by omega)
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast this.le
  · simp
  · simp; exact_mod_cast hΔ
  · simp
theorem prop_22 (cls : MatrixClass) (M m Δ : ℕ) (hΔ : 1 ≤ Δ) (hm : 1 ≤ m)
    (hcls : ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (h : IDPAfterDilation cls M) : (Finset.Icc 1 (Δ ^ m - 1)).lcm id ∣ M := by
  classical
  apply Finset.lcm_dvd
  intro N hN
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hN
  simp only [id]
  have hNlt : N < Δ ^ m := by have : 1 ≤ Δ ^ m := Nat.one_le_pow _ _ hΔ; omega
  set A := encMat m Δ N with hAdef
  let i0 : Fin m := ⟨0, hm⟩
  let b : Fin m → ℤ := fun i => if i.val = 0 then 1 else 0
  have hI := h m m A (hcls m A (encMat_bound m Δ N hΔ)) b
  have hNr : (0 : ℝ) < N := by exact_mod_cast h1
  have hdig : ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * (Δ : ℝ) ^ (j : ℕ) = N := by
    have := sum_digits Δ N m
    rw [Nat.mod_eq_of_lt hNlt] at this
    exact_mod_cast this
  set x : Fin m → ℝ := fun j => (Δ : ℝ) ^ (j : ℕ) / N with hx
  have hxP : (∀ j, 0 ≤ x j) ∧ (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b := by
    refine ⟨fun j => by positivity, ?_⟩
    funext i
    simp only [castVec, b, hAdef, encMat]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, Int.cast_natCast, Int.cast_one]
      have hh : ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * x j =
          (∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * (Δ : ℝ) ^ (j : ℕ)) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => by simp only [hx]; ring)
      rw [hh, hdig, div_self hNr.ne']
    · simp only [hi, if_false]
      have hi1 : 0 < i.val := Nat.pos_of_ne_zero hi
      let ip : Fin m := ⟨i.val - 1, by omega⟩
      have hip : ip.val + 1 = i.val := by simp [ip]; omega
      have hne : ip ≠ i := by intro h; rw [Fin.ext_iff] at h; simp [ip] at h; omega
      rw [Fintype.sum_eq_add ip i hne]
      · simp only [hip, if_true, hne, if_false, show ¬ (i.val + 1 = i.val) by omega, Int.cast_natCast,
          Int.cast_neg, Int.cast_one, Int.cast_zero]
        simp only [hx]
        have : (Δ : ℝ) ^ (i : ℕ) = Δ * Δ ^ (ip : ℕ) := by
          rw [← hip, pow_succ]; ring
        rw [this]; ring
      · intro j hj
        have hj1 : j ≠ i := hj.2
        have hj2 : j.val + 1 ≠ i.val := by
          intro h; apply hj.1; ext; simp [ip]; omega
        simp [hj1, hj2]
  have hmem : castVec (fun j : Fin m => (M : ℤ) * (Δ : ℤ) ^ (j : ℕ)) ∈ (N : ℝ) • ((M : ℝ) •
      {x : Fin m → ℝ | (∀ j, 0 ≤ x j) ∧ (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
    refine ⟨(M : ℝ) • x, ⟨x, hxP, rfl⟩, ?_⟩
    funext j
    simp only [castVec, Pi.smul_apply, smul_eq_mul, hx]
    push_cast
    field_simp
  obtain ⟨xs, hxs, _⟩ := hI N _ hmem
  have h0 : 0 < N := h1
  obtain ⟨y, ⟨hy0, hyeq⟩, hy⟩ := hxs ⟨0, h0⟩
  have hrow : ∀ i : Fin m, i.val ≠ 0 → ∀ ip : Fin m, ip.val + 1 = i.val → y i = Δ * y ip := by
    intro i hi ip hip
    have e := congrFun hyeq i
    simp only [castVec, b, hi, if_false, hAdef, encMat] at e
    have hne : ip ≠ i := by intro h; rw [h] at hip; omega
    rw [Fintype.sum_eq_add ip i hne] at e
    · simp only [hip, if_true, show ¬ (i.val + 1 = i.val) by omega, if_false, Int.cast_natCast,
        Int.cast_neg, Int.cast_one, Int.cast_zero] at e
      linarith
    · intro j hj
      have hj1 : j ≠ i := hj.2
      have hj2 : j.val + 1 ≠ i.val := by
        intro h; apply hj.1; ext; omega
      simp [hj1, hj2]
  have hpow : ∀ (t : ℕ) (ht : t < m), y ⟨t, ht⟩ = (Δ : ℝ) ^ t * y i0 := by
    intro t
    induction t with
    | zero => intro ht; simp [i0]
    | succ t ih =>
      intro ht
      rw [hrow ⟨t + 1, ht⟩ (by simp) ⟨t, by omega⟩ rfl, ih (by omega), pow_succ]; ring
  have e0 := congrFun hyeq i0
  simp only [castVec, b, i0, if_true, hAdef, encMat] at e0
  have : ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * y j = N * y i0 := by
    rw [← hdig, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by rw [hpow j.val j.isLt]; ring)
  simp only [Int.cast_natCast, Int.cast_one] at e0
  have hy00 : (N : ℝ) * y i0 = 1 := by
    rw [← this]; exact e0
  have e2 := congrFun hy i0
  simp only [castVec, Pi.smul_apply, smul_eq_mul] at e2
  have hcalc : ((xs ⟨0, h0⟩ i0 : ℤ) : ℝ) * N = M := by
    rw [← e2]; linear_combination (M : ℝ) * hy00
  have : (xs ⟨0, h0⟩ i0 : ℤ) * N = M := by exact_mod_cast hcalc
  exact Int.natCast_dvd_natCast.mp ⟨_, by linarith⟩
end IDPDilation.P22GAux
open FourBlockIP.FPT in
theorem solution (cls : MatrixClass) (M m Δ : ℕ) (hΔ : 1 ≤ Δ) (hm : 1 ≤ m)
    (hcls : ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (h : IDPAfterDilation cls M) : (Finset.Icc 1 (Δ ^ m - 1)).lcm id ∣ M :=
  IDPDilation.P22GAux.prop_22 cls M m Δ hΔ hm hcls h
