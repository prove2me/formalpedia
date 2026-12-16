-- Prove2me | solution 1 for Aird2026.elem_commutator_eq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:23:34.680578+00:00
-- url     : https://prove2.me/submissions/32d94fab-d319-4e7b-8619-1e363844d747

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open Matrix
open scoped MatrixGroups

namespace Aird2026

/-- Equation (1): `[E_ij(a), E_jk(b)] = E_ik(ab)` for distinct `i, j, k`. -/
theorem elem_commutator_eq_arch (n m : ℕ) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : ZMod m) :
    elem n m i j a * elem n m j k b * elem n m i j (-a) * elem n m j k (-b) =
      elem n m i k (a * b) := by
  have z1 : single i j a * single i j (-a) = (0 : Mnm n m) :=
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have z2 : single j k b * single i j (-a) = (0 : Mnm n m) :=
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm _
  have z3 : single i k (a * b) * single i j (-a) = (0 : Mnm n m) :=
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm _
  have z4 : single j k b * single j k (-b) = (0 : Mnm n m) :=
    Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm _
  have z5 : single i k (a * b) * single j k (-b) = (0 : Mnm n m) :=
    Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm _
  simp only [elem, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same, z1, z2, z3,
    z4, z5, add_zero]
  ext x y
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

/-- Equation (9): `E_12(-b) L(b) E_12(-b) L(b)^{-1} E_12(b) = E_21` for a unit `b`. -/
theorem lower_recovery_eq (m : ℕ) (b : (ZMod m)ˣ) :
    elem 2 m 0 1 (-(b : ZMod m)) * lowL m b * elem 2 m 0 1 (-(b : ZMod m)) * (lowL m b)⁻¹ *
      elem 2 m 0 1 (b : ZMod m) = elem 2 m 1 0 1 := by
  have hinv : (lowL m b)⁻¹ = !![((b⁻¹ : (ZMod m)ˣ) : ZMod m), 0; -((b⁻¹ : (ZMod m)ˣ) : ZMod m), 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [lowL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]
  have hb : ((b⁻¹ : (ZMod m)ˣ) : ZMod m) * b = 1 := Units.inv_mul b
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [elem, lowL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] <;>
    first | ring1 | linear_combination hb | linear_combination (b : ZMod m) * hb

/-- Section 2: `det P(c) = (-1)^(n-1) c`. -/
theorem det_cycP (n m : ℕ) (hn : 2 ≤ n) (c : ZMod m) : (cycP n m c).det = (-1) ^ (n - 1) * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hfac : cycP (k + 1) m c =
      diagonal (fun i : Fin (k + 1) => if i = Fin.last k then c else 1) *
        (finRotate (k + 1)).permMatrix (ZMod m) := by
    ext i j
    simp only [cycP, diagonal_mul, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    have hj := j.isLt
    by_cases hi : i = Fin.last k
    · subst hi
      rw [finRotate_last, if_pos rfl, Fin.val_last]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        rw [if_neg (by omega), if_neg (by tauto), if_neg (Ne.symm hj0), mul_zero]
    · have hv := coe_finRotate_of_ne_last hi
      have hil : i.val < k := by
        have := i.isLt
        have : i.val ≠ k := fun h => hi (Fin.ext (by simpa using h))
        omega
      rw [if_neg hi, one_mul]
      by_cases hij : finRotate (k + 1) i = j
      · rw [if_pos hij, if_pos (by rw [← hij, hv])]
      · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (by rw [hv]; exact h))), if_neg (by omega)]
  rw [hfac, det_mul, det_diagonal, det_permutation, sign_finRotate, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]
  simp [mul_comm]

/-- From the proof of Corollary 5.4: if `gcd(n, φ(m)) = 1` then the natural map
`SL_n(Z_m) → PGL_n(Z_m)` is bijective. -/
theorem sl_to_pgl_bijective (n m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime n m.totient) :
    Function.Bijective (SpecialLinearGroup.toPGL : SLnm n m →* PGLnm n m) := by
  have : NeZero m := ⟨by omega⟩
  have hcard : Nat.card (ZMod m)ˣ = m.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hcop' : (Nat.card (ZMod m)ˣ).Coprime n := by rw [hcard]; exact hcop.symm
  constructor
  · rw [injective_iff_map_eq_one]
    intro A hA
    have hc : SpecialLinearGroup.toGL A ∈ Subgroup.center (GLnm n m) :=
      ProjGenLinGroup.mk_eq_one.mp hA
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    have hdet : u ^ n = 1 := by
      have h2 : Matrix.GeneralLinearGroup.det (SpecialLinearGroup.toGL A) = 1 := by
        ext
        rw [Matrix.GeneralLinearGroup.val_det_apply, SpecialLinearGroup.coe_GL_coe_matrix]
        exact A.2
      rwa [← hu, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at h2
    have hu1 : u = 1 := by
      have := (powCoprime hcop').injective (show u ^ n = (1 : (ZMod m)ˣ) ^ n by rw [hdet, one_pow])
      exact this
    subst hu1
    ext i j
    have := congrArg (fun g : GLnm n m => (g : Mnm n m) i j) hu
    simp only [map_one, Units.val_one] at this
    simpa using this.symm
  · intro g
    induction g using ProjGenLinGroup.induction_on with
    | mk A =>
      set d : (ZMod m)ˣ := Matrix.GeneralLinearGroup.det A
      set v : (ZMod m)ˣ := (powCoprime hcop').symm d
      have hv : v ^ n = d := (powCoprime hcop').apply_symm_apply d
      let B : GLnm n m := Matrix.GeneralLinearGroup.scalar (Fin n) v⁻¹ * A
      have hBu : Matrix.GeneralLinearGroup.det B = 1 := by
        simp only [B, map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
        rw [inv_pow, hv]
        exact inv_mul_cancel d
      have hB : (B : Mnm n m).det = 1 := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, hBu, Units.val_one]
      refine ⟨⟨(B : Mnm n m), hB⟩, ?_⟩
      have hBA : SpecialLinearGroup.toGL (⟨(B : Mnm n m), hB⟩ : SLnm n m) = B := by
        ext i j; rfl
      change ProjGenLinGroup.mk (SpecialLinearGroup.toGL _) = ProjGenLinGroup.mk A
      rw [hBA, map_mul, ProjGenLinGroup.mk_scalar, one_mul]

end Aird2026

open Matrix
open scoped MatrixGroups

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Aird2026 in
theorem solution (n m : ℕ) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : ZMod m) :
    elem n m i j a * elem n m j k b * elem n m i j (-a) * elem n m j k (-b) =
      elem n m i k (a * b) := by
  apply Aird2026.elem_commutator_eq_arch <;> assumption
