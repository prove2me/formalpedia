-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P39.real_normal_form_unique
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:13:17.365277+00:00
-- url     : https://prove2.me/submissions/e94ad7f4-2299-409c-b26b-4591e3e827cd

import Definitions.hex_99.hex_3f.Def_QAlgorithms_Papers_Independent_Intake100_P39

noncomputable section

open scoped BigOperators Matrix

namespace QAlgorithms.Papers.Independent.Intake100.P39

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
open QAlgorithms.Papers.Independent.Gap50repair.P01 (Coord GroupedRealMatrix omegaR shifted generalizedSpace)

/-! Combinatorial reconstruction from the kernel dimensions and inertia. -/

private theorem signedFiberEquiv {L K : ℕ} (r : Fin L → ℕ) (s : Fin L → ℤ)
    (t : Fin K → ℕ) (u : Fin K → ℤ)
    (h : ∀ k ε, (Finset.univ.filter fun j => r j = k ∧ s j = ε).card =
      (Finset.univ.filter fun j => t j = k ∧ u j = ε).card) : SameBlocks r s t u := by
  classical
  let f (i : Fin L) := (r i, s i)
  let g (i : Fin K) := (t i, u i)
  have hf (p : ℕ × ℤ) : Fintype.card {i // f i = p} = Fintype.card {i // g i = p} := by
    rcases p with ⟨k, ε⟩
    simpa only [Fintype.card_subtype, f, g, Prod.mk.injEq] using h k ε
  let e (p : ℕ × ℤ) := Fintype.equivOfCardEq (hf p)
  refine ⟨Equiv.ofFiberEquiv e, fun i => ?_⟩
  change r i = t ((e (f i) ⟨i, rfl⟩).val) ∧ s i = u ((e (f i) ⟨i, rfl⟩).val)
  simpa only [f, g, Prod.mk.injEq] using (e (f i) ⟨i, rfl⟩).property.symm

private def blockNullity {L : ℕ} (r : Fin L → ℕ) (s : Fin L → ℤ) (p : ℕ) : ℕ :=
  ∑ j, if s j = 0 then 2 * min p (r j) else min p (2 * r j)

private theorem min_secondDifference (p m : ℕ) (hp : 0 < p) :
    2 * min p m = min (p - 1) m + min (p + 1) m + (if m = p then 1 else 0) := by
  rcases lt_trichotomy m p with h | rfl | h
  · have h₁ : m ≤ p - 1 := by omega
    simp [min_eq_right h.le, min_eq_right h₁, min_eq_right (h.le.trans (Nat.le_succ p)), h.ne]
    omega
  · rw [min_eq_right (Nat.le_succ m), min_eq_left (Nat.sub_le m 1)]
    simp
    omega
  · have h₁ : p - 1 ≤ m := (Nat.sub_le p 1).trans h.le
    simp [min_eq_left h.le, min_eq_left h₁, min_eq_left (by omega : p + 1 ≤ m), h.ne.symm]
    omega

private theorem blockNullity_secondDifference {L : ℕ} (r : Fin L → ℕ) (s : Fin L → ℤ)
    (p : ℕ) (hp : Odd p) :
    2 * blockNullity r s p = blockNullity r s (p - 1) + blockNullity r s (p + 1) +
      2 * (Finset.univ.filter fun j => r j = p ∧ s j = 0).card := by
  classical
  obtain ⟨a, ha⟩ := hp
  have hpos : 0 < p := by omega
  unfold blockNullity
  have hc : 2 * (Finset.univ.filter fun j => r j = p ∧ s j = 0).card =
      ∑ j, if r j = p ∧ s j = 0 then 2 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_comm _ _
  rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : s j = 0
  · simp only [hj, and_true, if_true]
    have h := min_secondDifference p (r j) hpos
    by_cases hr : r j = p <;> simp only [hr, if_true, if_false] at h ⊢ <;> omega
  · have hn : 2 * r j ≠ p := by omega
    simpa [hj, hn] using min_secondDifference p (2 * r j) hpos

private theorem inertia_inj : Function.Injective rankSignature := by
  rintro ⟨p,q⟩ ⟨r,s⟩ h
  rw [rankSignature, rankSignature, Prod.mk.injEq] at h
  obtain ⟨h₁,h₂⟩ := h
  have hp : p = r := by omega
  have hq : q = s := by omega
  simp [hp, hq]

/-! Complex kernels and the real primary space. -/

private def reCoord (n : ℕ) : CVec n →ₗ[ℝ] RVec n :=
  LinearMap.pi fun i => Complex.reCLM.toLinearMap.comp (LinearMap.proj i)

private def imCoord (n : ℕ) : CVec n →ₗ[ℝ] RVec n :=
  LinearMap.pi fun i => Complex.imCLM.toLinearMap.comp (LinearMap.proj i)

private theorem re_shift {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (v : CVec n) :
    reCoord n (shifted A (a : ℂ) v) = realShift A a (reCoord n v) := by
  ext i
  simp [reCoord, shifted, realShift, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, complexify,
    Complex.sub_re, Complex.mul_re, Module.End.one_apply]

private theorem im_shift {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (v : CVec n) :
    imCoord n (shifted A (a : ℂ) v) = realShift A a (imCoord n v) := by
  ext i
  simp [imCoord, shifted, realShift, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, complexify,
    Complex.sub_im, Complex.mul_im, Module.End.one_apply]

private theorem re_shift_pow {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (p : ℕ) (v : CVec n) :
    reCoord n ((shifted A (a : ℂ) ^ p) v) = (realShift A a ^ p) (reCoord n v) := by
  induction p with
  | zero => simp
  | succ p ih => simp only [pow_succ', Module.End.mul_apply, re_shift, ih]

private theorem im_shift_pow {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (p : ℕ) (v : CVec n) :
    imCoord n ((shifted A (a : ℂ) ^ p) v) = (realShift A a ^ p) (imCoord n v) := by
  induction p with
  | zero => simp
  | succ p ih => simp only [pow_succ', Module.End.mul_apply, im_shift, ih]

private theorem ker_complex_iff {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (p : ℕ) (v : CVec n) :
    v ∈ LinearMap.ker (shifted A (a : ℂ) ^ p) ↔
      reCoord n v ∈ LinearMap.ker (realShift A a ^ p) ∧
      imCoord n v ∈ LinearMap.ker (realShift A a ^ p) := by
  simp only [LinearMap.mem_ker, ← re_shift_pow, ← im_shift_pow]
  generalize (shifted A (a : ℂ) ^ p) v = w
  constructor
  · intro h
    simp [h]
  · rintro ⟨hr, hi⟩
    ext i
    exact Complex.ext (congrFun hr i) (congrFun hi i)

private theorem complex_nullity {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (p : ℕ) :
    kernelDim A (a : ℂ) p = Module.finrank ℝ (LinearMap.ker (realShift A a ^ p)) := by
  let C := LinearMap.ker (shifted A (a : ℂ) ^ p)
  let R := LinearMap.ker (realShift A a ^ p)
  let f : C →ₗ[ℝ] R × R := LinearMap.prod
    ((reCoord n).comp (C.subtype.restrictScalars ℝ) |>.codRestrict R
      (fun x => ((ker_complex_iff A a p x).mp x.property).1))
    ((imCoord n).comp (C.subtype.restrictScalars ℝ) |>.codRestrict R
      (fun x => ((ker_complex_iff A a p x).mp x.property).2))
  let e := LinearEquiv.ofBijective f (by
    constructor
    · intro x y h
      apply Subtype.ext
      ext i
      exact Complex.ext (congrFun (congrArg (fun z : R × R => z.1.val) h) i)
        (congrFun (congrArg (fun z : R × R => z.2.val) h) i)
    · rintro ⟨x,y⟩
      let v : CVec n := fun i => ⟨x.val i, y.val i⟩
      exact ⟨⟨v, (ker_complex_iff A a p v).mpr ⟨x.property, y.property⟩⟩, rfl⟩)
  have hd := e.finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ C,
    Complex.finrank_real_complex] at hd
  change Module.finrank ℂ C = Module.finrank ℝ R
  omega

private theorem primary_eq_ker {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ)
    (ha : a = 1 ∨ a = -1) :
    primaryReal A (a : ℂ) = LinearMap.ker (realShift A a ^ (2 * n)) := by
  have h (a : ℝ) (ha : a = 1 ∨ a = -1) : eigenOrbit (a : ℂ) = {(a : ℂ)} := by
    rcases ha with rfl | rfl <;> simp [eigenOrbit]
  ext v
  change realEmbed n v ∈ primaryComplex A (a : ℂ) ↔ _
  rw [primaryComplex, h a ha, Finset.iSup_singleton]
  rw [generalizedSpace, ker_complex_iff]
  have hr : reCoord n (realEmbed n v) = v := by ext i; simp [reCoord, realEmbed]
  have hi : imCoord n (realEmbed n v) = 0 := by ext i; simp [imCoord, realEmbed]
  simp [hr, hi]

private theorem ker_le_primary {n : ℕ} (A : GroupedRealMatrix n) (a : ℝ)
    (ha : a = 1 ∨ a = -1) (p : ℕ) :
    LinearMap.ker (realShift A a ^ p) ≤ primaryReal A (a : ℂ) := by
  rw [primary_eq_ker A a ha]
  have hd : Module.finrank ℝ (RVec n) = 2 * n := by simp [RVec, Nat.two_mul]
  rw [← hd]
  exact Module.End.ker_pow_le_ker_pow_finrank _ _

/-! Jordan chains in the signed blocks. -/

private theorem pow_apply_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) (i j : ℕ) (v : E) : (T ^ (i + j)) v = (T ^ i) ((T ^ j) v) := by
  rw [pow_add, Module.End.mul_apply]

private theorem pow_kills {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) {i j : ℕ} (h : i ≤ j) {v : E} (hv : (T ^ i) v = 0) :
    (T ^ j) v = 0 := by
  rw [← Nat.sub_add_cancel h, pow_apply_add, hv, map_zero]

private theorem independent_chain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) (v : E) (d : ℕ) (hd : (T ^ d) v = 0)
    (hprev : (T ^ (d - 1)) v ≠ 0) :
    LinearIndependent ℝ (fun i : Fin d => (T ^ i.val) v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf
  suffices ∀ i : ℕ, ∀ h : i < d, f ⟨i,h⟩ = 0 by
    intro i
    exact this i.val i.isLt
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have h := congrArg (fun x => (T ^ (d - 1 - i)) x) hf
    simp only [map_sum, map_smul, map_zero, ← pow_apply_add] at h
    have hs : (∑ j : Fin d, f j • (T ^ (d - 1 - i + j.val)) v) =
        f ⟨i,hi⟩ • (T ^ (d - 1)) v := by
      rw [Finset.sum_eq_single ⟨i,hi⟩]
      · change f ⟨i,hi⟩ • (T ^ (d - 1 - i + i)) v = _
        rw [show d - 1 - i + i = d - 1 by omega]
      · intro j _ hj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · rw [show f j = 0 from ih j.val hlt j.isLt, zero_smul]
        · have hgt' : i < j.val := hgt
          rw [pow_kills T (by omega) hd, smul_zero]
      · simp
    rw [hs, smul_eq_zero] at h
    exact h.resolve_right hprev

private def upper (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := jordan 0 m

private def up (m : ℕ) : Module.End ℝ (Fin m → ℝ) := Matrix.toLin' (upper m)
private def down (m : ℕ) : Module.End ℝ (Fin m → ℝ) := Matrix.toLin' (upper m).transpose

private theorem upper_entry {m : ℕ} (i j : Fin m) :
    upper m i j = if i.val + 1 = j.val then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [upper, jordan]
  · simp [upper, jordan, h]

private theorem jordan_decomp (a : ℝ) (m : ℕ) : jordan a m = a • 1 + upper m := by
  ext i j
  by_cases h : i = j <;> simp [jordan, upper, h]

private theorem up_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    up m x i = if h : i.val + 1 < m then x ⟨i.val + 1,h⟩ else 0 := by
  classical
  simp only [up, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, upper_entry, ite_mul, one_mul,
    zero_mul]
  split
  · rename_i h
    have h' (j : Fin m) : i.val + 1 = j.val ↔ j = ⟨i.val + 1,h⟩ := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp [h']
  · rename_i h
    apply Finset.sum_eq_zero
    intro j _
    simp [show i.val + 1 ≠ j.val by have := j.isLt; omega]

private theorem up_pow_apply {m : ℕ} (x : Fin m → ℝ) (p : ℕ) (i : Fin m) :
    (up m ^ p) x i = if h : i.val + p < m then x ⟨i.val + p,h⟩ else 0 := by
  induction p generalizing i with
  | zero => simp [i.isLt]
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, up_apply]
    by_cases h : i.val + 1 < m
    · rw [dif_pos h, ih]
      by_cases hh : i.val + (p + 1) < m
      · rw [dif_pos hh, dif_pos (show i.val + 1 + p < m by omega)]
        exact congrArg x (Fin.ext (by change i.val + 1 + p = i.val + (p + 1); omega))
      · rw [dif_neg hh, dif_neg (show ¬ i.val + 1 + p < m by omega)]
    · rw [dif_neg h, dif_neg (by omega)]

private theorem down_single_succ {m : ℕ} (i : Fin m) :
    down m (Pi.single i 1) =
      if h : i.val + 1 < m then Pi.single (⟨i.val + 1,h⟩ : Fin m) 1 else 0 := by
  classical
  ext j
  simp only [down, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.transpose_apply, upper_entry]
  by_cases hi : i.val + 1 < m
  · rw [dif_pos hi]
    have h (j : Fin m) : i.val + 1 = j.val ↔ j = ⟨i.val + 1,hi⟩ := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp [h, Pi.single_apply]
  · rw [dif_neg hi]
    have h : i.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [h]

private theorem jordan_det_unit (a : ℝ) (m : ℕ) (ha : a ≠ 0) : IsUnit (jordan a m).det := by
  have hT : (jordan a m).IsUpperTriangular := by
    intro i j h
    have hne : i ≠ j := ne_of_gt h
    have hv : i.val > j.val := h
    simp [jordan, hne, show i.val + 1 ≠ j.val by omega]
  rw [Matrix.det_of_isUpperTriangular hT]
  simpa [jordan, isUnit_iff_ne_zero] using pow_ne_zero m ha

private def jinv (a : ℝ) (m : ℕ) : Module.End ℝ (Fin m → ℝ) :=
  Matrix.toLin' (jordan a m)⁻¹

private def uShift (a : ℝ) (m : ℕ) : Module.End ℝ (Fin m → ℝ) := jinv a m - a • 1

private theorem jinv_mul_jordan (a : ℝ) (m : ℕ) (ha : a ≠ 0) :
    jinv a m * Matrix.toLin' (jordan a m) = 1 := by
  change Matrix.toLinAlgEquiv' (jordan a m)⁻¹ * Matrix.toLinAlgEquiv' (jordan a m) = 1
  rw [← map_mul, Matrix.nonsing_inv_mul _ (jordan_det_unit a m ha), map_one]

private theorem jordan_mul_jinv (a : ℝ) (m : ℕ) (ha : a ≠ 0) :
    Matrix.toLin' (jordan a m) * jinv a m = 1 := by
  change Matrix.toLinAlgEquiv' (jordan a m) * Matrix.toLinAlgEquiv' (jordan a m)⁻¹ = 1
  rw [← map_mul, Matrix.mul_nonsing_inv _ (jordan_det_unit a m ha), map_one]

private theorem jordan_toLin (a : ℝ) (m : ℕ) :
    Matrix.toLin' (jordan a m) = a • 1 + up m := by
  have h (M : Matrix (Fin m) (Fin m) ℝ) : Matrix.toLinAlgEquiv' M = Matrix.toLin' M := rfl
  simp only [← h, up, jordan_decomp, map_add, map_smul, map_one]

private theorem jinv_commute (a : ℝ) (m : ℕ) (ha : a ≠ 0) :
    Commute (jinv a m) (up m) := by
  have h₁ := jinv_mul_jordan a m ha
  have h₂ := jordan_mul_jinv a m ha
  rw [jordan_toLin, mul_add, mul_smul_comm, mul_one] at h₁
  rw [jordan_toLin, add_mul, smul_mul_assoc, one_mul] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

private theorem ushift_factor (a : ℝ) (m : ℕ) (ha : a * a = 1) (ha0 : a ≠ 0) :
    uShift a m = (-a) • (jinv a m * up m) := by
  have h := jinv_mul_jordan a m ha0
  rw [jordan_toLin, mul_add, mul_smul_comm, mul_one] at h
  have hs := congrArg (fun x : Module.End ℝ (Fin m → ℝ) => a • x) h
  simp only [smul_add, smul_smul, ha, one_smul] at hs
  calc
    uShift a m = -(a • (jinv a m * up m)) := by
      unfold uShift
      rw [← hs]
      abel
    _ = _ := (neg_smul a _).symm

private theorem ushift_pow (a : ℝ) (m p : ℕ) (ha : a * a = 1) (ha0 : a ≠ 0) :
    uShift a m ^ p = (-a) ^ p • (jinv a m ^ p * up m ^ p) := by
  rw [ushift_factor a m ha ha0, smul_pow, (jinv_commute a m ha0).mul_pow]

private theorem jinv_injective (a : ℝ) (m : ℕ) (ha : a ≠ 0) : Function.Injective (jinv a m) := by
  intro x y h
  have hh := congrArg (Matrix.toLin' (jordan a m)) h
  simpa only [← Module.End.mul_apply, jordan_mul_jinv a m ha, Module.End.one_apply] using hh

private theorem last_jinv (a : ℝ) (m : ℕ) (hm : 0 < m) (ha : a * a = 1) (ha0 : a ≠ 0)
    (x : Fin m → ℝ) : jinv a m x ⟨m-1,by omega⟩ = a * x ⟨m-1,by omega⟩ := by
  let i : Fin m := ⟨m-1,by omega⟩
  have h := congrArg (fun T : Module.End ℝ (Fin m → ℝ) => T x i) (jordan_mul_jinv a m ha0)
  simp only [jordan_toLin, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, up_apply] at h
  rw [dif_neg (by dsimp [i]; omega), add_zero] at h
  calc
    jinv a m x i = a * (a * jinv a m x i) := by rw [← mul_assoc, ha, one_mul]
    _ = a * x i := by rw [h]

private def leftVec {m : ℕ} (x : Fin m → ℝ) : Coord m → ℝ := Sum.elim x 0
private def rightVec {m : ℕ} (x : Fin m → ℝ) : Coord m → ℝ := Sum.elim 0 x

@[simp] private theorem leftVec_zero (m : ℕ) : leftVec (0 : Fin m → ℝ) = 0 := by
  ext (i | i) <;> rfl

@[simp] private theorem rightVec_zero (m : ℕ) : rightVec (0 : Fin m → ℝ) = 0 := by
  ext (i | i) <;> rfl

private def localShift (a : ℝ) (m : ℕ) (s : ℝ) : Module.End ℝ (Coord m → ℝ) :=
  Matrix.toLin' (signedBlock a m s) - a • 1

private theorem shift_leftVec (a : ℝ) (m : ℕ) (s : ℝ) (x : Fin m → ℝ) :
    localShift a m s (leftVec x) = leftVec (uShift a m x) := by
  ext (i | i) <;> simp [localShift, signedBlock, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec,
    leftVec, uShift, jinv, Matrix.mulVec, dotProduct]

private theorem shift_leftVec_pow (a : ℝ) (m : ℕ) (s : ℝ) (p : ℕ) (x : Fin m → ℝ) :
    (localShift a m s ^ p) (leftVec x) = leftVec ((uShift a m ^ p) x) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ', Module.End.mul_apply, ih, shift_leftVec, pow_succ', Module.End.mul_apply]

private theorem lastDiag_single {m : ℕ} (s : ℝ) (i : Fin m) :
    Matrix.toLin' (lastDiagonal m s) (Pi.single i 1) =
      if i.val + 1 = m then s • Pi.single i 1 else 0 := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    by_cases hh : i.val + 1 = m <;>
      simp [Matrix.toLin'_apply, lastDiagonal, Matrix.mulVec_diagonal, hh]
  · simp [Matrix.toLin'_apply, lastDiagonal, Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]
    split <;> simp [Pi.single_eq_of_ne h]

private theorem shift_rightVec (a : ℝ) (m : ℕ) (s : ℝ) (i : Fin m) :
    localShift a m s (rightVec (Pi.single i 1)) =
      leftVec (jinv a m (Matrix.toLin' (lastDiagonal m s) (Pi.single i 1))) +
        rightVec (down m (Pi.single i 1)) := by
  have hm : (jordan a m).transpose = a • (1 : Matrix (Fin m) (Fin m) ℝ) + (upper m).transpose := by
    rw [jordan_decomp, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  ext (j | j)
  · simp only [localShift, signedBlock, Matrix.toLin'_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, rightVec, leftVec, Sum.elim_inl, Pi.zero_apply, mul_zero, sub_zero, jinv]
    have hv : (Sum.elim 0 (Pi.single i (1 : ℝ)) : Coord m → ℝ) = Pi.single (Sum.inr i) 1 := by
      ext (k | k) <;> simp [Pi.single_apply]
    rw [hv, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, add_zero]
  · simp only [localShift, signedBlock, Matrix.toLin'_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, rightVec, leftVec, Sum.elim_inr, Pi.zero_apply, zero_add, down]
    have hv : (Sum.elim 0 (Pi.single i (1 : ℝ)) : Coord m → ℝ) = Pi.single (Sum.inr i) 1 := by
      ext (k | k) <;> simp [Pi.single_apply]
    rw [hv, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.fromBlocks_apply₂₂, hm,
      Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases h : j = i <;> simp [h]

private theorem shift_rightVec_next (a : ℝ) (m : ℕ) (s : ℝ) (i : Fin m) (hi : i.val + 1 < m) :
    localShift a m s (rightVec (Pi.single i 1)) = rightVec (Pi.single ⟨i.val + 1,hi⟩ 1) := by
  rw [shift_rightVec, lastDiag_single, if_neg (ne_of_lt hi), map_zero, down_single_succ, dif_pos hi]
  simp

private def first (m : ℕ) (hm : 0 < m) : Fin m := ⟨0,hm⟩
private def last (m : ℕ) (hm : 0 < m) : Fin m := ⟨m - 1,by omega⟩

private theorem right_chain_step (a : ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ) (p : ℕ) (hp : p < m) :
    (localShift a m s ^ p) (rightVec (Pi.single (first m hm) 1)) =
      rightVec (Pi.single ⟨p,hp⟩ 1) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), shift_rightVec_next (hi := hp)]

private theorem right_chain_mid (a : ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ) :
    (localShift a m s ^ m) (rightVec (Pi.single (first m hm) 1)) =
      leftVec (s • jinv a m (Pi.single (last m hm) 1)) := by
  have hm' : m - 1 < m := by omega
  have hm'' : m - 1 + 1 = m := by omega
  have hp : localShift a m s ^ m = localShift a m s * localShift a m s ^ (m-1) := by
    rw [← pow_succ', hm'']
  rw [hp, Module.End.mul_apply, right_chain_step (hp := hm'), shift_rightVec, lastDiag_single,
    if_pos hm'', down_single_succ, dif_neg (by change ¬ m - 1 + 1 < m; omega), map_smul]
  simp [last]

private theorem right_chain_after (a : ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ) (p : ℕ) :
    (localShift a m s ^ (p + m)) (rightVec (Pi.single (first m hm) 1)) =
      leftVec ((uShift a m ^ p) (s • jinv a m (Pi.single (last m hm) 1))) := by
  rw [pow_apply_add, right_chain_mid, shift_leftVec_pow]

private theorem up_pow_last_zero (m : ℕ) (x : Fin m → ℝ) : (up m ^ m) x = 0 := by
  ext i
  rw [up_pow_apply, dif_neg (by omega), Pi.zero_apply]

private theorem up_pow_last_nonzero (m : ℕ) (hm : 0 < m) :
    (up m ^ (m-1)) (Pi.single (last m hm) (1 : ℝ)) ≠ 0 := by
  intro h
  have hh := congrFun h (first m hm)
  rw [up_pow_apply, dif_pos (by change 0 + (m-1) < m; omega)] at hh
  simp [first, last] at hh

private theorem ushift_top (a : ℝ) (m : ℕ) (ha : a * a = 1) (ha0 : a ≠ 0) (x : Fin m → ℝ) :
    (uShift a m ^ m) x = 0 := by
  rw [ushift_pow a m m ha ha0, LinearMap.smul_apply, Module.End.mul_apply, up_pow_last_zero,
    map_zero, smul_zero]

private theorem ushift_prev (a : ℝ) (m : ℕ) (hm : 0 < m) (ha : a * a = 1) (ha0 : a ≠ 0) :
    (uShift a m ^ (m-1)) (Pi.single (last m hm) (1 : ℝ)) ≠ 0 := by
  rw [ushift_pow a m _ ha ha0, LinearMap.smul_apply, Module.End.mul_apply, ne_eq, smul_eq_zero]
  push Not
  refine ⟨pow_ne_zero _ (neg_ne_zero.mpr ha0), ?_⟩
  have hi : Function.Injective (jinv a m ^ (m-1)) := by
    simpa only [Module.End.coe_pow] using (jinv_injective a m ha0).iterate (m-1)
  intro h
  exact up_pow_last_nonzero m hm (hi (h.trans (map_zero _).symm))

private theorem ushift_jinv_commute (a : ℝ) (m : ℕ) :
    Commute (uShift a m) (jinv a m) := by
  apply Commute.sub_left (Commute.refl _)
  exact (Commute.one_left _).smul_left _

private theorem ushift_prev_signed (a : ℝ) (m : ℕ) (s : ℝ) (hm : 0 < m)
    (ha : a * a = 1) (ha0 : a ≠ 0) (hs : s ≠ 0) :
    (uShift a m ^ (m-1)) (s • jinv a m (Pi.single (last m hm) 1)) ≠ 0 := by
  rw [map_smul, ne_eq, smul_eq_zero]
  push Not
  refine ⟨hs, ?_⟩
  rw [← Module.End.mul_apply, (ushift_jinv_commute a m).pow_left _ |>.eq, Module.End.mul_apply]
  intro h
  exact ushift_prev a m hm ha ha0 ((jinv_injective a m ha0) (h.trans (map_zero _).symm))

private theorem leftVec_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : leftVec x ≠ 0 := by
  intro h
  exact hx (funext fun i => congrFun h (Sum.inl i))

private theorem signed_chain_basis (a : ℝ) (m : ℕ) (s : ℝ) (hm : 0 < m)
    (ha : a * a = 1) (ha0 : a ≠ 0) (hs : s ≠ 0) :
    ∃ b : Module.Basis (Fin (2*m)) ℝ (Coord m → ℝ),
      (∀ i, b i = (localShift a m s ^ i.val) (rightVec (Pi.single (first m hm) 1))) ∧
      (localShift a m s ^ (2*m)) (rightVec (Pi.single (first m hm) 1)) = 0 := by
  let v := rightVec (Pi.single (first m hm) (1 : ℝ))
  have htop : (localShift a m s ^ (2*m)) v = 0 := by
    rw [Nat.two_mul, right_chain_after, ushift_top a m ha ha0, leftVec_zero]
  have hprev : (localShift a m s ^ (2*m-1)) v ≠ 0 := by
    rw [show 2*m-1 = (m-1)+m by omega, right_chain_after]
    exact leftVec_ne_zero (ushift_prev_signed a m s hm ha ha0 hs)
  let b := basisOfLinearIndependentOfCardEqFinrank'
    (fun i : Fin (2*m) => (localShift a m s ^ i.val) v)
    (independent_chain _ _ _ htop hprev) (by simp [Nat.two_mul])
  exact ⟨b, congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _), htop⟩

private theorem chain_action {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Module.End ℝ E) (v : E) (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (T ^ i.val) v) (hz : (T ^ d) v = 0) (p : ℕ) (i : Fin d) :
    (T ^ p) (b i) = if h : i.val + p < d then b ⟨i.val + p, h⟩ else 0 := by
  rw [hb, ← pow_apply_add, add_comm p]
  split
  · rw [hb]
  · exact pow_kills T (by omega) hz

private theorem chain_ker {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Module.End ℝ E) (v : E) (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (T ^ i.val) v) (hz : (T ^ d) v = 0) (p : ℕ) :
    LinearMap.ker (T ^ p) = Submodule.span ℝ (b '' {i | d ≤ i.val + p}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hcoef (i : Fin d) (hi : i.val + p < d) : b.repr x i = 0 := by
      let j : Fin d := ⟨i.val + p, hi⟩
      have hh := congrArg (fun y => (T ^ p) y) (b.sum_repr x)
      rw [hx] at hh
      have hc := congrArg (fun y => b.repr y j) hh
      simp only [map_sum, map_smul, map_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Finsupp.zero_apply, smul_eq_mul] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa [chain_action T v b hb hz p i, hi, j] using hc
      · intro i' _ hne
        have hji (h : i'.val + p < d) : (⟨i'.val + p,h⟩ : Fin d) ≠ j := by
          intro he
          apply hne
          apply Fin.ext
          have he' : i'.val + p = i.val + p := congrArg Fin.val he
          omega
        rw [chain_action T v b hb hz p i']
        split
        · rename_i hh'
          simp [Finsupp.single_eq_of_ne (fun h => hji hh' h.symm)]
        · simp
      · simp
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val + p < d
    · simp [hcoef i hi]
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i, by simpa using Nat.le_of_not_lt hi, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, hi, rfl⟩
    change (T ^ p) (b i) = 0
    rw [chain_action T v b hb hz]
    exact dif_neg (not_lt_of_ge hi)

private theorem chain_nullity {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Module.End ℝ E) (v : E) (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (T ^ i.val) v) (hz : (T ^ d) v = 0) (p : ℕ) :
    Module.finrank ℝ (LinearMap.ker (T ^ p)) = min p d := by
  classical
  rw [chain_ker T v b hb hz]
  let e : Fin (min p d) ≃ {i : Fin d // d ≤ i.val + p} :=
    { toFun := fun i => ⟨⟨d - min p d + i.val, by have := i.isLt; omega⟩,
        by change d ≤ d - min p d + i.val + p; omega⟩
      invFun := fun i => ⟨i.val.val - (d - min p d), by have := i.val.isLt; omega⟩
      left_inv := fun i => Fin.ext (by change d - min p d + i.val - (d - min p d) = i.val; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by
        change d - min p d + (i.val.val - (d - min p d)) = i.val.val
        have := i.property
        omega)) }
  have he : b '' {i | d ≤ i.val + p} = Set.range (fun i : {i : Fin d // d ≤ i.val + p} => b i.val) := by
    ext x
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.property, h⟩⟩
  have hI : LinearIndependent ℝ (fun i : {i : Fin d // d ≤ i.val + p} => b i.val) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [he, finrank_span_eq_card hI]
  simpa using (Fintype.card_congr e).symm

private theorem chain_range {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Module.End ℝ E) (v : E) (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (T ^ i.val) v) (hz : (T ^ d) v = 0) (p : ℕ) :
    LinearMap.ker (T ^ p) ≤ LinearMap.range (T ^ (d-p)) := by
  rw [chain_ker T v b hb hz, Submodule.span_le]
  rintro x ⟨i, hi, rfl⟩
  have h : d - p ≤ i.val := by change d ≤ i.val + p at hi; omega
  refine ⟨(T ^ (i.val - (d-p))) v, ?_⟩
  rw [← pow_apply_add, Nat.add_sub_of_le h, hb]

private theorem chain_top {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Module.End ℝ E) (v : E) (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (T ^ i.val) v) (hz : (T ^ d) v = 0) (x : E) : (T ^ d) x = 0 := by
  have h := (b.sum_repr x).symm
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [chain_action T v b hb hz]

private theorem chain_split {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (T : Module.End ℝ E) (v : E) (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (T ^ i.val) v) (hd : 0 < d) (x : E) :
    ∃ y, x = b.repr x ⟨0,hd⟩ • v + T y := by
  classical
  refine ⟨∑ i : Fin d, if i.val = 0 then 0 else b.repr x i • (T ^ (i.val-1)) v, ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0,hd⟩ : Fin d))]
  simp only [if_true, map_zero, zero_add]
  conv_lhs => rw [← b.sum_repr x, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0,hd⟩ : Fin d))]
  congr 1
  · congr 1
    rw [hb]
    simp
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    rw [if_neg hi', map_smul, hb]
    have he := pow_apply_add T 1 (i.val - 1) v
    rw [pow_one, show 1 + (i.val - 1) = i.val by omega] at he
    rw [he]

private theorem down_chain_step (m : ℕ) (hm : 0 < m) (p : ℕ) (hp : p < m) :
    (down m ^ p) (Pi.single (first m hm) 1) = Pi.single ⟨p,hp⟩ 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ', Module.End.mul_apply, ih (by omega), down_single_succ, dif_pos hp]

private theorem down_chain_top (m : ℕ) (hm : 0 < m) :
    (down m ^ m) (Pi.single (first m hm) 1) = 0 := by
  have hp : down m ^ m = down m * down m ^ (m-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hp, Module.End.mul_apply, down_chain_step (hp := by omega), down_single_succ]
  exact dif_neg (by change ¬ m - 1 + 1 < m; omega)

private theorem lastDiagonal_zero (m : ℕ) : lastDiagonal (K := ℝ) m 0 = 0 := by
  simp [lastDiagonal]

private theorem shift_right_zero (a : ℝ) (m : ℕ) (x : Fin m → ℝ) :
    localShift a m 0 (rightVec x) = rightVec (down m x) := by
  have hm : (jordan a m).transpose = a • (1 : Matrix (Fin m) (Fin m) ℝ) + (upper m).transpose := by
    rw [jordan_decomp, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  ext (i | i) <;> simp [localShift, signedBlock, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec,
    lastDiagonal_zero, rightVec, down, hm, Matrix.add_mulVec, Matrix.smul_mulVec, add_comm]

private theorem shift_split_zero (a : ℝ) (m : ℕ) (p : ℕ) (x : Coord m → ℝ) :
    (localShift a m 0 ^ p) x =
      Sum.elim ((uShift a m ^ p) (x ∘ Sum.inl)) ((down m ^ p) (x ∘ Sum.inr)) := by
  have h (x : Coord m → ℝ) : x = leftVec (x ∘ Sum.inl) + rightVec (x ∘ Sum.inr) := by
    ext (i | i) <;> simp [leftVec, rightVec]
  have hstep (x : Coord m → ℝ) : localShift a m 0 x =
      Sum.elim (uShift a m (x ∘ Sum.inl)) (down m (x ∘ Sum.inr)) := by
    conv_lhs => rw [h x]
    rw [map_add, shift_leftVec, shift_right_zero]
    ext (i | i) <;> simp [leftVec, rightVec]
  induction p with
  | zero => ext (i | i) <;> rfl
  | succ p ih => simp only [pow_succ', Module.End.mul_apply, ih, hstep]; rfl

private theorem half_chain_bases (a : ℝ) (m : ℕ) (hm : 0 < m)
    (ha : a * a = 1) (ha0 : a ≠ 0) :
    (∃ b : Module.Basis (Fin m) ℝ (Fin m → ℝ),
      (∀ i, b i = (uShift a m ^ i.val) (Pi.single (last m hm) 1)) ∧
      (uShift a m ^ m) (Pi.single (last m hm) 1) = 0) ∧
    (∃ b : Module.Basis (Fin m) ℝ (Fin m → ℝ),
      (∀ i, b i = (down m ^ i.val) (Pi.single (first m hm) 1)) ∧
      (down m ^ m) (Pi.single (first m hm) 1) = 0) := by
  constructor
  · let v : Fin m → ℝ := Pi.single (last m hm) 1
    have hz := ushift_top a m ha ha0 v
    let b := basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin m => (uShift a m ^ i.val) v)
      (independent_chain _ _ _ hz (ushift_prev a m hm ha ha0)) (by simp)
    exact ⟨b, congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _), hz⟩
  · refine ⟨Pi.basisFun ℝ (Fin m), fun i => ?_, down_chain_top m hm⟩
    rw [Pi.basisFun_apply, down_chain_step m hm i.val i.isLt]

private def zero_ker_equiv (a : ℝ) (m p : ℕ) : LinearMap.ker (localShift a m 0 ^ p) ≃ₗ[ℝ]
    LinearMap.ker (uShift a m ^ p) × LinearMap.ker (down m ^ p) := by
  have hker (x : Coord m → ℝ) : x ∈ LinearMap.ker (localShift a m 0 ^ p) ↔
      x ∘ Sum.inl ∈ LinearMap.ker (uShift a m ^ p) ∧
      x ∘ Sum.inr ∈ LinearMap.ker (down m ^ p) := by
    simp only [LinearMap.mem_ker, shift_split_zero]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h₁,h₂⟩
      rw [h₁, h₂]
      ext (i | i) <;> rfl
  exact {
    toFun := fun x => (⟨_, ((hker x).mp x.property).1⟩, ⟨_, ((hker x).mp x.property).2⟩)
    invFun := fun x => ⟨Sum.elim x.1.val x.2.val, (hker _).mpr ⟨x.1.property, x.2.property⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun x => Subtype.ext (funext fun i => by cases i <;> rfl)
    right_inv := fun x => rfl }

private theorem local_nullity (a : ℝ) (m : ℕ) (s : ℝ) (hm : 0 < m)
    (ha : a * a = 1) (ha0 : a ≠ 0) (p : ℕ) :
    Module.finrank ℝ (LinearMap.ker (localShift a m s ^ p)) =
      if s = 0 then 2 * min p m else min p (2*m) := by
  by_cases hs : s = 0
  · subst s
    rw [if_pos rfl, (zero_ker_equiv a m p).finrank_eq, Module.finrank_prod]
    obtain ⟨⟨b,hb,hz⟩, ⟨c,hc,ht⟩⟩ := half_chain_bases a m hm ha ha0
    rw [chain_nullity _ _ b hb hz, chain_nullity _ _ c hc ht, Nat.two_mul]
  · rw [if_neg hs]
    obtain ⟨b,hb,hz⟩ := signed_chain_basis a m s hm ha ha0 hs
    exact chain_nullity _ _ b hb hz p

/-! Evaluation of the kernel form on one symplectic block. -/

private def groupedBilin (H : Type*) [Fintype H] : LinearMap.BilinForm ℝ (H ⊕ H → ℝ) :=
  let e (i : H) : (H ⊕ H → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inl i)
  let f (i : H) : (H ⊕ H → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr i)
  ∑ i : H, ((e i).smulRight (f i) - (f i).smulRight (e i))

private theorem groupedBilin_apply {H : Type*} [Fintype H] (x y : H ⊕ H → ℝ) :
    groupedBilin H x y = groupedOmega x y := by
  simp [groupedBilin, groupedOmega, LinearMap.sum_apply, smul_eq_mul, mul_comm]

private theorem grouped_left_right {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    groupedBilin (Fin m) (leftVec x) (rightVec (Pi.single i 1)) = x i := by
  classical
  rw [groupedBilin_apply, groupedOmega]
  simp only [leftVec, rightVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem shift_pair_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Ω : LinearMap.BilinForm ℝ E) (T : Module.End ℝ E) (a : ℝ) (ha : a * a = 1)
    (hT : ∀ x y, Ω (T x + a • x) (T y + a • y) = Ω x y)
    (x y : E) {p : ℕ} (hy : (T ^ p) y = 0) (i j : ℕ) (hij : p ≤ i + j) :
    Ω ((T ^ i) x) ((T ^ j) y) = 0 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  suffices ∀ d : ℕ, ∀ i j : ℕ, p - j = d → p ≤ i+j → Ω ((T^i) x) ((T^j) y) = 0 by
    exact this (p-j) i j rfl hij
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hd hij
    by_cases h : p ≤ j
    · rw [pow_kills T h hy, map_zero]
    · have hi : 0 < i := by omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hi)
      have h₁ := ih (p-(j+1)) (by omega) i (j+1) rfl (by omega)
      have h₂ := ih (p-(j+1)) (by omega) (i+1) (j+1) rfl (by omega)
      have hz := hT ((T^i) x) ((T^j) y)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ← pow_succ', ← Module.End.mul_apply] at hz
      rw [h₁, h₂, mul_zero, add_zero, zero_add, mul_add, ← mul_assoc a a, ha, one_mul] at hz
      exact (mul_eq_zero.mp (add_eq_right.mp hz)).resolve_left ha0

private theorem form_vanish {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Ω : LinearMap.BilinForm ℝ E) (T : Module.End ℝ E) (a : ℝ) (ha : a*a=1)
    (hT : ∀ x y, Ω (T x + a • x) (T y + a • y) = Ω x y)
    (d k : ℕ) (hk : 0 < k) (hdk : d ≠ 2*k) (htop : ∀ x, (T ^ d) x = 0)
    (hrange : LinearMap.ker (T ^ (2*k)) ≤ LinearMap.range (T ^ (d-2*k)))
    (x : E) (hx : x ∈ LinearMap.ker (T ^ (2*k))) : Ω ((T ^ k) x) ((T ^ (k-1)) x) = 0 := by
  obtain ⟨y, hy⟩ := hrange hx
  rw [← hy, ← pow_apply_add, ← pow_apply_add]
  exact shift_pair_zero Ω T a ha hT y y (htop y) _ _ (by omega)

private theorem zero_top_range (a : ℝ) (m : ℕ) (hm : 0 < m) (ha : a*a=1) (ha0 : a ≠ 0)
    (p : ℕ) :
    (∀ x, (localShift a m 0 ^ m) x = 0) ∧
    LinearMap.ker (localShift a m 0 ^ p) ≤ LinearMap.range (localShift a m 0 ^ (m-p)) := by
  obtain ⟨⟨b,hb,hz⟩, ⟨c,hc,ht⟩⟩ := half_chain_bases a m hm ha ha0
  constructor
  · intro x
    rw [shift_split_zero, chain_top _ _ b hb hz, chain_top _ _ c hc ht]
    ext (i | i) <;> rfl
  · intro x hx
    let xy := zero_ker_equiv a m p ⟨x,hx⟩
    obtain ⟨u, hu⟩ := chain_range _ _ b hb hz p xy.1.property
    obtain ⟨v, hv⟩ := chain_range _ _ c hc ht p xy.2.property
    change (uShift a m ^ (m - p)) u = x ∘ Sum.inl at hu
    change (down m ^ (m - p)) v = x ∘ Sum.inr at hv
    refine ⟨Sum.elim u v, ?_⟩
    rw [shift_split_zero]
    change Sum.elim ((uShift a m ^ (m - p)) u) ((down m ^ (m - p)) v) = x
    rw [hu, hv]
    ext (i | i) <;> rfl

private theorem signed_q_main (a : ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ) (ha : a*a=1)
    (ha0 : a ≠ 0) :
    a * groupedBilin (Fin m)
      ((localShift a m s ^ m) (rightVec (Pi.single (first m hm) 1)))
      ((localShift a m s ^ (m-1)) (rightVec (Pi.single (first m hm) 1))) = s := by
  rw [right_chain_mid, right_chain_step (hp := by omega), grouped_left_right]
  change a * (s * jinv a m (Pi.single (last m hm) 1) (last m hm)) = s
  have hh := last_jinv a m hm ha ha0 (Pi.single (last m hm) (1 : ℝ))
  have hh' : jinv a m (Pi.single (last m hm) 1) (last m hm) = a := by
    simpa [last] using hh
  rw [hh']
  linear_combination s * ha

private theorem signed_q_formula (a : ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : s ≠ 0)
    (ha : a*a=1) (ha0 : a ≠ 0) (hT : ∀ x y, groupedBilin (Fin m)
      (localShift a m s x + a • x) (localShift a m s y + a • y) = groupedBilin (Fin m) x y) :
    ∃ f : (Coord m → ℝ) →ₗ[ℝ] ℝ, ∃ w : Coord m → ℝ,
      f w = 1 ∧ (localShift a m s ^ (2*m)) w = 0 ∧
      ∀ x, a * groupedBilin (Fin m) ((localShift a m s ^ m) x)
        ((localShift a m s ^ (m-1)) x) = s * (f x)^2 := by
  let T := localShift a m s
  let Ω := groupedBilin (Fin m)
  let w := rightVec (Pi.single (first m hm) (1 : ℝ))
  obtain ⟨b,hb,hz⟩ := signed_chain_basis a m s hm ha ha0 hs
  have htop := chain_top T w b hb hz
  let f : (Coord m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (⟨0,by omega⟩ : Fin (2*m))).comp b.equivFun.toLinearMap
  have hfrepr (x : Coord m → ℝ) : f x = b.repr x ⟨0,by omega⟩ := rfl
  have hfw : f w = 1 := by
    rw [hfrepr, ← show b ⟨0,by omega⟩ = w by rw [hb]; simp [w]]
    simp
  refine ⟨f,w,hfw,hz,fun x => ?_⟩
  obtain ⟨y,hy⟩ := chain_split T w b hb (by omega) x
  change x = f x • w + T y at hy
  have h₁ : Ω ((T^m) w) ((T^(m-1+1)) y) = 0 :=
    shift_pair_zero Ω T a ha hT w y (htop y) _ _ (by omega)
  have h₂ : Ω ((T^(m+1)) y) ((T^(m-1)) w) = 0 :=
    shift_pair_zero Ω T a ha hT y w hz _ _ (by omega)
  have h₃ : Ω ((T^(m+1)) y) ((T^(m-1+1)) y) = 0 :=
    shift_pair_zero Ω T a ha hT y y (htop y) _ _ (by omega)
  have hmain := signed_q_main a m hm s ha ha0
  change a * Ω ((T^m) x) ((T^(m-1)) x) = _
  conv_lhs => rw [hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ← Module.End.mul_apply, ← pow_succ, h₁, h₂, h₃, mul_zero, add_zero]
  change a * Ω ((T^m) w) ((T^(m-1)) w) = s at hmain
  linear_combination (f x)^2 * hmain

private def formMat (H : Type*) [DecidableEq H] : Matrix (H ⊕ H) (H ⊕ H) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

private theorem grouped_eq_dot {H : Type*} [Fintype H] [DecidableEq H] (x y : H ⊕ H → ℝ) :
    groupedBilin H x y = x ⬝ᵥ (formMat H).mulVec y := by
  rw [groupedBilin_apply, groupedOmega, formMat, Matrix.fromBlocks_mulVec, dotProduct,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.neg_mulVec]
  ring

private theorem local_symplectic (a : ℝ) (m : ℕ) (s : ℝ) (ha0 : a ≠ 0)
    (x y : Coord m → ℝ) : groupedBilin (Fin m) (localShift a m s x + a • x)
      (localShift a m s y + a • y) = groupedBilin (Fin m) x y := by
  let J := jordan a m
  let D := lastDiagonal m s
  let M := signedBlock a m s
  have h (x : Coord m → ℝ) : localShift a m s x + a • x = M.mulVec x := by
    simp [localShift, Matrix.toLin'_apply, M]
  have hJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ (jordan_det_unit a m ha0)
  have hJ' : (J⁻¹).transpose * J.transpose = 1 := by
    rw [← Matrix.transpose_mul, hJ, Matrix.transpose_one]
  have hD : D.transpose = D := by simp [D, lastDiagonal]
  have hJD : J * (J⁻¹ * D) = D := by rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have he : M.transpose * formMat (Fin m) * M = formMat (Fin m) := by
    change (Matrix.fromBlocks J⁻¹ (J⁻¹ * D) 0 J.transpose).transpose * formMat (Fin m) *
      (Matrix.fromBlocks J⁻¹ (J⁻¹ * D) 0 J.transpose) = _
    simp [formMat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_mul, hD, hJ, hJ', hJD, Matrix.mul_assoc]
  rw [h, h, grouped_eq_dot, grouped_eq_dot, ← Matrix.vecMul_transpose M, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, he]

private theorem local_q (a : ℝ) (m : ℕ) (s : ℤ) (hm : 0 < m)
    (hsodd : s = 0 → Odd m) (ha : a*a=1) (ha0 : a ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∃ f : (Coord m → ℝ) →ₗ[ℝ] ℝ, ∃ w : Coord m → ℝ,
      w ∈ LinearMap.ker (localShift a m (s : ℝ) ^ (2*k)) ∧
      (m = k ∧ s ≠ 0 → f w = 1) ∧
      ∀ x ∈ LinearMap.ker (localShift a m (s : ℝ) ^ (2*k)),
        a * groupedBilin (Fin m) ((localShift a m (s : ℝ) ^ k) x)
          ((localShift a m (s : ℝ) ^ (k-1)) x) =
          (if m = k then (s : ℝ) else 0) * (f x)^2 := by
  have hT := local_symplectic a m (s : ℝ) ha0
  by_cases hs : s = 0
  · have hd : m ≠ 2*k := by obtain ⟨j,h⟩ := hsodd hs; omega
    subst s
    push_cast at hT ⊢
    obtain ⟨htop, hrange⟩ := zero_top_range a m hm ha ha0 (2*k)
    refine ⟨0,0,Submodule.zero_mem _, by simp, fun x hx => ?_⟩
    rw [form_vanish _ _ _ ha hT m k hk hd htop hrange x hx]
    simp
  · have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    by_cases hm' : m = k
    · subst k
      obtain ⟨f,w,hfw,hw,hxf⟩ := signed_q_formula a m hm (s : ℝ) hsr ha ha0 hT
      exact ⟨f,w,LinearMap.mem_ker.mpr hw,fun _ => hfw, fun x _ => by simpa using hxf x⟩
    · obtain ⟨b,hb,hz⟩ := signed_chain_basis a m (s : ℝ) hm ha ha0 hsr
      refine ⟨0,0,Submodule.zero_mem _, by simp [hm'], fun x hx => ?_⟩
      rw [form_vanish _ _ _ ha hT (2*m) k hk (by omega) (chain_top _ _ b hb hz)
        (chain_range _ _ b hb hz _) x hx]
      simp [hm']

/-! Coordinate decomposition for symplectic block sums. -/

private def blockVec {L : ℕ} {r : Fin L → ℕ} (x : SymplecticSumIndex r → ℝ)
    (j : Fin L) : Coord (r j) → ℝ :=
  Sum.elim (fun i => x (Sum.inl ⟨j,i⟩)) (fun i => x (Sum.inr ⟨j,i⟩))

private def fromBlockVec {L : ℕ} {r : Fin L → ℕ} (x : (j : Fin L) → Coord (r j) → ℝ) :
    SymplecticSumIndex r → ℝ :=
  Sum.elim (fun i => x i.1 (Sum.inl i.2)) (fun i => x i.1 (Sum.inr i.2))

@[simp] private theorem blockVec_from {L : ℕ} {r : Fin L → ℕ}
    (x : (j : Fin L) → Coord (r j) → ℝ) (j : Fin L) : blockVec (fromBlockVec x) j = x j := by
  ext (i | i) <;> rfl

@[simp] private theorem fromBlockVec_to {L : ℕ} {r : Fin L → ℕ} (x : SymplecticSumIndex r → ℝ) :
    fromBlockVec (blockVec x) = x := by
  ext (i | i) <;> rfl

private theorem grouped_block_sum {L : ℕ} {r : Fin L → ℕ} (x y : SymplecticSumIndex r → ℝ) :
    groupedBilin (HalfIndex r) x y = ∑ j, groupedBilin (Fin (r j)) (blockVec x j) (blockVec y j) := by
  simp only [groupedBilin_apply, groupedOmega, Fintype.sum_sigma, blockVec, Sum.elim_inl, Sum.elim_inr]

private theorem sector_action {L : ℕ} {r : Fin L → ℕ} {M : (j : Fin L) → GroupedRealMatrix (r j)}
    (a b : Bool) (x : HalfIndex r → ℝ) (j : Fin L) (i : Fin (r j)) :
    Matrix.mulVec (sumSector r M a b) x ⟨j,i⟩ =
      ∑ k : Fin (r j), M j (if a then Sum.inr i else Sum.inl i)
        (if b then Sum.inr k else Sum.inl k) * x ⟨j,k⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, sumSector]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [hne.symm]
  · simp

private theorem block_action {L : ℕ} {r : Fin L → ℕ} (M : (j : Fin L) → GroupedRealMatrix (r j))
    (x : SymplecticSumIndex r → ℝ) (j : Fin L) :
    blockVec ((symplecticBlockSum r M).mulVec x) j = (M j).mulVec (blockVec x j) := by
  have he (p q : Bool) (i : Fin (r j)) :
      Matrix.mulVec (sumSector r M p q) (fun k => x (if q then Sum.inr k else Sum.inl k)) ⟨j,i⟩ =
        ∑ k : Fin (r j), M j (if p then Sum.inr i else Sum.inl i)
          (if q then Sum.inr k else Sum.inl k) * x (if q then Sum.inr ⟨j,k⟩ else Sum.inl ⟨j,k⟩) :=
    sector_action p q _ j i
  ext (i | i)
  · have h := congrArg₂ (· + ·) (he false false i) (he false true i)
    simp only [blockVec, Sum.elim_inl, symplecticBlockSum, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inr] at h ⊢
    exact h
  · have h := congrArg₂ (· + ·) (he true false i) (he true true i)
    simp only [blockVec, Sum.elim_inr, symplecticBlockSum, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl] at h ⊢
    exact h

private def fullShift {L : ℕ} (r : Fin L → ℕ) (s : Fin L → ℤ) (a : ℝ) :
    Module.End ℝ (SymplecticSumIndex r → ℝ) :=
  Matrix.toLin' (symplecticBlockSum r fun j => signedBlock a (r j) (s j : ℝ)) - a • 1

private theorem block_shift {L : ℕ} {r : Fin L → ℕ} (s : Fin L → ℤ) (a : ℝ)
    (x : SymplecticSumIndex r → ℝ) (j : Fin L) :
    blockVec (fullShift r s a x) j = localShift a (r j) (s j : ℝ) (blockVec x j) := by
  have h := block_action (fun j => signedBlock a (r j) (s j : ℝ)) x j
  ext (i | i)
  · simpa only [fullShift, localShift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Matrix.toLin'_apply, blockVec, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply] using
      congrArg (fun z : Coord (r j) → ℝ => z (Sum.inl i) - a • x (Sum.inl ⟨j,i⟩)) h
  · simpa only [fullShift, localShift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Matrix.toLin'_apply, blockVec, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply] using
      congrArg (fun z : Coord (r j) → ℝ => z (Sum.inr i) - a • x (Sum.inr ⟨j,i⟩)) h

private theorem block_shift_pow {L : ℕ} {r : Fin L → ℕ} (s : Fin L → ℤ) (a : ℝ) (p : ℕ)
    (x : SymplecticSumIndex r → ℝ) (j : Fin L) :
    blockVec ((fullShift r s a ^ p) x) j =
      (localShift a (r j) (s j : ℝ) ^ p) (blockVec x j) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ', Module.End.mul_apply, block_shift, ih, pow_succ', Module.End.mul_apply]

private theorem block_ker_iff {L : ℕ} {r : Fin L → ℕ} (s : Fin L → ℤ) (a : ℝ) (p : ℕ)
    (x : SymplecticSumIndex r → ℝ) : x ∈ LinearMap.ker (fullShift r s a ^ p) ↔
      ∀ j, blockVec x j ∈ LinearMap.ker (localShift a (r j) (s j : ℝ) ^ p) := by
  simp only [LinearMap.mem_ker, ← block_shift_pow]
  constructor
  · intro h j
    rw [h]
    ext (i | i) <;> rfl
  · intro h
    rw [← fromBlockVec_to ((fullShift r s a ^ p) x)]
    simp [h, fromBlockVec]
    rfl

private def block_ker_equiv {L : ℕ} {r : Fin L → ℕ} (s : Fin L → ℤ) (a : ℝ) (p : ℕ) :
    LinearMap.ker (fullShift r s a ^ p) ≃ₗ[ℝ]
      (j : Fin L) → LinearMap.ker (localShift a (r j) (s j : ℝ) ^ p) where
  toFun x j := ⟨_, (block_ker_iff s a p x).mp x.property j⟩
  invFun x := ⟨fromBlockVec fun j => (x j).val,
    (block_ker_iff s a p _).mpr (fun j => by simp)⟩
  map_add' _ _ := by ext j (i | i) <;> rfl
  map_smul' _ _ := by ext j (i | i) <;> rfl
  left_inv x := Subtype.ext (fromBlockVec_to x.val)
  right_inv x := funext fun j => Subtype.ext (blockVec_from (fun i => (x i).val) j)

private theorem full_nullity {L : ℕ} (r : Fin L → ℕ) (s : Fin L → ℤ) (a : ℝ)
    (hr : ∀ j, 0 < r j) (ha : a*a=1) (ha0 : a ≠ 0) (p : ℕ) :
    Module.finrank ℝ (LinearMap.ker (fullShift r s a ^ p)) = blockNullity r s p := by
  rw [(block_ker_equiv s a p).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [local_nullity a (r j) (s j : ℝ) (hr j) ha ha0 p]
  simp

/-! Inertia of the diagonal quadratic expression. -/

private theorem diagonal_index {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ E) (q : E → ℝ) (c : ι → ℝ) (F : W →ₗ[ℝ] (ι → ℝ))
    (hq : ∀ x : W, q x.val = ∑ i, c i * (F x i)^2)
    (hw : ∀ i, 0 < c i → ∃ w : W, F w = Pi.single i 1) :
    definiteIndex ℝ W q = (Finset.univ.filter fun i => 0 < c i).card := by
  classical
  let I := {i : ι // 0 < c i}
  let P : W →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (LinearMap.proj i.val).comp F
  have hP (x : W) (i : I) : P x i = F x i.val := rfl
  have hcard : Module.finrank ℝ (I → ℝ) = (Finset.univ.filter fun i => 0 < c i).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have hbound (x : W) (hx : P x = 0) : q x.val ≤ 0 := by
    rw [hq]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < c i
    · have h : F x i = 0 := congrFun hx (⟨i,hi⟩ : I)
      simp [h]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  unfold definiteIndex
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    obtain ⟨U,hU,hu,hpos⟩ := (Finset.mem_filter.mp hd).2
    let PU := P.comp (Submodule.inclusion hU)
    have hi : Function.Injective PU := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have hx' : x.val ≠ 0 := fun hz => hne (Subtype.ext hz)
      exact (not_lt_of_ge (hbound (Submodule.inclusion hU x) hx)) (hpos x.val x.property hx')
    simpa only [id_eq, hu, hcard] using LinearMap.finrank_le_finrank_of_injective hi
  · choose w hw' using fun i : I => hw i.val i.property
    let G : (I → ℝ) →ₗ[ℝ] W := ∑ i : I, (LinearMap.proj i).smulRight (w i)
    have hG (z : I → ℝ) (j : ι) : F (G z) j = if hj : 0 < c j then z ⟨j,hj⟩ else 0 := by
      simp only [G, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw']
      split
      · rename_i hj
        rw [Finset.sum_eq_single (⟨j,hj⟩ : I)]
        · simp
        · intro i _ hi
          have he : j ≠ i.val := fun h => hi (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne he]
        · simp
      · rename_i hj
        apply Finset.sum_eq_zero
        intro i _
        have hi : j ≠ i.val := fun h => hj (h ▸ i.property)
        simp [Pi.single_eq_of_ne hi]
    let G' := W.subtype.comp G
    have hPG (z : I → ℝ) : P (G z) = z := by
      ext i
      rw [hP, hG, dif_pos i.property]
    have hiG : Function.Injective G' := by
      intro x y h
      have he : G x = G y := Subtype.ext h
      rw [← hPG x, ← hPG y, he]
    have hd := (LinearEquiv.ofInjective G' hiG).finrank_eq
    rw [hcard] at hd
    apply Finset.le_sup (f := id)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd.trans_le (Submodule.finrank_le _))),
      LinearMap.range G', ?_, hd.symm, ?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (G z).property
    · rintro _ ⟨z,rfl⟩ hne
      change 0 < q (G z).val
      rw [hq]
      have hnz : z ≠ 0 := by
        intro h
        apply hne
        rw [h, map_zero]
      have hex : ∃ i : I, z i ≠ 0 := by
        by_contra! h
        exact hnz (funext h)
      obtain ⟨i, hiz⟩ := hex
      apply Finset.sum_pos'
      · intro j _
        rw [hG]
        split
        · exact mul_nonneg (le_of_lt ‹0 < c j›) (sq_nonneg _)
        · simp
      · refine ⟨i.val, Finset.mem_univ _, ?_⟩
        rw [hG, dif_pos i.property]
        exact mul_pos i.property (sq_pos_of_ne_zero hiz)

/-! Transport of kernels and forms along the given symplectic basis. -/

private def basisEmbed {n : ℕ} {W : Submodule ℝ (RVec n)} {H : Type*} [Finite H]
    (b : Module.Basis (H ⊕ H) ℝ W) : (H ⊕ H → ℝ) →ₗ[ℝ] RVec n :=
  W.subtype.comp b.equivFun.symm.toLinearMap

private theorem basisEmbed_injective {n : ℕ} {W : Submodule ℝ (RVec n)} {H : Type*} [Finite H]
    (b : Module.Basis (H ⊕ H) ℝ W) : Function.Injective (basisEmbed b) :=
  Subtype.val_injective.comp b.equivFun.symm.injective

private theorem basisEmbed_single {n : ℕ} {W : Submodule ℝ (RVec n)} {H : Type*}
    [Fintype H] [DecidableEq H] (b : Module.Basis (H ⊕ H) ℝ W) (i : H ⊕ H) :
    basisEmbed b (Pi.single i 1) = (b i).val := by
  classical
  change (b.equivFun.symm (Pi.single i 1)).val = _
  congr 1
  rw [b.equivFun_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem basisEmbed_preserves_form {n : ℕ} {W : Submodule ℝ (RVec n)} {H : Type*}
    [Fintype H] [DecidableEq H] (b : Module.Basis (H ⊕ H) ℝ W)
    (h : ∀ i j, omegaR (b i).val (b j).val = groupedOmega (Pi.single i 1) (Pi.single j 1))
    (x y : H ⊕ H → ℝ) : omegaR (basisEmbed b x) (basisEmbed b y) = groupedOmega x y := by
  let Ω := groupedBilin (Fin n)
  let Ψ := groupedBilin H
  let e := basisEmbed b
  have he : Ω.comp e e = Ψ := by
    apply (Pi.basisFun ℝ (H ⊕ H)).ext
    intro i
    apply (Pi.basisFun ℝ (H ⊕ H)).ext
    intro j
    simp only [LinearMap.BilinForm.comp, LinearMap.compl₁₂_apply, Pi.basisFun_apply, Ω, Ψ, e,
      groupedBilin_apply, basisEmbed_single]
    exact h i j
  change groupedOmega (e x) (e y) = groupedOmega x y
  calc
    groupedOmega (e x) (e y) = (Ω.comp e e) x y := (groupedBilin_apply _ _).symm
    _ = groupedOmega x y := by rw [he]; exact groupedBilin_apply _ _

private theorem basisEmbed_intertwines {n : ℕ} {W : Submodule ℝ (RVec n)} {H : Type*}
    [Fintype H] [DecidableEq H] (A : GroupedRealMatrix n) (M : Matrix (H ⊕ H) (H ⊕ H) ℝ)
    (b : Module.Basis (H ⊕ H) ℝ W)
    (h : ∀ j, A.mulVec (b j).val = ∑ i, M i j • (b i).val) (a : ℝ) (p : ℕ)
    (x : H ⊕ H → ℝ) :
    (realShift A a ^ p) (basisEmbed b x) = basisEmbed b (((Matrix.toLin' M - a • 1) ^ p) x) := by
  let e := basisEmbed b
  have he : (Matrix.toLin' A).comp e = e.comp (Matrix.toLin' M) := by
    apply (Pi.basisFun ℝ (H ⊕ H)).ext
    intro j
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Pi.basisFun_apply, e, basisEmbed_single]
    rw [h, Matrix.mulVec_single_one]
    change _ = (b.equivFun.symm (M.col j)).val
    rw [b.equivFun_symm_apply]
    simp [Matrix.col_apply]
  have hs (x : H ⊕ H → ℝ) : realShift A a (e x) = e ((Matrix.toLin' M - a • 1) x) := by
    simpa only [realShift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, LinearMap.comp_apply] using congrArg (fun v : RVec n => v - a • e x)
        (congrArg (fun f : (H ⊕ H → ℝ) →ₗ[ℝ] RVec n => f x) he)
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ', Module.End.mul_apply, ih, hs, pow_succ', Module.End.mul_apply]

private def primaryKerEquiv {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (A : GroupedRealMatrix n) (a : ℝ) (ha : a = 1 ∨ a = -1)
    (M : Matrix (H ⊕ H) (H ⊕ H) ℝ) (p : ℕ)
    (b : Module.Basis (H ⊕ H) ℝ (primaryReal A (a : ℂ)))
    (h : ∀ j, A.mulVec (b j).val = ∑ i, M i j • (b i).val) :
    LinearMap.ker ((Matrix.toLin' M - a • 1) ^ p) ≃ₗ[ℝ] LinearMap.ker (realShift A a ^ p) := by
  have he := basisEmbed_intertwines A M b h a p
  let V := LinearMap.ker ((Matrix.toLin' M - a • 1) ^ p)
  let W := LinearMap.ker (realShift A a ^ p)
  let F : V →ₗ[ℝ] W := ((basisEmbed b).domRestrict V).codRestrict W (fun x => by
    change (realShift A a ^ p) (basisEmbed b x.val) = 0
    rw [he, LinearMap.mem_ker.mp x.property, map_zero])
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · intro x y heq
    have h' := congrArg (fun x : W => x.val) heq
    change basisEmbed b x.val = basisEmbed b y.val at h'
    exact Subtype.ext (basisEmbed_injective b h')
  · intro x
    let y : primaryReal A (a : ℂ) := ⟨x.val, ker_le_primary A a ha p x.property⟩
    let z := b.equivFun y
    have hz : basisEmbed b z = x.val := by
      change (b.equivFun.symm (b.equivFun y)).val = _
      rw [b.equivFun.symm_apply_apply]
    have hV : z ∈ V := by
      change ((Matrix.toLin' M - a • 1) ^ p) z = 0
      apply basisEmbed_injective b
      rw [← he, hz, LinearMap.mem_ker.mp x.property, map_zero]
    exact ⟨⟨z,hV⟩, Subtype.ext hz⟩

private theorem primaryKerEquiv_apply {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (A : GroupedRealMatrix n) (a : ℝ) (ha : a = 1 ∨ a = -1)
    (M : Matrix (H ⊕ H) (H ⊕ H) ℝ) (p : ℕ)
    (b : Module.Basis (H ⊕ H) ℝ (primaryReal A (a : ℂ)))
    (h : ∀ j, A.mulVec (b j).val = ∑ i, M i j • (b i).val)
    (x : LinearMap.ker ((Matrix.toLin' M - a • 1) ^ p)) :
    (primaryKerEquiv A a ha M p b h x).val = basisEmbed b x.val := rfl

private theorem normal_nullity {n L : ℕ} (A : GroupedRealMatrix n) (a : ℝ) (ha : a = 1 ∨ a = -1)
    (r : Fin L → ℕ) (s : Fin L → ℤ) (hNF : RealNormal A a r s) (p : ℕ) :
    kernelDim A (a : ℂ) p = blockNullity r s p := by
  obtain ⟨hr,b,_,hb⟩ := hNF
  have ha2 : a*a=1 := by rcases ha with rfl | rfl <;> norm_num
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha2
  let M := symplecticBlockSum r fun j => signedBlock a (r j) (s j : ℝ)
  rw [complex_nullity, ← (primaryKerEquiv A a ha M p b hb).finrank_eq]
  exact full_nullity r s a (fun j => (hr j).1) ha2 ha0 p

private theorem normal_signCounts {n L : ℕ} (A : GroupedRealMatrix n) (a : ℝ)
    (ha : a = 1 ∨ a = -1) (r : Fin L → ℕ) (s : Fin L → ℤ) (hNF : RealNormal A a r s) :
    RealSignCounts A a r s := by
  classical
  intro k hk
  obtain ⟨hr,b,hω,hb⟩ := hNF
  have ha2 : a*a=1 := by rcases ha with rfl | rfl <;> norm_num
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha2
  let W := LinearMap.ker (realShift A a ^ (2*k))
  let M := symplecticBlockSum r fun j => signedBlock a (r j) (s j : ℝ)
  let e := (block_ker_equiv s a (2*k)).symm.trans (primaryKerEquiv A a ha M (2*k) b hb)
  let V (j : Fin L) := LinearMap.ker (localShift a (r j) (s j : ℝ) ^ (2*k))
  have e_apply (x : (j : Fin L) → V j) : (e x).val = basisEmbed b (fromBlockVec fun j => (x j).val) := rfl
  choose f w hw hfw hf using fun j => local_q a (r j) (s j) (hr j).1 (hr j).2.2 ha2 ha0 k hk
  let F : W →ₗ[ℝ] (Fin L → ℝ) := (LinearMap.pi fun j => ((f j).domRestrict (V j)).comp (LinearMap.proj j)).comp e.symm.toLinearMap
  let c (j : Fin L) : ℝ := if r j = k then (s j : ℝ) else 0
  have hF (x : W) (j : Fin L) : F x j = f j ((e.symm x j).val) := rfl
  have hq (x : W) : realQ A a k x.val x.val = ∑ j, c j * (F x j)^2 := by
    let y : (j : Fin L) → V j := e.symm x
    have he : x = e y := (e.apply_symm_apply x).symm
    let z := fromBlockVec fun j => (y j).val
    have hz : x.val = basisEmbed b z := congrArg (fun x : W => x.val) he |>.trans (e_apply y)
    have hpow (p : ℕ) : (realShift A a ^ p) x.val = basisEmbed b ((fullShift r s a ^ p) z) := by
      rw [hz, basisEmbed_intertwines A M b hb]
      rfl
    rw [realQ, hpow k, hpow (k-1), basisEmbed_preserves_form b hω, ← groupedBilin_apply,
      grouped_block_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [block_shift_pow, block_shift_pow]
    change a * groupedBilin (Fin (r j))
      ((localShift a (r j) (s j : ℝ) ^ k) (blockVec (fromBlockVec _) j))
      ((localShift a (r j) (s j : ℝ) ^ (k-1)) (blockVec (fromBlockVec _) j)) = _
    rw [blockVec_from, hf j _ (y j).property, hF]
  have hsingle (i : Fin L) (hi : r i = k ∧ s i ≠ 0) : ∃ x : W, F x = Pi.single i 1 := by
    let y : (j : Fin L) → V j := Pi.single i ⟨w i, hw i⟩
    refine ⟨e y, ?_⟩
    ext j
    rw [hF, e.symm_apply_apply]
    by_cases hj : j = i
    · subst j
      simpa [y] using hfw i hi
    · simp [y, Pi.single_eq_of_ne hj]
  have hcpos (j : Fin L) : 0 < c j ↔ r j = k ∧ s j = 1 := by
    obtain ⟨_,hz,_⟩ := hr j
    by_cases h : r j = k
    · rcases hz with z | z | z <;> simp [c, h, z]
    · simp [c, h]
  have hcneg (j : Fin L) : 0 < -c j ↔ r j = k ∧ s j = -1 := by
    obtain ⟨_,hz,_⟩ := hr j
    by_cases h : r j = k
    · rcases hz with z | z | z <;> simp [c, h, z]
    · simp [c, h]
  have hp := diagonal_index W (fun x => realQ A a k x x) c F hq
    (fun j hj => hsingle j ⟨(hcpos j |>.mp hj).1, by rw [(hcpos j |>.mp hj).2]; decide⟩)
  have hn := diagonal_index W (fun x => -realQ A a k x x) (fun j => -c j) F
    (fun x => by rw [hq, ← Finset.sum_neg_distrib]; simp only [neg_mul])
    (fun j hj => hsingle j ⟨(hcneg j |>.mp hj).1, by rw [(hcneg j |>.mp hj).2]; decide⟩)
  exact ⟨by simpa only [realInertia, hcpos] using hp, by simpa only [realInertia, hcneg] using hn⟩

private theorem empty_count {L : ℕ} {p : Fin L → Prop} [DecidablePred p] (h : ∀ j, ¬ p j) :
    (Finset.univ.filter p).card = 0 := by
  rw [Finset.card_eq_zero]
  ext j
  simp [h]

end QAlgorithms.Papers.Independent.Intake100.P39

open QAlgorithms.Papers.Independent.Intake100.P39
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
open QAlgorithms.Papers.Independent.Gap50repair.P01 (GroupedRealMatrix)

/-- At a fixed real eigenvalue ±1, the kernel dimensions and the rank and signature
of the kernel forms determine the signed summands up to permutation. -/
theorem solution {n N L K : ℕ} (A : GroupedRealMatrix n) (B : GroupedRealMatrix N)
    (_hA : IsSymplectic A) (_hB : IsSymplectic B) (a : ℝ) (ha : a = 1 ∨ a = -1)
    (r : Fin L → ℕ) (s : Fin L → ℤ) (t : Fin K → ℕ) (u : Fin K → ℤ)
    (hNF : RealNormal A a r s) (hNG : RealNormal B a t u) (hdata : SameRealData A B a) :
    SameBlocks r s t u := by
  classical
  have hker (p : ℕ) : blockNullity r s p = blockNullity t u p := by
    by_cases hp : 1 ≤ p
    · rw [← normal_nullity A a ha r s hNF, ← normal_nullity B a ha t u hNG]
      exact hdata.1 p hp
    · have hz : p = 0 := by omega
      subst p
      simp [blockNullity]
  apply signedFiberEquiv
  intro p ε
  have hzero (p : ℕ) (h : Odd p) := blockNullity_secondDifference r s p h
  have hzero' (p : ℕ) (h : Odd p) := blockNullity_secondDifference t u p h
  by_cases hε : ε = 0
  · subst ε
    by_cases hp : Odd p
    · have h₁ := hzero p hp
      have h₂ := hzero' p hp
      rw [hker, hker, hker] at h₁
      omega
    · rw [empty_count (fun j ⟨he,hs⟩ => hp (he ▸ (hNF.1 j).2.2 hs)),
        empty_count (fun j ⟨he,hs⟩ => hp (he ▸ (hNG.1 j).2.2 hs))]
  · by_cases hp : 1 ≤ p
    · have hn := normal_signCounts A a ha r s hNF p hp
      have hm := normal_signCounts B a ha t u hNG p hp
      have he := inertia_inj (hdata.2 p hp)
      by_cases hpos : ε = 1
      · subst ε
        rw [← hn.1, ← hm.1, he]
      · by_cases hneg : ε = -1
        · subst ε
          rw [← hn.2, ← hm.2, he]
        · have hx {m : ℕ} {x : Fin m → ℤ} (h : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = -1) (j : Fin m) :
              x j ≠ ε := by
            intro he
            rcases h j with h | h | h <;> exact (by omega : False)
          rw [empty_count (fun j h => hx (fun j => (hNF.1 j).2.1) j h.2),
            empty_count (fun j h => hx (fun j => (hNG.1 j).2.1) j h.2)]
    · rw [empty_count (fun j h => by have := (hNF.1 j).1; omega),
        empty_count (fun j h => by have := (hNG.1 j).1; omega)]

end
