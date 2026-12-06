-- Prove2me | Definitions.hex_e0.hex_f3.Def_WeilConjectures_TraceFormula_GaussianEliminationComplex
-- name    : WeilConjectures_TraceFormula_GaussianEliminationComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:49:18.199441+00:00
-- url     : https://prove2.me/theorems/e0f31255-094f-5ff3-aec9-993805f6aa85
-- title:
--   Gaussian elimination of an invertible entry of a differential: a smaller matrix complex homotopy equivalent to the original
-- statement:
--   Let $C$ be a matrix complex over a commutative ring $R$ (as in `MatrixComplex`), $i$ a degree, $a$ a cell of degree $i+1$ and $b$ a cell of degree $i$ such that the entry $u=d^i(a,b)$ is invertible, with inverse $v$.
--   - Remove the cell $b$ in degree $i$ and the cell $a$ in degree $i+1$ (the kept cells in degree $j$ form `Ix a b j`). The new differential is the **Schur complement** $d'^i=d^i-d^i(\cdot,b)\,v\,d^i(a,\cdot)$ in degree $i$, and the restriction of $d^j$ in the other degrees; it squares to zero.
--   - The projection $f:C\to C'$ (corrected in degree $i+1$ by $f(\cdot,a)=-d^i(\cdot,b)v$) and the inclusion $g:C'\to C$ (corrected in degree $i$ by $g(b,\cdot)=-v\,d^i(a,\cdot)$) are maps of complexes with $fg=1$ and $gf=1-(dh+hd)$, where $h$ is $v$ at $(b,a)$ in degree $i$ and zero elsewhere.
--   - Reindexing the kept cells by $\{0,\dots,n-1\}$ gives a matrix complex `elimCx` and a homotopy equivalence `elimHEquiv` $C'\simeq C$; the total rank drops by $2$.
--
--   Repeating this elimination over a local ring produces minimal complexes (differentials vanishing modulo the maximal ideal), as in `MinimalModelRectification`.
--
--   **Formalization Note.** The decidability instance of the predicate `keep` is named `decidablePred_keep`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra (Gaussian elimination in complexes of free modules), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gaussian elimination of an invertible entry of a differential: a smaller matrix complex homotopy equivalent to the original -/

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.TraceFormula

universe u

namespace Elim

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r) {i : ℕ}
  (a : Fin (r (i + 1))) (b : Fin (r i)) (v : R)

/-- The cell `x` of degree `j` is kept: it is neither `b` in degree `i` nor `a` in degree `i + 1`. -/
def keep (j : ℕ) (x : Fin (r j)) : Prop :=
  ¬ (j = i ∧ x.val = b.val) ∧ ¬ (j = i + 1 ∧ x.val = a.val)

instance decidablePred_keep (j : ℕ) : DecidablePred (keep a b j) := fun _ ↦ by unfold keep; infer_instance

/-- The kept cells of degree `j`. -/
abbrev Ix (j : ℕ) : Type := {x : Fin (r j) // keep a b j x}

variable {a b}

lemma keep_self {x : Fin (r i)} : keep a b i x ↔ x ≠ b := by
  simp [keep, Fin.ext_iff]

lemma keep_succ {x : Fin (r (i + 1))} : keep a b (i + 1) x ↔ x ≠ a := by
  simp [keep, Fin.ext_iff]

lemma keep_of {j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) (x : Fin (r j)) : keep a b j x := by
  simp [keep, h1, h2]

lemma sum_Ix {M : Type*} [AddCommMonoid M] (j : ℕ) (G : Ix a b j → M) :
    ∑ y, G y = ∑ y : Fin (r j), if h : keep a b j y then G ⟨y, h⟩ else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (keep a b j)
    (fun y ↦ if h : keep a b j y then G ⟨y, h⟩ else 0)]
  have h2 : ∑ y : {y // ¬ keep a b j y}, (if h : keep a b j y.1 then G ⟨y.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ dif_neg y.2
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [dif_pos y.2]

lemma sum_restrict {m n : Type*} {j : ℕ} (A : Matrix m (Fin (r j)) R)
    (B : Matrix (Fin (r j)) n R) (x : m) (z : n) :
    ∑ y : Ix a b j, A x y.1 * B y.1 z = ∑ y, if keep a b j y then A x y * B y z else 0 := by
  rw [sum_Ix]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl

lemma sum_ite_eq_zero {n : ℕ} (c : Fin n) (F : Fin n → R) :
    ∑ y, (if y = c then 0 else F y) = ∑ y, F y - F c := by
  calc ∑ y, (if y = c then 0 else F y) = ∑ y, (F y - if y = c then F y else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    _ = ∑ y, F y - F c := by rw [Finset.sum_sub_distrib]; simp

variable (a b)

/-- The Schur correction `d(·, b) v d(a, ·)` in degree `i`, zero in other degrees. -/
def corr (j : ℕ) (x : Fin (r (j + 1))) (y : Fin (r j)) : R :=
  if h : j = i then
    C.d j x ⟨b.val, by rw [h]; exact b.isLt⟩ * v * C.d j ⟨a.val, by rw [h]; exact a.isLt⟩ y
  else 0

/-- The correction of the projection in degree `i + 1`: `d(·, b) v` in column `a`. -/
def fcorr (j : ℕ) (x y : Fin (r j)) : R :=
  if h : j = i + 1 then
    (if y.val = a.val then C.d i ⟨x.val, by rw [← h]; exact x.isLt⟩ b * v else 0)
  else 0

/-- The correction of the inclusion in degree `i`: `v d(a, ·)` in row `b`. -/
def gcorr (j : ℕ) (x y : Fin (r j)) : R :=
  if h : j = i then
    (if x.val = b.val then v * C.d i a ⟨y.val, by rw [← h]; exact y.isLt⟩ else 0)
  else 0

/-- The differential `d - corr` before removing cells. -/
def Dfull (j : ℕ) : Matrix (Fin (r (j + 1))) (Fin (r j)) R :=
  fun x y ↦ C.d j x y - corr C a b v j x y

/-- The projection `1 - fcorr` before removing cells. -/
def Ffull (j : ℕ) : Matrix (Fin (r j)) (Fin (r j)) R :=
  fun x y ↦ (if x = y then 1 else 0) - fcorr C a b v j x y

/-- The inclusion `1 - gcorr` before removing cells. -/
def Gfull (j : ℕ) : Matrix (Fin (r j)) (Fin (r j)) R :=
  fun x y ↦ (if x = y then 1 else 0) - gcorr C a b v j x y

/-- The differential of the eliminated complex, on kept cells. -/
def dE (j : ℕ) : Matrix (Ix a b (j + 1)) (Ix a b j) R :=
  (Dfull C a b v j).submatrix Subtype.val Subtype.val

/-- The projection `f : C → C'`, on kept cells. -/
def fM (j : ℕ) : Matrix (Ix a b j) (Fin (r j)) R := (Ffull C a b v j).submatrix Subtype.val id

/-- The inclusion `g : C' → C`, on kept cells. -/
def gM (j : ℕ) : Matrix (Fin (r j)) (Ix a b j) R := (Gfull C a b v j).submatrix id Subtype.val

/-- The homotopy `h`: `v` at `(b, a)` in degree `i`, zero elsewhere. -/
def hM (j : ℕ) : Matrix (Fin (r j)) (Fin (r (j + 1))) R :=
  fun x y ↦ if j = i ∧ x.val = b.val ∧ y.val = a.val then v else 0

variable {C a b v}

lemma corr_self (x : Fin (r (i + 1))) (y : Fin (r i)) :
    corr C a b v i x y = C.d i x b * v * C.d i a y := by
  simp [corr]

lemma corr_ne {j : ℕ} (h : j ≠ i) (x : Fin (r (j + 1))) (y : Fin (r j)) : corr C a b v j x y = 0 :=
  dif_neg h

lemma fcorr_succ (x y : Fin (r (i + 1))) :
    fcorr C a b v (i + 1) x y = if y = a then C.d i x b * v else 0 := by
  simp [fcorr, Fin.ext_iff]

lemma fcorr_ne {j : ℕ} (h : j ≠ i + 1) (x y : Fin (r j)) : fcorr C a b v j x y = 0 := dif_neg h

lemma gcorr_self (x y : Fin (r i)) : gcorr C a b v i x y = if x = b then v * C.d i a y else 0 := by
  simp [gcorr, Fin.ext_iff]

lemma gcorr_ne {j : ℕ} (h : j ≠ i) (x y : Fin (r j)) : gcorr C a b v j x y = 0 := dif_neg h

lemma hM_self (x : Fin (r i)) (y : Fin (r (i + 1))) :
    hM a b v i x y = if x = b then (if y = a then v else 0) else 0 := by
  simp only [hM, true_and, Fin.ext_iff]
  split_ifs <;> simp_all

lemma hM_ne {j : ℕ} (h : j ≠ i) : hM a b v j = 0 := by
  ext x y
  simp [hM, h]

lemma dd_apply (j : ℕ) (x : Fin (r (j + 1 + 1))) (z : Fin (r j)) :
    ∑ y, C.d (j + 1) x y * C.d j y z = 0 := by
  rw [← Matrix.mul_apply, C.d_d]; rfl

variable (hv : v * C.d i a b = 1)
include hv

theorem dE_d_d (j : ℕ) : dE C a b v (j + 1) * dE C a b v j = 0 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [dE, Matrix.submatrix_apply]
  rw [sum_restrict (Dfull C a b v (j + 1)) (Dfull C a b v j)]
  simp only [Dfull]
  by_cases hj : j = i
  · subst i
    simp only [keep_succ, corr_self, corr_ne (show j + 1 ≠ j by omega), sub_zero, ne_eq,
      ite_not]
    rw [sum_ite_eq_zero]
    have h1 := dd_apply (C := C) j x.1 z.1
    have h2 := dd_apply (C := C) j x.1 b
    have h3 : ∑ y, C.d (j + 1) x.1 y * (C.d j y z.1 - C.d j y b * v * C.d j a z.1) =
        (∑ y, C.d (j + 1) x.1 y * C.d j y z.1) -
          (∑ y, C.d (j + 1) x.1 y * C.d j y b) * (v * C.d j a z.1) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h3, h1, h2]
    linear_combination (C.d (j + 1) x.1 a * C.d j a z.1) * hv
  by_cases hj' : j + 1 = i
  · subst i
    simp only [keep_self, corr_self, corr_ne (show j ≠ j + 1 by omega), sub_zero, ne_eq,
      ite_not]
    rw [sum_ite_eq_zero]
    have h1 := dd_apply (C := C) j x.1 z.1
    have h2 := dd_apply (C := C) j a z.1
    have h3 : ∑ y, (C.d (j + 1) x.1 y - C.d (j + 1) x.1 b * v * C.d (j + 1) a y) * C.d j y z.1 =
        (∑ y, C.d (j + 1) x.1 y * C.d j y z.1) -
          (C.d (j + 1) x.1 b * v) * (∑ y, C.d (j + 1) a y * C.d j y z.1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h3, h1, h2]
    linear_combination (C.d (j + 1) x.1 b * C.d j b z.1) * hv
  · have hk := keep_of (a := a) (b := b) (j := j + 1) hj' (by omega)
    simp only [hk, corr_ne hj', corr_ne hj, sub_zero, if_true]
    exact dd_apply j x.1 z.1

theorem fM_isHom (j : ℕ) : fM C a b v (j + 1) * C.d j = dE C a b v j * fM C a b v j := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [fM, dE, Matrix.submatrix_apply, id]
  rw [sum_restrict (Dfull C a b v j) (Ffull C a b v j)]
  simp only [Dfull, Ffull]
  by_cases hj : j = i
  · subst i
    simp only [fcorr_succ, fcorr_ne (show j ≠ j + 1 by omega), keep_self, corr_self, sub_zero,
      ne_eq, ite_not]
    rw [sum_ite_eq_zero]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with hbz
    · subst hbz
      linear_combination (- C.d j x.1 b) * hv
    · ring
  by_cases hj' : j = i + 1
  · subst j
    simp only [fcorr_succ, fcorr_ne (show i + 1 + 1 ≠ i + 1 by omega), keep_succ,
      corr_ne (show i + 1 ≠ i by omega), sub_zero, ne_eq, ite_not]
    rw [sum_ite_eq_zero]
    by_cases hza : z = a
    · subst z
      simp only [if_true, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
      have h := dd_apply (C := C) i x.1 b
      have h' : ∑ y, C.d (i + 1) x.1 y * (C.d i y b * v) = 0 := by
        rw [← zero_mul v, ← h, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h']
      linear_combination (- C.d (i + 1) x.1 a) * hv
    · simp [hza, Ne.symm hza]
  · have hk := keep_of (a := a) (b := b) hj hj'
    simp only [hk, fcorr_ne (show j + 1 ≠ i + 1 by omega), fcorr_ne hj', corr_ne hj, sub_zero,
      if_true, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem gM_isHom (j : ℕ) : gM C a b v (j + 1) * dE C a b v j = C.d j * gM C a b v j := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [gM, dE, Matrix.submatrix_apply, id]
  rw [sum_restrict (Gfull C a b v (j + 1)) (Dfull C a b v j)]
  simp only [Dfull, Gfull]
  by_cases hj : j = i
  · subst i
    simp only [gcorr_ne (show j + 1 ≠ j by omega), keep_succ, corr_self, gcorr_self, sub_zero,
      ne_eq, ite_not]
    rw [sum_ite_eq_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hxa : x = a
    · subst x
      simp only [if_true]
      linear_combination (C.d j a z.1) * hv
    · simp only [hxa, if_false]
      ring
  by_cases hj' : j + 1 = i
  · subst i
    simp only [gcorr_self, corr_ne (show j ≠ j + 1 by omega), gcorr_ne (show j ≠ j + 1 by omega),
      keep_self, sub_zero, ne_eq, ite_not]
    rw [sum_ite_eq_zero]
    by_cases hxb : x = b
    · subst x
      simp only [if_true, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
      have h := dd_apply (C := C) j a z.1
      have h' : ∑ y, v * C.d (j + 1) a y * C.d j y z.1 = 0 := by
        rw [← mul_zero v, ← h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h']
      linear_combination (C.d j b z.1) * hv
    · simp [hxb]
  by_cases hj'' : j = i + 1
  · subst j
    have hk := keep_of (a := a) (b := b) (j := i + 1 + 1) (by omega) (by omega)
    simp [hk, gcorr_ne (show i + 1 + 1 ≠ i by omega), gcorr_ne (show i + 1 ≠ i by omega),
      corr_ne (show i + 1 ≠ i by omega)]
  · have hk := keep_of (a := a) (b := b) (j := j + 1) hj' (by omega)
    simp [hk, gcorr_ne hj', gcorr_ne hj, corr_ne hj]

theorem fM_gM (j : ℕ) : fM C a b v j * gM C a b v j = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [gM, fM, Matrix.submatrix_apply, id, Ffull, Gfull]
  by_cases hj : j = i
  · subst i
    have hx : x.1 ≠ b := keep_self.mp x.2
    simp [fcorr_ne (show j ≠ j + 1 by omega), gcorr_self, hx, Subtype.ext_iff]
  by_cases hj' : j = i + 1
  · subst j
    have hz : z.1 ≠ a := keep_succ.mp z.2
    simp [gcorr_ne (show i + 1 ≠ i by omega), fcorr_succ, hz, Subtype.ext_iff]
  · simp [gcorr_ne hj, fcorr_ne hj', Subtype.ext_iff]

omit hv in
lemma hcorr_hM_self : hcorr C C (hM a b v) i = hM a b v i * C.d i := by
  cases i with
  | zero => rfl
  | succ k => simp [hcorr, hM_ne (show k ≠ k + 1 by omega)]

omit hv in
lemma hcorr_hM_succ : hcorr C C (hM a b v) (i + 1) = C.d i * hM a b v i := by
  simp [hcorr, hM_ne (show i + 1 ≠ i by omega)]

omit hv in
lemma hcorr_hM_other {j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) : hcorr C C (hM a b v) j = 0 := by
  cases j with
  | zero => simp [hcorr, hM_ne h1]
  | succ k => simp [hcorr, hM_ne h1, hM_ne (show k ≠ i by omega)]

theorem gM_fM (j : ℕ) : gM C a b v j * fM C a b v j + hcorr C C (hM a b v) j = 1 := by
  ext x z
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [gM, fM, Matrix.submatrix_apply, id]
  rw [sum_restrict (Gfull C a b v j) (Ffull C a b v j)]
  simp only [Ffull, Gfull]
  by_cases hj : j = i
  · subst i
    rw [hcorr_hM_self, Matrix.mul_apply]
    simp only [hM_self, fcorr_ne (show j ≠ j + 1 by omega), gcorr_self, keep_self, sub_zero,
      ne_eq, ite_not]
    rw [sum_ite_eq_zero]
    by_cases hxb : x = b
    · subst x
      by_cases hzb : z = b
      · subst z
        simp [hv]
      · simp [Ne.symm hzb]
    · simp [hxb]
  by_cases hj' : j = i + 1
  · subst j
    rw [hcorr_hM_succ, Matrix.mul_apply]
    simp only [hM_self, gcorr_ne (show i + 1 ≠ i by omega), fcorr_succ, keep_succ, sub_zero,
      ne_eq, ite_not]
    rw [sum_ite_eq_zero]
    by_cases hza : z = a
    · subst z
      by_cases hxa : x = a
      · subst x
        simp [hv, mul_comm]
      · simp [hxa]
    · simp [hza, Ne.symm hza]
  · rw [hcorr_hM_other hj hj']
    have hk := keep_of (a := a) (b := b) hj hj'
    simp [hk, gcorr_ne hj, fcorr_ne hj']

omit hv in
variable (C a b v) in

/-- The eliminated matrix complex, with kept cells reindexed by `Fintype.equivFin`. -/
def elimCx : MatCx R fun j ↦ Fintype.card (Ix a b j) where
  d j := (dE C a b v j).submatrix (Fintype.equivFin (Ix a b (j + 1))).symm
    (Fintype.equivFin (Ix a b j)).symm
  d_d j := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ (Fintype.equivFin (Ix a b (j + 1))).symm.bijective,
      dE_d_d hv, Matrix.submatrix_zero]
    rfl

variable (C a b v) in

/-- The homotopy equivalence between the eliminated complex and `C`. -/
def elimHEquiv : HEquiv (elimCx C a b v hv) C where
  f j := (gM C a b v j).submatrix id (Fintype.equivFin (Ix a b j)).symm
  g j := (fM C a b v j).submatrix (Fintype.equivFin (Ix a b j)).symm id
  hf j := by
    show (gM C a b v (j + 1)).submatrix id (Fintype.equivFin (Ix a b (j + 1))).symm *
        (dE C a b v j).submatrix (Fintype.equivFin (Ix a b (j + 1))).symm
          (Fintype.equivFin (Ix a b j)).symm =
      C.d j * (gM C a b v j).submatrix id (Fintype.equivFin (Ix a b j)).symm
    rw [← Matrix.submatrix_mul _ _ _ _ _ (Fintype.equivFin (Ix a b (j + 1))).symm.bijective,
      gM_isHom hv, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  hg j := by
    show (fM C a b v (j + 1)).submatrix (Fintype.equivFin (Ix a b (j + 1))).symm id * C.d j =
      (dE C a b v j).submatrix (Fintype.equivFin (Ix a b (j + 1))).symm
          (Fintype.equivFin (Ix a b j)).symm *
        (fM C a b v j).submatrix (Fintype.equivFin (Ix a b j)).symm id
    rw [← Matrix.submatrix_mul _ _ _ _ _ (Fintype.equivFin (Ix a b j)).symm.bijective,
      ← fM_isHom hv, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  gf := Htpic.of_eq fun j ↦ by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, fM_gM hv,
      Matrix.submatrix_one_equiv]
  fg := ⟨fun j ↦ - hM a b v j, fun j ↦ by
    dsimp only
    rw [← Matrix.submatrix_mul _ _ _ _ _ (Fintype.equivFin (Ix a b j)).symm.bijective,
      Matrix.submatrix_id_id, hcorr_neg, ← gM_fM hv j, add_neg_cancel_right]⟩

end Elim

end WeilConjectures.TraceFormula.Minimal


