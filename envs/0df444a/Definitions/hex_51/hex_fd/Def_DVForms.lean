-- Prove2me | Definitions.hex_51.hex_fd.Def_DVForms
-- name    : DVForms
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:37:10.582345+00:00
-- url     : https://prove2.me/theorems/51fdc54f-4a54-5f08-b2d7-5752e41857de
-- title:
--   Alternating forms and information sets over a prime field
-- statement:
--   An alternating form is encoded by its strictly upper triangular entries. Restrictions to disjoint coordinates describe rectangular submatrices. Two disjoint information sets control the weight enumerator of isotropic words, and the pivot construction bounds the exceptional forms.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Enumerator, CapacityGap.RandomForm, CapacityGap.AlternatingMatrix, CapacityGap.ListRecovery.

import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic



section

/- CapacityGap.Enumerator -/
namespace Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]

omit [Fintype ι] in
private theorem sum_on_information_set (c : M → ι → α) (A : Finset ι)
    (hA : Function.Bijective (fun m (i : A) => c m i)) (g : α → ℝ) :
    (∑ m, (∏ i ∈ A, g (c m i)) ^ 2) = (∑ a, g a ^ 2) ^ A.card := by
  classical
  let e : M ≃ (A → α) := Equiv.ofBijective _ hA
  calc
    _ = ∑ m, ∏ i : A, g ((e m) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.prod_pow]
      congr 1
      exact (Finset.prod_coe_sort A (f := fun i => g (c m i))).symm
    _ = ∑ x : A → α, ∏ i : A, g (x i) ^ 2 :=
      e.sum_comp (fun x : A → α => ∏ i : A, g (x i) ^ 2)
    _ = ∏ _i : A, ∑ a, g a ^ 2 := (Fintype.prod_sum (fun (_ : A) (a : α) => g a ^ 2)).symm
    _ = _ := by simp

/-- Weighted count when two disjoint information sets of the same size exist. -/
theorem two_information_sets (c : M → ι → α) (A B : Finset ι) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (g : α → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    (∑ m, ∏ i, g (c m i)) ≤ (∑ a, g a ^ 2) ^ A.card := by
  classical
  let f (I : Finset ι) (m : M) := ∏ i ∈ I, g (c m i)
  have hdrop (m : M) : (∏ i, g (c m i)) ≤ f A m * f B m := by
    change _ ≤ (∏ i ∈ A, g (c m i)) * ∏ i ∈ B, g (c m i)
    rw [← Finset.prod_union hdis]
    exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
      (fun i _ => hg0 _) (fun i _ _ => hg1 _)
  refine (Finset.sum_le_sum (fun m _ => hdrop m)).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f A) (f B)
  have h₁ := sum_on_information_set c A hA g
  have h₂ := sum_on_information_set c B hB g
  change (∑ m, f A m ^ 2) = _ at h₁
  change (∑ m, f B m ^ 2) = _ at h₂
  rw [h₁, h₂, ← hcard, ← sq] at hcs
  exact le_of_sq_le_sq hcs (by positivity)

/-- Hamming weight enumerator of the rows of a length-`2*b` moment word.
Every codeword is counted once, including the zero word when present. -/
theorem hamming_weight_enumerator {b : ℕ} [Zero α] [DecidableEq α]
    (c : M → Fin (2 * b) → α) (A B : Finset (Fin (2 * b))) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ m, z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card) ≤
      (1 + ((Fintype.card α : ℝ) - 1) * z ^ 2) ^ b := by
  classical
  let g (x : α) : ℝ := if x = 0 then 1 else z
  have hg0 (x : α) : 0 ≤ g x := by dsimp [g]; split <;> positivity
  have hg1 (x : α) : g x ≤ 1 := by dsimp [g]; split <;> simp_all
  have hpow (m : M) : (∏ i, g (c m i)) = z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card := by
    rw [← Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    simp [g]
  have hsum : (∑ x : α, g x ^ 2) = 1 + ((Fintype.card α : ℝ) - 1) * z ^ 2 := by
    calc
      _ = ∑ x : α, (z ^ 2 + if x = 0 then 1 - z ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp_all [g]
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hbound := two_information_sets c A B hdis hcard hA hB g hg0 hg1
  simp_rw [hpow, hsum] at hbound
  refine hbound.trans (pow_le_pow_right₀ ?_ ?_)
  · have hpos : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
    nlinarith [sq_nonneg z, mul_nonneg (sub_nonneg.mpr hpos) (sq_nonneg z)]
  · have hsize := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin, ← hcard] at hsize
    omega

section Isotropic
noncomputable section

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- Coefficients of the alternating form in an ordered moment word. -/
def wordFormMatrix (ι K : Type*) [LinearOrder ι] [Field K] : Matrix ι ι K :=
  Matrix.of (fun i j => if i < j then 1 else if j < i then -1 else 0)

/-- The matrix pairing is the ordered alternating phase in the Weyl trace expansion. -/
theorem wordFormMatrix_eval (x y : ι → K) :
    (wordFormMatrix ι K).toBilin' x y =
      ∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0 := by
  classical
  have hentry (i j : ι) : x i * wordFormMatrix ι K i j * y j =
      (if i < j then x i * y j else 0) - (if j < i then x i * y j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [wordFormMatrix, h, not_lt_of_gt h]
    · simp [wordFormMatrix]
    · simp [wordFormMatrix, h, not_lt_of_gt h]
  have hflip : (∑ i, ∑ j, if j < i then x i * y j else 0) =
      ∑ i, ∑ j, if i < j then x j * y i else 0 := Finset.sum_comm
  simp_rw [Matrix.toBilin'_apply, hentry, Finset.sum_sub_distrib]
  rw [hflip, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-- On zero-sum words the alternating form agrees with its unit triangular
rank-one perturbation. The same argument applies after restricting to any
ordered set of coordinates. -/
theorem isotropic_word_dimension (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    2 * Module.finrank K M ≤ Fintype.card ι := by
  classical
  let ones : Matrix ι ι K := Matrix.of fun _ _ => 1
  let B := wordFormMatrix ι K + ones
  have htri : B.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    simp [B, wordFormMatrix, ones, hij, not_lt_of_gt hij]
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [B, ones, wordFormMatrix]
  have hnd : B.toBilin'.Nondegenerate := Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.nondegenerate_iff_det_ne_zero.mpr (hdet ▸ one_ne_zero))
  have horth : M ≤ B.toBilin'.orthogonal M := by
    intro x hx y hy
    change B.toBilin' y x = 0
    have hone : ones.toBilin' y x = 0 := by
      simp [Matrix.toBilin'_apply, ones, ← Finset.mul_sum, hclosed x hx]
    simp [B, hisotropic y hy x hx, hone]
  have hb := Submodule.finrank_mono horth
  rw [LinearMap.BilinForm.finrank_orthogonal hnd, Module.finrank_pi] at hb
  omega

/-- The possible leading positions of a nonzero codeword. -/
private def pivotPositions (M : Submodule K (ι → K)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : M, x.val i ≠ 0 ∧ ∀ j < i, x.val j = 0)

private theorem mem_pivotPositions (M : Submodule K (ι → K)) (i : ι) :
    i ∈ pivotPositions M ↔ ∃ x : M, x.val i ≠ 0 ∧ ∀ j < i, x.val j = 0 := by
  classical simp [pivotPositions]

private def pivotRestriction (M : Submodule K (ι → K)) : M →ₗ[K] (pivotPositions M → K) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pivotRestriction_bijective (M : Submodule K (ι → K)) :
    Function.Bijective (pivotRestriction M) := by
  classical
  have inj : Function.Injective (pivotRestriction M) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hx'
    have hne : (Finset.univ.filter (fun i => x.val i ≠ 0)).Nonempty := by
      by_contra! h
      apply hx'
      ext i
      by_contra bad
      exact (Finset.notMem_empty i) (h ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
    let s := Finset.univ.filter (fun i => x.val i ≠ 0)
    let i := s.min' hne
    have hi : x.val i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
    have hmin : ∀ j < i, x.val j = 0 := by
      intro j hj
      by_contra hn
      exact hj.not_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    have hmem := (mem_pivotPositions M i).mpr ⟨x, hi, hmin⟩
    exact hi (congrFun hx ⟨i, hmem⟩)
  let A := pivotPositions M
  have each (i : A) := (mem_pivotPositions M i.val).mp i.property
  choose v hv0 hvprev using each
  let P : Matrix A A K := Matrix.of (fun i j => (v i).val j)
  have htri : P.BlockTriangular id := by
    intro i j hji
    exact hvprev i j hji
  have hdet : P.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hv0 i
  have hlin : LinearIndependent K v :=
    LinearIndependent.of_comp (pivotRestriction M) (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  have hdim : Module.finrank K M = Module.finrank K (A → K) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    rw [Module.finrank_pi]
    exact hlin.fintype_card_le_finrank
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp inj⟩

/-- Independent coordinate functionals of a subspace give an information set
whose size is its dimension. -/
theorem information_set (M : Submodule K (ι → K)) :
    ∃ A : Finset ι, A.card = Module.finrank K M ∧
      Function.Bijective (fun (x : M) (i : A) => x.val i) := by
  classical
  let e := LinearEquiv.ofBijective _ (pivotRestriction_bijective M)
  exact ⟨pivotPositions M, by simpa [Module.finrank_pi] using e.finrank_eq.symm,
    pivotRestriction_bijective M⟩

/-- The rank-one correction to the signed word matrix is unit upper triangular. -/
private def wordUpper (ι K : Type*) [LinearOrder ι] [Field K] : Matrix ι ι K :=
  wordFormMatrix ι K + Matrix.of (fun _ _ => 1)

private theorem wordUpper_vanishes (x y : ι → K) (hy : ∑ i, y i = 0)
    (hxy : (wordFormMatrix ι K).toBilin' x y = 0) :
    (wordUpper ι K).toBilin' x y = 0 := by
  have hone : (Matrix.of (fun (_ _ : ι) => (1 : K))).toBilin' x y = 0 := by
    simp [Matrix.toBilin'_apply, ← Finset.mul_sum, hy]
  simp [wordUpper, hxy, hone]

private theorem disjoint_pivots (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    Disjoint (pivotPositions M) (pivotPositions (ι := ιᵒᵈ) M) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨x, hx, hbefore⟩ := (mem_pivotPositions M s).mp hs
  obtain ⟨y, hy, hafter⟩ := (mem_pivotPositions (ι := ιᵒᵈ) M s).mp ht
  have lower {i j : ι} (hji : j < i) : wordUpper ι K i j = 0 := by
    simp [wordUpper, wordFormMatrix, hji, not_lt_of_gt hji]
  have term (i j : ι) : x.val i * wordUpper ι K i j * y.val j =
      if i = s then if j = s then x.val s * y.val s else 0 else 0 := by
    rcases lt_trichotomy i s with hi | rfl | hi
    · simp [hbefore i hi, hi.ne]
    · rcases lt_trichotomy j i with hj | rfl | hj
      · simp [lower hj, hj.ne]
      · simp [wordUpper, wordFormMatrix]
      · simp [hafter j hj, hj.ne']
    · by_cases hj : s < j
      · simp [hi.ne', hafter j hj]
      · simp [hi.ne', lower (lt_of_le_of_lt (le_of_not_gt hj) hi)]
  have hxy := wordUpper_vanishes x.val y.val (hclosed _ y.property)
    (hisotropic _ x.property _ y.property)
  replace hxy := (Matrix.toBilin'_apply (wordUpper ι K) x.val y.val).symm.trans hxy
  have ee : (∑ i, ∑ j, x.val i * wordUpper ι K i j * y.val j) =
      ∑ i : ι, ∑ j : ι, if i = s then if j = s then x.val s * y.val s else 0 else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term i j
  replace hxy := ee.symm.trans hxy
  simp [hx, hy] at hxy

/-- Two disjoint information sets exist for every isotropic zero-sum row
space of the word form. The left-to-right and right-to-left pivot sets
provide them simultaneously. -/
theorem isotropic_word_information_sets (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    ∃ A B : Finset ι, Disjoint A B ∧ A.card = B.card ∧
      Function.Bijective (fun (m : M) (i : A) => m.val i) ∧
      Function.Bijective (fun (m : M) (i : B) => m.val i) := by
  let A := pivotPositions M
  let B := pivotPositions (ι := ιᵒᵈ) M
  have ea := LinearEquiv.ofBijective (pivotRestriction M) (pivotRestriction_bijective M)
  let D : Submodule K (ιᵒᵈ → K) := M
  have eb := LinearEquiv.ofBijective (pivotRestriction D)
    (pivotRestriction_bijective D)
  have hcard : A.card = B.card := by
    have eq : Module.finrank K (↥M) = Module.finrank K (↥D) := rfl
    simpa only [Module.finrank_pi, Fintype.card_coe] using! ea.finrank_eq.symm.trans (eq.trans eb.finrank_eq)
  exact ⟨A, B, disjoint_pivots M hclosed hisotropic, hcard, pivotRestriction_bijective M,
    pivotRestriction_bijective (ι := ιᵒᵈ) M⟩

/-- The isotropic row enumerator used to bound the averaged even moment.
The zero-sum and alternating-form hypotheses hold on the surviving words. -/
theorem isotropic_word_enumerator {b : ℕ} [Fintype K] [DecidableEq K]
    (M : Submodule K (Fin (2 * b) → K)) [Fintype M]
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M,
      (∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0) = 0)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ x : M, z ^ (Finset.univ.filter (fun i => x.val i ≠ 0)).card) ≤
      (1 + ((Fintype.card K : ℝ) - 1) * z ^ 2) ^ b := by
  obtain ⟨A, B, hdis, hcard, hA, hB⟩ := isotropic_word_information_sets M hclosed
    (fun x hx y hy => (wordFormMatrix_eval x y).trans (hisotropic x hx y hy))
  exact hamming_weight_enumerator (fun (x : M) i => x.val i) A B hdis hcard hA hB z hz0 hz1

end
end Isotropic
end Nonadditivity.Enumerator

end

section

/- CapacityGap.RandomForm -/
noncomputable section
namespace Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]

/-- Coordinates specifying an alternating matrix in the given ordered basis. -/
abbrev UpperPairs (ι : Type*) [LinearOrder ι] := {e : ι × ι // e.1 < e.2}

/-- Evaluate the alternating matrix with upper triangular entries `J`. -/
def alternating {K : Type*} [CommRing K] (J : UpperPairs ι → K) (v w : ι → K) : K :=
  ∑ e, J e * (v e.val.1 * w e.val.2 - v e.val.2 * w e.val.1)

/-- Signed pairing of two rows of the time-ordered word `W`. -/
def rowPairing {K : Type*} [CommRing K] (W : τ → ι → K) (e : UpperPairs ι) : K :=
  ∑ s, ∑ t, if s < t then W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0

private theorem collect_phase {K : Type*} [CommRing K] (J : UpperPairs ι → K) (W : τ → ι → K) :
    (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0) = ∑ e, J e * rowPairing W e := by
  let f (s t : τ) (e : UpperPairs ι) := J e * (if s < t then
    W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0)
  calc
    _ = ∑ s, ∑ t, ∑ e, f s t e := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : s < t <;> simp [f, h, alternating, mul_comm (W t _)]
    _ = ∑ s, ∑ e, ∑ t, f s t e := Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ e, ∑ s, ∑ t, f s t e := Finset.sum_comm
    _ = _ := by simp only [rowPairing, Finset.mul_sum, f]

private theorem character_sum {p : ℕ} [NeZero p] {I : Type*} (s : Finset I) (f : I → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his, AddChar.map_add_eq_mul, ih]

/-- Independence and additive-character orthogonality for a finite array of
uniform `ZMod p` entries. The character is the standard complex exponential. -/
theorem average_linear_character {p : ℕ} [NeZero p] (I : Type*) [Fintype I] [DecidableEq I]
    (c : I → ZMod p) :
    (∑ J : I → ZMod p, ZMod.stdAddChar (∑ i, J i * c i)) / (Fintype.card (I → ZMod p) : ℂ) =
      if ∀ i, c i = 0 then 1 else 0 := by
  classical
  simp_rw [character_sum]
  rw [← Fintype.prod_sum (fun i (x : ZMod p) => ZMod.stdAddChar (x * c i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  by_cases h : ∀ i, c i = 0
  · simp [h, ZMod.card]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have zeroProd : (∏ i, (if c i = 0 then (Fintype.card (ZMod p) : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    push_cast
    rw [zeroProd, zero_div, if_neg h]

/-- Averaging the actual time-ordered alternating phase over all random forms
leaves precisely the words with pairwise isotropic rows. -/
theorem average_alternating_word_phase {p : ℕ} [NeZero p] (W : τ → ι → ZMod p) :
    (∑ J : UpperPairs ι → ZMod p,
      ZMod.stdAddChar (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0)) /
      (Fintype.card (UpperPairs ι → ZMod p) : ℂ) =
      if ∀ e, rowPairing W e = 0 then 1 else 0 := by
  simp_rw [collect_phase]
  exact average_linear_character _ _

/-- A space of words of length `t` is the span of `t` rows, allowing zero padding. -/
private theorem spanning_array {K : Type*} [Field K] {t : ℕ} (M : Submodule K (Fin t → K)) :
    ∃ X : Fin t → Fin t → K, Submodule.span K (Set.range X) = M := by
  let r := Module.finrank K M
  let v := Module.finBasis K M
  have hr : r ≤ t := by simpa [r] using M.finrank_le
  let X (i : Fin t) : Fin t → K := if h : i.val < r then (v ⟨i.val, h⟩).val else 0
  refine ⟨X, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    dsimp [X]
    split <;> simp_all
  · have hgen : Submodule.span K (Set.range (fun i => (v i).val)) = M := by
      change Submodule.span K (Set.range (M.subtype ∘ v)) = M
      rw [Set.range_comp, ← Submodule.map_span, v.span_eq, Submodule.map_subtype_top]
    rw [← hgen]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castLE hr, by simp [X]⟩

/-- At most `p^(t*t)` distinct subspaces of length-`t` words over a `p` element field. -/
theorem number_of_row_spaces {K : Type*} [Field K] [Fintype K] (t : ℕ)
    [Fintype (Submodule K (Fin t → K))] :
    Fintype.card (Submodule K (Fin t → K)) ≤ (Fintype.card K) ^ (t * t) := by
  classical
  have h := Fintype.card_le_of_surjective
    (fun X : Fin t → Fin t → K => Submodule.span K (Set.range X)) (spanning_array (t := t))
  simpa [Fintype.card_fun, Nat.pow_mul] using h

/-- Closure of the zero-sum and isotropy conditions under linear combinations of rows. -/
private theorem row_span_conditions {K : Type*} [Field K] {t m : ℕ}
    (X : Fin m → Fin t → K) (hc : ∀ i, ∑ s, X i s = 0)
    (hi : ∀ i j, (Enumerator.wordFormMatrix (Fin t) K).toBilin' (X i) (X j) = 0) :
    (∀ x ∈ Submodule.span K (Set.range X), ∑ s, x s = 0) ∧
    (∀ x ∈ Submodule.span K (Set.range X), ∀ y ∈ Submodule.span K (Set.range X),
      (Enumerator.wordFormMatrix (Fin t) K).toBilin' x y = 0) := by
  constructor
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hc i
    | zero => simp
    | add a b ha hb ia ib => simp [Finset.sum_add_distrib, ia, ib]
    | smul r a ha ia => simp [← Finset.mul_sum, ia]
  · intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem a b ha hb => obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact hi i j
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ ih jh | add_right _ _ _ _ _ _ ih jh => simp [ih, jh]
    | smul_left _ _ _ _ _ ih | smul_right _ _ _ _ _ ih => simp [ih]

/-- Weighted number of closed row arrays whose pairwise word phases vanish.
The exponent `4*b^2` in the subspace count is written as `(2*b)*(2*b)`. -/
theorem surviving_array_weight {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m b : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ X : Fin m → Fin (2*b) → K,
      if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, (∑ s, ∑ t,
        if s < t then X i s * X j t - X i t * X j s else 0) = 0) then
        ∏ i, z ^ (Finset.univ.filter (fun s => X i s ≠ 0)).card else 0) ≤
        (Fintype.card K : ℝ) ^ ((2*b)*(2*b)) * (1 + ((Fintype.card K : ℝ) - 1) * z^2) ^ (b*m) := by
  classical
  let V := Fin (2*b) → K
  let valid (M : Submodule K V) := (∀ x ∈ M, ∑ s, x s = 0) ∧
    ∀ x ∈ M, ∀ y ∈ M, (Enumerator.wordFormMatrix (Fin (2*b)) K).toBilin' x y = 0
  let Good := {M : Submodule K V // valid M}
  letI : Fintype (Submodule K V) := Fintype.ofFinite _
  letI : Fintype Good := Fintype.ofFinite _
  let w (x : V) := z ^ (Finset.univ.filter (fun s => x s ≠ 0)).card
  let base := 1 + ((Fintype.card K : ℝ) - 1) * z^2
  let f (M : Good) (x : V) := if x ∈ M.val then w x else 0
  have hw (M : Good) (x : V) : 0 ≤ f M x := by dsimp [f, w]; split <;> positivity
  have hrow (M : Good) : (∑ x : V, f M x) ≤ base^b := by
    letI : Fintype M.val := Fintype.ofFinite _
    have hsum : (∑ x : V, f M x) = ∑ x : M.val, w x.val := by
      change (∑ x : V, if x ∈ M.val then w x else 0) = _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) w
    rw [hsum]
    exact Enumerator.isotropic_word_enumerator M.val M.property.1
      (fun x hx y hy => (Enumerator.wordFormMatrix_eval x y).symm.trans (M.property.2 x hx y hy)) z hz0 hz1
  calc
    _ ≤ ∑ X : Fin m → V, ∑ M : Good, ∏ i, f M (X i) := by
      apply Finset.sum_le_sum
      intro X _
      split_ifs with hX
      · have hspan := row_span_conditions X hX.1 (fun i j =>
          (Enumerator.wordFormMatrix_eval (X i) (X j)).trans (hX.2 i j))
        let M : Good := ⟨Submodule.span K (Set.range X), hspan⟩
        have hmem (i : Fin m) : X i ∈ M.val := Submodule.subset_span ⟨i, rfl⟩
        have hsingle := Finset.single_le_sum (f := fun M : Good => ∏ i, f M (X i))
          (fun M _ => Finset.prod_nonneg (fun i _ => hw M _)) (Finset.mem_univ M)
        simpa only [f, hmem, if_true, w] using hsingle
      · exact Finset.sum_nonneg (fun M _ => Finset.prod_nonneg (fun i _ => hw M _))
    _ = ∑ M : Good, ∑ X : Fin m → V, ∏ i, f M (X i) := Finset.sum_comm
    _ ≤ ∑ _M : Good, (base^b)^m := by
      apply Finset.sum_le_sum
      intro M _
      rw [← Fintype.prod_sum (fun (_ : Fin m) x => f M x)]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => hw M x)) (hrow M) m)
    _ = (Fintype.card Good : ℝ) * base^(b*m) := by simp [pow_mul]
    _ ≤ _ := by
      have hcount : Fintype.card Good ≤ (Fintype.card K) ^ ((2*b)*(2*b)) :=
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (number_of_row_spaces (2*b))
      have hk : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
      have hb : 0 ≤ base := by dsimp [base]; nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg z)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hb _)

end Nonadditivity.RandomForm

end
end

section

/- CapacityGap.AlternatingMatrix -/
namespace Nonadditivity.ChartCore
open Finset RandomForm
variable {K : Type*} [Field K]

/-- Matrix of an alternating form in independent upper-triangular coordinates. -/
def matrix {ι : Type*} [LinearOrder ι] (J : UpperPairs ι → K) : Matrix ι ι K :=
  fun i j => if h : i < j then J ⟨(i,j),h⟩ else if h : j < i then -J ⟨(j,i),h⟩ else 0

theorem entry_skew {ι : Type*} [LinearOrder ι] (J : UpperPairs ι → K) (i j : ι) :
    matrix J j i = -matrix J i j := by
  rcases lt_trichotomy i j with h|h|h
  · simp [matrix,h,h.not_gt]
  · simp [matrix,h]
  · simp [matrix,h,h.not_gt]

/-- Any reindexing of both coordinates by the same map preserves alternation. -/
theorem submatrix_isAlt {ι α : Type*} [LinearOrder ι] [Fintype α] [DecidableEq α] (J : UpperPairs ι → K)
    (f : α → ι) (h2 : (2:K) ≠ 0) : ((matrix J).submatrix f f).toBilin'.IsAlt := by
  intro v
  let t (i j : α) := v i * matrix J (f i) (f j) * v j
  have ht (i j : α) : t j i = -t i j := by
    dsimp [t]
    rw [entry_skew]
    ring
  have hz : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun j _ => ht i j
  rw [Matrix.toBilin'_apply]
  exact (mul_eq_zero.mp (show 2 * (∑ i, ∑ j, t i j) = 0 by linear_combination hz)).resolve_left h2

theorem matrix_isAlt {ι : Type*} [Fintype ι] [LinearOrder ι] (J : UpperPairs ι → K)
    (h2 : (2:K) ≠ 0) : (matrix J).toBilin'.IsAlt := submatrix_isAlt J id h2

end Nonadditivity.ChartCore

end

section

/- CapacityGap.ListRecovery -/
noncomputable section
namespace Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]

/-- More than `p^k` words contain a linearly independent `k`-tuple. -/
theorem independent_words (S : Finset V) (k : ℕ) (h : Fintype.card K ^ k < S.card) :
    ∃ x : Fin k → V, LinearIndependent K x ∧ ∀ j, x j ∈ S := by
  classical
  obtain ⟨B,hB,hsp,hi⟩ := exists_linearIndependent K (S : Set V)
  letI : Fintype B := Fintype.ofFinite B
  let M := Submodule.span K B
  letI : Fintype M := Fintype.ofFinite M
  have hin (x : S) : (x : V) ∈ M := by
    change (x : V) ∈ Submodule.span K B
    rw [hsp]
    exact Submodule.subset_span x.property
  have hS := Fintype.card_le_of_injective (fun x : S => (⟨x.val, hin x⟩ : M))
    (fun x y hxy => Subtype.ext (congrArg (fun z : M => (z : V)) hxy))
  have hpow : Fintype.card M = Fintype.card K ^ Fintype.card B := by
    have hr : Set.range ((↑) : B → V) = B := Subtype.range_coe
    have hh := Module.card_fintype (Module.Basis.span hi)
    simpa [M, hr] using hh
  rw [Fintype.card_coe, hpow] at hS
  have hcard : k ≤ Fintype.card B := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by exact Fintype.card_pos : 0 < Fintype.card K) hn.le
    omega
  let e : Fin k ↪ B := (Fin.castLEEmb hcard).trans (Fintype.equivFin B).symm.toEmbedding
  exact ⟨fun j => (e j).val, hi.comp e e.injective, fun j => hB (e j).property⟩

private def eval {Y : Type*} [AddCommGroup Y] [Module K Y] {k : ℕ} (x : Fin k → V) :
    (V →ₗ[K] Y) →+ (Fin k → Y) where
  toFun A := fun j => A (x j)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype V] [Fintype K] in
private theorem eval_surjective {Y : Type*} [AddCommGroup Y] [Module K Y] {k : ℕ}
    {x : Fin k → V} (h : LinearIndependent K x) :
    Function.Surjective (eval (K := K) (Y := Y) x) := by
  intro y
  let B := Module.Basis.span h
  obtain ⟨A, hA⟩ := (B.constr K y).exists_extend
  refine ⟨A, funext fun i => ?_⟩
  have hh := LinearMap.congr_fun hA (B i)
  rw [B.constr_basis K] at hh
  simpa [eval, B] using hh

/-- A surjective homomorphism on a uniform finite additive group is uniform.
The target may be an arbitrary event, including an intersection of tests. -/
theorem fraction_preimage {A Y : Type*} [AddGroup A] [AddGroup Y]
    [Fintype A] [Fintype Y] [DecidableEq Y] (f : A →+ Y) (hf : Function.Surjective f)
    (E : Finset Y) :
    ((univ.filter (fun a => f a ∈ E)).card : ℝ) / Fintype.card A =
      (E.card : ℝ) / Fintype.card Y := by
  classical
  let c := (univ.filter (fun a => f a = 0)).card
  have hfib (y : Y) : (univ.filter (fun a => f a = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have count (T : Finset Y) : (univ.filter (fun a => f a ∈ T)).card = T.card*c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [hfib]
  have total : Fintype.card A = Fintype.card Y * c := by simpa using count univ
  have hc : 0 < c := by
    have hh : 0 < Fintype.card A := Fintype.card_pos
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at total
  rw [count, total]
  push_cast
  field_simp

omit [Fintype V] [Fintype K] in
/-- The images of any independent input tuple under a uniform linear map
are independent uniform output words. -/
theorem independent_images {Y : Type*} [AddCommGroup Y] [Module K Y]
    [Fintype Y] [DecidableEq Y] [Fintype (V →ₗ[K] Y)] {k : ℕ}
    (x : Fin k → V) (hx : LinearIndependent K x) (E : Finset Y) :
    ((univ.filter (fun A : V →ₗ[K] Y => ∀ j, A (x j) ∈ E)).card : ℝ) /
      Fintype.card (V →ₗ[K] Y) = ((E.card:ℝ) / Fintype.card Y) ^ k := by
  classical
  have h := fraction_preimage (eval (K := K) (Y := Y) x) (eval_surjective hx) (Fintype.piFinset (fun _ : Fin k => E))
  simpa [eval, Fintype.card_piFinset, div_pow] using h

/-- Output words that agree with the coordinate lists at least `r` times. -/
def agreeing {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq K] (D : Q → Finset K) (r : ℕ) :
    Finset (Q → K) :=
  univ.filter fun y => r ≤ (univ.filter fun i => y i ∈ D i).card

section Alternating

open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]

/-- The independent entries of an alternating form used in a rectangular
off-diagonal block. Swapping the two indices cannot collide on disjoint rows
and columns. -/
def rectangleEdges (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j) :
    Q × B ↪ UpperPairs I where
  toFun z := if hz : row z.1 < col z.2 then ⟨(row z.1, col z.2),hz⟩
    else ⟨(col z.2, row z.1), lt_of_le_of_ne (le_of_not_gt hz) (h _ _).symm⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    dsimp only at he
    split_ifs at he with hi hi'
    · have he' := congrArg Subtype.val he
      exact Prod.ext (row.injective (congrArg Prod.fst he')) (col.injective (congrArg Prod.snd he'))
    · exact False.elim (h i j' (congrArg (fun e : UpperPairs I => e.val.1) he))
    · exact False.elim (h i' j (congrArg (fun e : UpperPairs I => e.val.1) he).symm)
    · have he' := congrArg Subtype.val he
      exact Prod.ext (row.injective (congrArg Prod.snd he')) (col.injective (congrArg Prod.fst he'))
private theorem dv_rect (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j) (z : Q × B) :
    rectangleEdges row col h z =
      if hz : row z.1 < col z.2 then ⟨(row z.1, col z.2),hz⟩
      else ⟨(col z.2, row z.1), lt_of_le_of_ne (le_of_not_gt hz) (h _ _).symm⟩ := rfl

def coordinateSplit {G T A : Type*} (e : T ↪ G) :
    (G → A) ≃ ((T → A) × ({i : G // i ∉ Set.range e} → A)) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => A)).trans
    (Equiv.prodCongr ((Equiv.ofInjective e e.injective).symm.arrowCongr (Equiv.refl A)) (Equiv.refl _))

private def signedShift (forward : Prop) [Decidable forward] (c : K) : K ≃ K where
  toFun x := (if forward then x else -x) + c
  invFun y := if forward then y - c else -(y-c)
  left_inv x := by by_cases h : forward <;> simp [h]
  right_inv x := by by_cases h : forward <;> simp [h]

/-- Raw query-by-added entries, with their alternating signs, and the
deterministic correction computed from all entries outside the rectangle. -/
def correctedRectangle (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    (J : UpperPairs I → K) : Matrix Q B K :=
  fun i j => (if row i < col j then J (rectangleEdges row col h (i,j))
    else -J (rectangleEdges row col h (i,j))) + C (fun e => J e.val) i j

omit [DecidableEq Q] in
/-- Even after any deterministic Schur correction from the untouched
entries, the rectangle of a uniform alternating form has exactly the uniform
law on linear maps. The quantifiers allow `C` to depend on the chosen core
minor and all entries crossing it. -/
theorem corrected_fraction (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    [Fintype ((B → K) →ₗ[K] (Q → K))] (E : Finset ((B → K) →ₗ[K] (Q → K)))
    [DecidableEq ((B → K) →ₗ[K] (Q → K))] :
    ((univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card:ℝ) /
      Fintype.card (UpperPairs I → K) = (E.card:ℝ) / Fintype.card ((B → K) →ₗ[K] (Q → K)) := by
  classical
  let edges := rectangleEdges row col h
  let Extra := {e : UpperPairs I // e ∉ Set.range edges} → K
  let M := (B → K) →ₗ[K] (Q → K)
  let twist (o : Extra) : (Q × B → K) ≃ M :=
    (Equiv.piCongrRight (fun z : Q × B => signedShift (row z.1 < col z.2) (C o z.1 z.2))).trans
    ((Equiv.curry Q B K).trans Matrix.toLin'.toEquiv)
  let F : (UpperPairs I → K) ≃ M × Extra :=
    (coordinateSplit edges).trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongrRight twist).trans (Equiv.prodComm _ _)))
  have heq (J : UpperPairs I → K) : (F J).1 = (correctedRectangle row col h C J).toLin' := rfl
  have hcard : (univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card =
      (E ×ˢ (univ : Finset Extra)).card := by
    apply Finset.card_equiv F
    intro J
    simp [heq]
  have hdim : Fintype.card (UpperPairs I → K) = Fintype.card M * Fintype.card Extra := by
    simpa using Fintype.card_congr F
  rw [hcard, hdim, Finset.card_product, Finset.card_univ]
  push_cast
  have hExtra : (Fintype.card Extra : ℝ) ≠ 0 := by
    letI : Nonempty Extra := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_ne_zero (α := Extra)
  change _ / ((Fintype.card M : ℝ) * (Fintype.card Extra : ℝ)) = _ / (Fintype.card M : ℝ)
  rw [mul_div_mul_right _ _ hExtra]

end Alternating

/-- One assignment describes the query and added coordinates and the
correction determined by the entries outside that rectangle. -/
structure Assignment (K : Type*) (m : ℕ) where
  queries : ℕ
  added : ℕ
  threshold : ℕ
  row : Fin queries ↪ Fin m
  col : Fin added ↪ Fin m
  disjoint : ∀ i j, row i ≠ col j
  correction : ({e // e ∉ Set.range (rectangleEdges row col disjoint)} → K) →
    Matrix (Fin queries) (Fin added) K

end Nonadditivity.ListRecovery

end
end

section

/- CapacityGap.ChartCore -/
noncomputable section
namespace Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem restrict_nondegenerate {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    {W : Submodule K V} (hW : IsCompl W (LinearMap.ker B)) :
    (B.domRestrict₁₂ W W).Nondegenerate := by
  have href : (B.domRestrict₁₂ W W).IsRefl :=
    fun x y => hB.isRefl (W.subtype x) (W.subtype y)
  rw [href.nondegenerate_iff_separatingLeft]
  intro ⟨x,hx⟩ hz
  simp only [Submodule.mk_eq_zero]
  have hu : ∀ y ∈ W, B x y = 0 := by simpa [Subtype.forall] using! hz
  have hker : x ∈ LinearMap.ker B := by
    ext y
    obtain ⟨u,hu',v,hv,rfl⟩ : ∃ u ∈ W, ∃ v ∈ LinearMap.ker B, u+v=y := by
      rw [← Submodule.mem_sup, hW.sup_eq_top]
      exact Submodule.mem_top
    have hv0 : B v x = 0 := by rw [LinearMap.mem_ker.mp hv]; rfl
    have hv' := hB.isRefl v x hv0
    simp [hu u hu', hv']
  exact Submodule.disjoint_def.mp hW.disjoint x hx hker

/-- On an even-dimensional space over a field of odd characteristic, an
alternating form has even nullity. -/
theorem even_nullity {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    (h2 : (2:K) ≠ 0) (hV : Even (Module.finrank K V)) : Even (Module.finrank K (LinearMap.ker B)) := by
  classical
  obtain ⟨W,hW⟩ := (LinearMap.ker B).exists_isCompl
  let b := Module.finBasis K W
  let C := B.domRestrict₁₂ W W
  let A := LinearMap.toMatrix₂ b b C
  have hdet : A.det ≠ 0 := (LinearMap.nondegenerate_iff_det_ne_zero b).mp
    (restrict_nondegenerate hB hW.symm)
  have hsk : Aᵀ = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix₂_apply]
    change B (b j).val (b i).val = -B (b i).val (b j).val
    exact (hB.neg _ _).symm
  have hdW : Even (Module.finrank K W) := by
    by_contra! hodd
    have ho := Nat.not_even_iff_odd.mp hodd
    have hd : A.det = -A.det := by
      calc
        A.det = Aᵀ.det := (Matrix.det_transpose A).symm
        _ = _ := by rw [hsk, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul]
    apply hdet
    have hz : 2*A.det = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hz).resolve_left h2
  have hd := Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨v,hv⟩ := hV
  obtain ⟨w,hw⟩ := hdW
  exact ⟨v-w, by omega⟩

/-- Evaluate all radical equations except at one chosen pivot. -/
private def response {m : ℕ} (x : Fin m → K) (j : Fin m) :
    (UpperPairs (Fin m) → K) →+ ({i : Fin m // i ≠ j} → K) where
  toFun J i := ∑ t, x t * matrix J t i.val
  map_zero' := by
    ext i
    simp [matrix]
  map_add' J H := by
    ext i
    change (∑ t, x t * matrix (J+H) t i.val) = _ + _
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases lt_trichotomy t i.val with h|h|h
    · simp [matrix,h,mul_add]
    · simp [matrix,h]
    · simp [matrix,h,h.not_gt,mul_add, neg_add_rev, mul_neg]
      ring

private theorem response_onto {m : ℕ} (x : Fin m → K) {j : Fin m} (hj : x j ≠ 0) :
    Function.Surjective (response x j) := by
  intro y
  let J (e : UpperPairs (Fin m)) : K :=
    if ha : e.val.1 = j then y ⟨e.val.2, fun hz => (ne_of_lt e.property) (ha.trans hz.symm)⟩ / x j
    else if e.val.2 = j then -(y ⟨e.val.1,ha⟩ / x j) else 0
  refine ⟨J, funext fun i => ?_⟩
  change ∑ t, x t * matrix J t i.val = y i
  rw [sum_eq_single j]
  · have he : matrix J j i.val = y i / x j := by
      rcases lt_or_gt_of_ne i.property with h|h <;> simp [matrix, J, h, h.not_gt, i.property]
    rw [he]
    field_simp
  · intro t _ ht
    have he : matrix J t i.val = 0 := by
      rcases lt_trichotomy t i.val with h|h|h <;> simp_all [matrix,J,i.property]
    rw [he,mul_zero]
  · simp

private theorem kernel_test {m : ℕ} (J : UpperPairs (Fin m) → K) {x : Fin m → K}
    (hx : x ∈ LinearMap.ker (matrix J).toBilin') (j : Fin m) : response x j J = 0 := by
  ext i
  have hh := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single i.val 1)
  simpa [response, Matrix.toBilin'_apply, Pi.single_apply, mul_ite] using hh

/-- Each nonzero vector is in the radical of at most a `p^(1-m)` fraction
of the uniformly sampled alternating forms. -/
theorem fixed_vector_probability [Fintype K] [DecidableEq K] {m : ℕ}
    (x : Fin m → K) (hx : x ≠ 0) :
    ((univ.filter (fun J : UpperPairs (Fin m) → K =>
      x ∈ LinearMap.ker (matrix J).toBilin')).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → K) ≤ 1 / (Fintype.card K : ℝ)^(m-1) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hx
  let Z := ({0} : Finset ({i : Fin m // i ≠ j} → K))
  have h := ListRecovery.fraction_preimage (response x j) (response_onto x hj) Z
  have hsub : univ.filter (fun J : UpperPairs (Fin m) → K => x ∈ LinearMap.ker (matrix J).toBilin') ⊆
      univ.filter (fun J => response x j J ∈ Z) := by
    intro J hJ
    simpa [Z] using kernel_test J (mem_filter.mp hJ).2 j
  have hc : Fintype.card {i : Fin m // i ≠ j} = m-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  calc
    _ ≤ ((univ.filter (fun J => response x j J ∈ Z)).card:ℝ) /
        Fintype.card (UpperPairs (Fin m) → K) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
    _ = _ := by simpa [Z, hc] using h

/-- Singular forms in the independent upper-entry model. -/
def singular (K : Type*) [Field K] [Fintype K] (m : ℕ) : Finset (UpperPairs (Fin m) → K) := by
  classical
  exact univ.filter fun J => LinearMap.ker (matrix J).toBilin' ≠ ⊥

end Nonadditivity.ChartCore

end
end

section

/- CapacityGap.CoreCompletion -/
namespace Nonadditivity.CoreCompletion

open Finset Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Radical of the restriction, as a subspace of the ambient space. -/
def radical (B : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Submodule K V where
  carrier := {x | x ∈ S ∧ ∀ y ∈ S, B x y = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨S.add_mem hx hy,fun z hz => by simp [hx' z hz, hy' z hz]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨S.smul_mem c hx,fun z hz => by simp [hx' z hz]⟩

/-- A coordinate which pairs nontrivially with an old radical vector
strictly reduces the radical on enlargement. -/
private theorem enlarge {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsRefl)
    {S : Submodule K V} {u r : V} (hr : r ∈ radical B S) (hn : B r u ≠ 0) :
    radical B (S ⊔ K ∙ u) < radical B S := by
  let T := S ⊔ K ∙ u
  have hS : S ≤ T := le_sup_left
  have hu : u ∈ T := (le_sup_right : K ∙ u ≤ T) (mem_span_singleton_self u)
  refine lt_of_le_of_ne ?_ ?_
  · rintro x ⟨hx,horth⟩
    obtain ⟨s,hs,w,hw,rfl⟩ := mem_sup.mp hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    have hz := hB _ r (horth r (hS hr.1))
    have hc : c=0 := by
      have : c * B r u = 0 := by simpa [hr.2 s hs] using hz
      exact (mul_eq_zero.mp this).resolve_right hn
    subst c
    simp only [zero_smul, add_zero] at *
    exact ⟨hs,fun y hy => horth y (hS hy)⟩
  · intro he
    have mem' : r ∈ radical B T := he.symm ▸ hr
    exact hn (mem'.2 u hu)

/-- Span of the basis vectors with selected indices. -/
def maskSpan {ι : Type*} (b : Module.Basis ι K V) (s : Finset ι) : Submodule K V :=
  Submodule.span K (b '' (s : Set ι))

private theorem span_insert {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V)
    (s : Finset ι) (i : ι) : maskSpan b (insert i s) = maskSpan b s ⊔ K ∙ b i := by
  rw [maskSpan, maskSpan, coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Every mask can be enlarged to a nonsingular core by adding at most
the nullity of its restricted form. The ambient form and basis stay fixed
for all masks. -/
theorem completeMask {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional K V]
    (b : Module.Basis ι K V) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : B.IsRefl) (hn : B.SeparatingLeft) (s : Finset ι) :
    ∃ t : Finset ι, s ⊆ t ∧ radical B (maskSpan b t) = ⊥ ∧
      t.card ≤ s.card + Module.finrank K (radical B (maskSpan b s)) := by
  classical
  suffices allMasks : ∀ d (a : Finset ι), Module.finrank K (radical B (maskSpan b a)) = d →
      ∃ t : Finset ι, a ⊆ t ∧ radical B (maskSpan b t) = ⊥ ∧ t.card ≤ a.card + d by
    exact allMasks _ s rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha
    by_cases hz : radical B (maskSpan b a) = ⊥
    · exact ⟨a,Subset.rfl,hz,by omega⟩
    obtain ⟨r,hr,hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨i,hi⟩ : ∃ i, B r (b i) ≠ 0 := by
      by_contra! hzero
      have hmap : B r = 0 := b.ext (fun i => hzero i)
      exact hr0 (hn r (by simp [hmap]))
    have hnot : i ∉ a := fun hi' => hi (hr.2 _ (subset_span ⟨i,hi',rfl⟩))
    have plt := enlarge hB hr hi
    rw [← span_insert b a i] at plt
    have dec := Submodule.finrank_lt_finrank_of_lt plt
    rw [ha] at dec
    obtain ⟨t,hsub,ht,htcard⟩ := ih _ dec (insert i a) rfl
    refine ⟨t,(subset_insert i a).trans hsub,ht,?_⟩
    rw [card_insert_of_notMem hnot] at htcard
    omega

end Nonadditivity.CoreCompletion

end

section

/- CapacityGap.SchurRectangle -/
noncomputable section
namespace Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- The full query-by-added rectangle after projection off the core. -/
def schur (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (J : UpperPairs ι → K) : Matrix R A K :=
  (matrix J).submatrix row col -
    (matrix J).submatrix row core * ((matrix J).submatrix core core)⁻¹ * (matrix J).submatrix core col

/-- The correction can be formed entirely using the entries outside the query-by-added block. -/
def correction (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (o : {e // e ∉ Set.range (rectangleEdges row col h)} → K) : Matrix R A K := by
  classical
  let H (e : UpperPairs ι) := if he : e ∉ Set.range (rectangleEdges row col h) then o ⟨e,he⟩ else 0
  exact -((matrix H).submatrix row core * ((matrix H).submatrix core core)⁻¹ * (matrix H).submatrix core col)

omit [Fintype ι] [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
private theorem outside (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j)
    (i : S) (e : UpperPairs ι) (he : e.val.1 = core i ∨ e.val.2 = core i) :
    e ∉ Set.range (rectangleEdges row col h) := by
  rintro ⟨⟨r,c⟩,rfl⟩
  simp only [dv_rect] at he
  split_ifs at he with hrc
  · rcases he with he|he
    · exact hr i r he.symm
    · exact hc i c he.symm
  · rcases he with he|he
    · exact hc i c he.symm
    · exact hr i r he.symm

omit [Fintype ι] [DecidableEq R] [DecidableEq A] in
/-- The actual signed upper-coordinate Schur complement equals the tested
corrected rectangle. Singular core minors are allowed by the matrix inverse
convention; the geometric application uses nonsingular ones. -/
theorem corrected_eq (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j) (J : UpperPairs ι → K) :
    correctedRectangle row col h (correction row col core h) J = schur row col core J := by
  classical
  let E := Set.range (rectangleEdges row col h)
  let H (e : UpperPairs ι) := if e ∉ E then J e else 0
  have same (i j : ι) (w : ∃ v, i = core v ∨ j = core v) : matrix H i j = matrix J i j := by
    rcases w with ⟨v,hv⟩
    rcases lt_trichotomy i j with hij|hij|hij
    · have he := outside row col core h hr hc v ⟨(i,j),hij⟩ hv
      change ⟨(i,j),hij⟩ ∉ E at he
      simp only [matrix,dif_pos hij,H,if_pos he]
    · simp [matrix,hij]
    · have he := outside row col core h hr hc v ⟨(j,i),hij⟩ hv.symm
      change ⟨(j,i),hij⟩ ∉ E at he
      simp only [matrix,dif_neg hij.not_gt,dif_pos hij,H,if_pos he]
  have hrc : (matrix H).submatrix row core = (matrix J).submatrix row core :=
    Matrix.ext fun _ j => same _ _ ⟨j,Or.inr rfl⟩
  have hcc : (matrix H).submatrix core core = (matrix J).submatrix core core :=
    Matrix.ext fun i _ => same _ _ ⟨i,Or.inl rfl⟩
  have hca : (matrix H).submatrix core col = (matrix J).submatrix core col :=
    Matrix.ext fun i _ => same _ _ ⟨i,Or.inl rfl⟩
  ext i j
  change (if row i < col j then J (rectangleEdges row col h (i,j))
      else -J (rectangleEdges row col h (i,j))) + _ = _
  have he : correction row col core h (fun e => J e.val) =
      -((matrix H).submatrix row core * ((matrix H).submatrix core core)⁻¹ * (matrix H).submatrix core col) := by
    rfl
  rw [he,hrc,hcc,hca]
  by_cases hh : row i < col j
  · simp [dv_rect,schur,hh,matrix,sub_eq_add_neg]
  · have hh' := lt_of_le_of_ne (le_of_not_gt hh) (h i j).symm
    simp [dv_rect,schur,hh,hh',matrix,sub_eq_add_neg]

/-- Four colors encode the core, added, query, and unused coordinates. -/
def positions {m : ℕ} (a : Fin m → Fin 4) (c : Fin 4) : Finset (Fin m) :=
  univ.filter fun i => a i=c

private def enumerate {m : ℕ} (a : Fin m → Fin 4) (c : Fin 4) :
    Fin (positions a c).card ↪ Fin m := ((positions a c).orderEmbOfFin rfl).toEmbedding

private theorem enumerate_apart {m : ℕ} (a : Fin m → Fin 4) {c d : Fin 4} (h : c≠d)
    (i : Fin (positions a c).card) (j : Fin (positions a d).card) :
    enumerate a c i ≠ enumerate a d j := by
  intro he
  have hc := (mem_filter.mp ((positions a c).orderEmbOfFin_mem rfl i)).2
  have hd := (mem_filter.mp ((positions a d).orderEmbOfFin_mem rfl j)).2
  change a (enumerate a c i) = c at hc
  change a (enumerate a d j) = d at hd
  exact h (hc.symm.trans ((congrArg a he).trans hd))

/-- The tested list-recovery assignment for the actual Schur complement,
with the exact ceiling of the agreement threshold. -/
def scheme (K : Type*) [Field K] {m : ℕ} (a : Fin m → Fin 4) : Assignment K m where
  queries := (positions a 2).card
  added := (positions a 1).card
  threshold := ⌈(9:ℝ)/100*(positions a 2).card⌉₊
  row := enumerate a 2
  col := enumerate a 1
  disjoint := enumerate_apart a (by decide : (2:Fin 4) ≠ 1)
  correction := correction (enumerate a 2) (enumerate a 1) (enumerate a 0) (enumerate_apart a (by decide))

/-- The broadcast correction in the four-color scheme evaluates to the
full Schur complement of the realized form on those same three sets. -/
theorem scheme_correct {m : ℕ} (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → K) :
    correctedRectangle (scheme K a).row (scheme K a).col (scheme K a).disjoint (scheme K a).correction J =
    schur (enumerate a 2) (enumerate a 1) (enumerate a 0) J :=
  corrected_eq _ _ _ _ (enumerate_apart a (by decide)) (enumerate_apart a (by decide)) _

/-- The full set of colorings obeying the row and column bounds. -/
def regular (p m : ℕ) : Finset (Fin m → Fin 4) := by
  classical
  exact univ.filter fun a => (48:ℝ)/100*m ≤ (positions a 2).card ∧
    ((positions a 1).card:ℝ)*Real.log (p:ℝ) ≤ (78:ℝ)/10*m

end Nonadditivity.SchurRectangle

end
end

section

/- CapacityGap.SchurProjection -/
noncomputable section
namespace Nonadditivity.SchurProjection
open Finset ChartCore RandomForm
open scoped Matrix Classical
variable {K I S Q A : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

def coreSpan (core : S ↪ I) : Submodule K (I → K) :=
  Submodule.span K (Set.range (fun s : S => Pi.single (core s) (1:K)))

omit [DecidableEq S] in
/-- The core span agrees with the mask span used by the completion theorem. -/
theorem coreSpan_eq (core : S ↪ I) : coreSpan (K:=K) core =
    CoreCompletion.maskSpan (Pi.basisFun K I) (univ.image core) := by
  classical
  unfold coreSpan CoreCompletion.maskSpan
  congr 1
  ext x
  simp [Pi.basisFun_apply,Set.mem_range,Set.mem_image]
/-- Coefficients of the correction in the selected core. -/
def coefficients (J : UpperPairs I → K) (core : S ↪ I) : Matrix S I K :=
  ((matrix J).submatrix core core)⁻¹ * (matrix J).submatrix core id

def projected (J : UpperPairs I → K) (core : S ↪ I) (i : I) : I → K :=
  Pi.single i 1 - ∑ s, coefficients J core s i • Pi.single (core s) 1

/-- Coordinate completion makes the matrix minor used in the explicit Schur inverse invertible. -/
theorem minor_isUnit (J : UpperPairs I → K) (core : S ↪ I) (h₂ : (2:K)≠0)
    (hr : CoreCompletion.radical (matrix J).toBilin' (coreSpan core)=⊥) :
    IsUnit ((matrix J).submatrix core core).det := by
  classical
  apply isUnit_iff_ne_zero.mpr
  apply Matrix.nondegenerate_iff_det_ne_zero.mp
  apply Matrix.nondegenerate_toBilin'_iff.mp
  have hleft : (((matrix J).submatrix core core).toBilin').SeparatingLeft := by
    intro x hx
    let v : I → K := ∑ s, x s • Pi.single (core s) 1
    have hv : v ∈ coreSpan core :=
      Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩))
    have hz (s : S) : (matrix J).toBilin' v (Pi.single (core s) 1)=0 := by
      have h := hx (Pi.single s 1)
      have hh : (∑ c, x c * matrix J (core c) (core s)) = 0 := by
        simpa [Matrix.toBilin'_apply,Pi.single_apply,mul_ite] using h
      simp only [v,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Matrix.toBilin'_single,smul_eq_mul]
      exact hh
    have spanKer : coreSpan core ≤ LinearMap.ker ((matrix J).toBilin' v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact hz s
    have hrad : v ∈ CoreCompletion.radical (matrix J).toBilin' (coreSpan core) :=
      ⟨hv,fun y hy => LinearMap.mem_ker.mp (spanKer hy)⟩
    have hvz : v=0 := by rwa [hr] at hrad
    funext s
    have hh := congrFun hvz (core s)
    simpa [v,Finset.sum_apply,Pi.single_apply,mul_ite,core.injective.eq_iff] using hh
  exact (ChartCore.submatrix_isAlt J core h₂).isRefl.nondegenerate_iff_separatingLeft.mpr hleft

private theorem entry (J : UpperPairs I → K) (core : S ↪ I) (i j : I) :
    (matrix J).toBilin' (Pi.single i 1) (projected J core j) =
    matrix J i j - ∑ s, matrix J i (core s) * coefficients J core s j := by
  simp [projected,map_sum,mul_comm]

theorem core_zero (J : UpperPairs I → K) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (s : S) (i : I) :
    (matrix J).toBilin' (Pi.single (core s) 1) (projected J core i)=0 := by
  rw [entry,sub_eq_zero]
  have h := Matrix.mul_nonsing_inv_cancel_left ((matrix J).submatrix core core) ((matrix J).submatrix core id) hi
  exact (congrFun (congrFun h s) i).symm

theorem projected_mem (J : UpperPairs I → K) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (i : I) :
    projected J core i ∈ (matrix J).toBilin'.orthogonal (coreSpan core) := by
  have hs : coreSpan core ≤ LinearMap.ker ((matrix J).toBilin'.flip (projected J core i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact core_zero J core hi s i
  exact fun _ hy => LinearMap.mem_ker.mp (hs hy)

omit [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] in
/-- The bilinear pairing of orthogonally projected query and added coordinates
is exactly the matrix appearing in the list-recovery theorem. -/
theorem residual_pairing (J : UpperPairs I → K) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (row : Q ↪ I) (col : A ↪ I) (i : Q) (j : A) :
    (matrix J).toBilin' (projected J core (row i)) (projected J core (col j)) =
    SchurRectangle.schur row col core J i j := by
  have hh : (matrix J).toBilin' (projected J core (row i)) (projected J core (col j)) =
      (matrix J).toBilin' (Pi.single (row i) 1) (projected J core (col j)) := by
    conv_lhs => rw [projected]
    simp [map_sum,core_zero J core hi]
  rw [hh,entry]
  simp only [SchurRectangle.schur,Matrix.mul_assoc,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.mul_apply,coefficients,id_eq]

end Nonadditivity.SchurProjection

end
end

section

/- CapacityGap.ChartWords -/
noncomputable section
namespace Nonadditivity.ChartWords
open Finset RandomForm SchurProjection
open scoped Matrix Classical
variable {K I S A Q : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- Encode a word by the corresponding displacement along the projected
added coordinates. -/
def encode (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I) : (A → K) →ₗ[K] (I → K) where
  toFun x := ∑ j, x j • projected J core (col j)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

omit [Fintype I] in
theorem coordinate (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (disjoint : ∀ s a, core s ≠ col a) (x : A → K) (a : A) :
    encode J core col x (col a) = x a := by
  have h (i : A) : projected J core (col i) (col a) = if a=i then 1 else 0 := by
    simp [projected,Finset.sum_apply,Pi.single_apply,col.injective.eq_iff,
      fun s => (disjoint s a).symm]
  change (∑ i, x i • projected J core (col i)) (col a) = x a
  simp [Finset.sum_apply,h,mul_ite]

omit [Fintype I] in
/-- Coordinates at the added sites recover the label even if their
restricted pairing is degenerate. -/
theorem injective (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (disjoint : ∀ s a, core s ≠ col a) : Function.Injective (encode J core col) := by
  intro x y h
  funext a
  rw [←coordinate J core col disjoint x a,←coordinate J core col disjoint y a,h]

omit [DecidableEq A] in
theorem residual_support (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) :
    LinearMap.range (encode J core col) ≤ (ChartCore.matrix J).toBilin'.orthogonal (coreSpan core) := by
  rintro _ ⟨x,rfl⟩
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (projected_mem J core hi (col j)))

/-- The scalar commutator tested by query i is exactly the i-th output of
the same Schur linear map on the list-recovery word x. -/
theorem test (J : UpperPairs I → K) (core : S ↪ I) (row : Q ↪ I) (col : A ↪ I)
    (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) (i : Q) (x : A → K) :
    (ChartCore.matrix J).toBilin' (projected J core (row i)) (encode J core col x) =
      (SchurRectangle.schur row col core J).toLin' x i := by
  simp [encode, map_sum,residual_pairing J core hi row col,Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct,mul_comm]

end Nonadditivity.ChartWords

end
end

section

/- CapacityGap.NonadditiveForm -/
noncomputable section
namespace Nonadditivity.NonadditiveForm
open Finset
open scoped Classical

/-- Counting only nonzero radical vectors gives the manuscript's singular
fraction \(p/(p^2-1)\) in every positive even dimension. -/
theorem singular_fraction {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (even : Even m) (two : (2 : ZMod p) ≠ 0) :
    ((ChartCore.singular (ZMod p) m).card : ℝ) /
      Fintype.card (RandomForm.UpperPairs (Fin m) → ZMod p) ≤ (p : ℝ) / ((p : ℝ)^2 - 1) := by
  classical
  let Form := RandomForm.UpperPairs (Fin m) → ZMod p
  let Word := Fin m → ZMod p
  let C : ℝ := Fintype.card Form
  let R (J : Form) := LinearMap.ker (ChartCore.matrix J).toBilin'
  let rad (J : Form) : Finset Word := univ.filter fun x => x ∈ R J
  let hits (x : Word) : Finset Form := univ.filter fun J => x ∈ R J
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have exchange : (∑ J : Form, ((rad J).card : ℝ)/C) =
      ∑ x : Word, ((hits x).card : ℝ)/C := by
    rw [← sum_div, ← sum_div]
    congr 1
    simp only [rad, hits, Finset.natCast_card_filter]
    exact Finset.sum_comm
  have point (x : Word) : ((hits x).card : ℝ)/C ≤ 1/(p : ℝ)^(m-1) + (if x=0 then 1 else 0) := by
    by_cases hz : x = 0
    · simp [hz, hits, C, hC.ne', Nat.cast_nonneg]
    · rw [if_neg hz, add_zero]
      simpa only [ZMod.card] using ChartCore.fixed_vector_probability x hz
  have upper : (∑ J : Form, ((rad J).card : ℝ)/C) ≤ (p : ℝ) + 1 := by
    rw [exchange]
    apply (sum_le_sum (fun x _ => point x)).trans
    have hpPow : (p : ℝ)^m = (p : ℝ)^(m-1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have one : (∑ x : Word, if x=0 then (1:ℝ) else 0) = 1 := by
      change (∑ x : Fin m → ZMod p, if x=0 then (1:ℝ) else 0) = 1
      simp
    rw [sum_add_distrib, one, sum_const, card_univ, nsmul_eq_mul]
    simp only [Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, hpPow]
    field_simp
    exact le_rfl
  have card_rad (J : Form) : (rad J).card = Fintype.card (R J) := by
    rw [Fintype.card_of_subtype (rad J)]
    simp [rad]
  have lower (J : Form) :
      1 + (if J ∈ ChartCore.singular (ZMod p) m then (p : ℝ)^2 - 1 else 0) ≤
      ((rad J).card : ℝ) := by
    split_ifs with hJ
    · have nz : R J ≠ ⊥ := (mem_filter.mp hJ).2
      have pos : Module.finrank (ZMod p) (R J) ≠ 0 :=
        fun he => nz (Submodule.finrank_eq_zero.mp he)
      have ev := ChartCore.even_nullity (ChartCore.matrix_isAlt J two) two
        (by simpa [Word] using even : Even (Module.finrank (ZMod p) Word))
      change Even (Module.finrank (ZMod p) (R J)) at ev
      obtain ⟨k, eq⟩ := ev
      have rank : 2 ≤ Module.finrank (ZMod p) (R J) := by omega
      rw [card_rad, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      have bound := Nat.pow_le_pow_right (Fact.out : p.Prime).pos rank
      simpa only [add_sub_cancel, Nat.cast_pow] using (Nat.cast_le.mpr bound : ((p^2 : ℕ) : ℝ) ≤ _)
    · rw [card_rad, add_zero]
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (R J))
  have sum_lower := (Finset.sum_le_sum (s := Finset.univ) fun J _ =>
    div_le_div_of_nonneg_right (lower J) hC.le).trans upper
  rw [← sum_div, sum_add_distrib, ← sum_filter] at sum_lower
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter] at sum_lower
  change (C + _)/C ≤ (p : ℝ)+1 at sum_lower
  change _ / C ≤ _
  apply (le_div_iff₀ (by nlinarith : (0 : ℝ) < (p : ℝ)^2 - 1)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hC).2
  linarith only [(div_le_iff₀ hC).mp sum_lower]

end Nonadditivity.NonadditiveForm

end
end

section

/- CapacityGap.PrincipalMinor -/
noncomputable section
namespace Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

/-- Radical in the coordinates actually belonging to the mask. -/
def restrictedRad (J : UpperPairs ι → K) (s : Finset ι) : Submodule K (s → K) :=
  LinearMap.ker ((matrix J).submatrix Subtype.val Subtype.val : Matrix s s K).toBilin'

/-- A subrectangle whose two sets of coordinates can be prescribed jointly
on the radical of the restriction. -/
def HasPivots (J : UpperPairs ι → K) (s : Finset ι) (a b : Finset s) : Prop :=
  Function.Surjective (fun x : restrictedRad J s =>
    ((fun i : a => x.val i.val), (fun j : b => x.val j.val)))

private def coord {s : Finset ι} (a : Finset s) : a ↪ ι :=
  ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

omit [Fintype ι] [LinearOrder ι] in
private theorem apart {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (i : a) (j : b) : coord a i ≠ coord b j := by
  intro he
  have h : i.val = j.val := Subtype.ext he
  exact Finset.disjoint_left.mp hab i.property (h ▸ j.property)

omit [Fintype ι] in
private theorem edge_outside {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {u v : s} (huv : u.val < v.val)
    (h : ¬((u ∈ a ∧ v ∈ b) ∨ (u ∈ b ∧ v ∈ a))) :
    (⟨(u.val,v.val),huv⟩ : UpperPairs ι) ∉ Set.range (rectangleEdges (coord a) (coord b) (apart hab)) := by
  rintro ⟨⟨i,j⟩, he⟩
  have he' := congrArg Subtype.val he
  simp only [dv_rect] at he'
  split_ifs at he' with hz
  · have h₁ : i.val = u := Subtype.ext (congrArg Prod.fst he')
    have h₂ : j.val = v := Subtype.ext (congrArg Prod.snd he')
    exact h (.inl ⟨h₁ ▸ i.property,h₂ ▸ j.property⟩)
  · have h₁ : j.val = u := Subtype.ext (congrArg Prod.fst he')
    have h₂ : i.val = v := Subtype.ext (congrArg Prod.snd he')
    exact h (.inr ⟨h₁ ▸ j.property,h₂ ▸ i.property⟩)

omit [Fintype ι] in
/-- Two alternating forms with the same complementary entries and a full
radical projection on the same disjoint sets must coincide. -/
theorem unique_completion {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {J H : UpperPairs ι → K} (h₂ : (2:K) ≠ 0)
    (hJ : HasPivots J s a b) (hH : HasPivots H s a b)
    (hfree : ∀ e ∉ Set.range (rectangleEdges (coord a) (coord b) (apart hab)), J e = H e) :
    J = H := by
  classical
  have same (u v : s) (h : ¬((u ∈ a ∧ v ∈ b) ∨ (u ∈ b ∧ v ∈ a))) :
      matrix J u.val v.val = matrix H u.val v.val := by
    rcases lt_trichotomy u.val v.val with huv | huv | huv
    · simp [matrix,huv,hfree _ (edge_outside hab huv h)]
    · simp [matrix,huv]
    · have hh : ¬((v ∈ a ∧ u ∈ b) ∨ (v ∈ b ∧ u ∈ a)) := by tauto
      simp [matrix,huv,huv.not_gt,hfree _ (edge_outside hab huv hh)]
  have inside (i : a) (j : b) : matrix J (coord a i) (coord b j) = matrix H (coord a i) (coord b j) := by
    obtain ⟨x,hx⟩ := hJ (Pi.single i 1,0)
    obtain ⟨y,hy⟩ := hH (0,Pi.single j 1)
    have hxA (u : a) := congrFun (congrArg Prod.fst hx) u
    have hxB (u : b) := congrFun (congrArg Prod.snd hx) u
    have hyA (u : a) := congrFun (congrArg Prod.fst hy) u
    have hyB (u : b) := congrFun (congrArg Prod.snd hy) u
    have xJ := LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y.val
    have yH := LinearMap.congr_fun (LinearMap.mem_ker.mp y.property) x.val
    have halt := submatrix_isAlt H (Subtype.val : s → ι) h₂
    have xH := halt.isRefl y.val x.val yH
    have hz : (∑ u, ∑ v, x.val u * (matrix J u.val v.val - matrix H u.val v.val) * y.val v) = 0 := by
      simp only [Matrix.toBilin'_apply, Matrix.submatrix_apply, LinearMap.zero_apply] at xJ xH
      simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,xJ,xH,sub_self]
    have term (u v : s) : x.val u * (matrix J u.val v.val - matrix H u.val v.val) * y.val v =
        if u = i.val then if v=j.val then matrix J (coord a i) (coord b j) - matrix H (coord a i) (coord b j)
        else 0 else 0 := by
      by_cases ha : u∈a ∧ v∈b
      · obtain ⟨hu,hv⟩ := ha
        have xx := hxA ⟨u,hu⟩
        have yy := hyB ⟨v,hv⟩
        change x.val u = (Pi.single i 1 : a → K) ⟨u,hu⟩ at xx
        change y.val v = (Pi.single j 1 : b → K) ⟨v,hv⟩ at yy
        rw [xx,yy]
        by_cases hui : u=i.val
        · subst u
          by_cases hvj : v=j.val
          · subst v
            first | rfl | simp <;> rfl
          · have hj' : (⟨v,hv⟩:b) ≠ j := fun h => hvj (congrArg Subtype.val h)
            simp [hvj,hj']
        · have hi' : (⟨u,hu⟩:a) ≠ i := fun h => hui (congrArg Subtype.val h)
          simp [hui,hi']
      · have hn : u ≠ i.val ∨ v ≠ j.val := by
          by_contra! h
          exact ha ⟨h.1 ▸ i.property,h.2 ▸ j.property⟩
        by_cases hb : u∈b ∧ v∈a
        · have hu := hxB ⟨u,hb.1⟩
          change x.val u = 0 at hu
          rcases hn with hn|hn <;> simp [hu,hn]
        · have he := same u v (by tauto)
          rcases hn with hn|hn <;> simp [he,hn]
    simp_rw [term] at hz
    simpa using sub_eq_zero.mp (by simpa using hz :
      matrix J (coord a i) (coord b j) - matrix H (coord a i) (coord b j) = 0)
  funext e
  by_cases he : e ∈ Set.range (rectangleEdges (coord a) (coord b) (apart hab))
  · obtain ⟨⟨i,j⟩,rfl⟩ := he
    have hv := inside i j
    by_cases hh : coord a i < coord b j
    · simpa [dv_rect,hh,matrix] using! hv
    · have hh' := lt_of_le_of_ne (le_of_not_gt hh) (apart hab i j).symm
      simpa [dv_rect,hh,hh',matrix] using! hv
  · exact hfree e he

/-- Counting completions gives a uniform bound for each prescribed pair
of pivot sets, without counting subspaces over the ground field. -/
theorem pivot_fraction [Fintype K] {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (h₂ : (2:K) ≠ 0) :
    ((univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)).card : ℝ) /
      Fintype.card (UpperPairs ι → K) ≤ 1/(Fintype.card K : ℝ)^(a.card*b.card) := by
  classical
  let edges := rectangleEdges (coord a) (coord b) (apart hab)
  let Extra := {e : UpperPairs ι // e ∉ Set.range edges} → K
  let forms := univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)
  let get (J : forms) : Extra := fun e => J.val e.val
  have inj : Function.Injective get := by
    intro J H he
    apply Subtype.ext
    exact unique_completion hab h₂ (mem_filter.mp J.property).2 (mem_filter.mp H.property).2
      (fun e he' => congrFun he ⟨e,he'⟩)
  have hcard : forms.card ≤ Fintype.card Extra := by simpa using Fintype.card_le_of_injective get inj
  have hdim : Fintype.card (UpperPairs ι → K) =
      Fintype.card K ^ (a.card*b.card) * Fintype.card Extra := by
    simpa [Extra] using Fintype.card_congr (coordinateSplit (A:=K) edges)
  letI : Nonempty Extra := ⟨fun _ => 0⟩
  have hE : (0:ℝ) < Fintype.card Extra := by exact_mod_cast Fintype.card_pos
  change (forms.card:ℝ) / _ ≤ _
  rw [hdim]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (Fintype.card Extra : ℝ) * (Fintype.card K : ℝ)^(a.card*b.card) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

omit [Fintype ι] in
/-- A radical of dimension at least twice k has two disjoint sets of k
coordinates on which it can simultaneously interpolate arbitrary values. -/
theorem pivots_of_large_rad (J : UpperPairs ι → K) (s : Finset ι) (k : ℕ)
    (h : 2*k ≤ Module.finrank K (restrictedRad J s)) :
    ∃ a b : Finset s, Disjoint a b ∧ a.card=k ∧ b.card=k ∧ HasPivots J s a b := by
  classical
  obtain ⟨T,hT,_,honto⟩ := Enumerator.information_set (restrictedRad J s)
  obtain ⟨a,ha,ha'⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
  obtain ⟨b,hb,hb'⟩ := Finset.exists_subset_card_eq (show k ≤ (T \ a).card by
    rw [Finset.card_sdiff_of_subset ha]; omega)
  have hab : Disjoint a b := Finset.disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hb hi')).2 hi
  refine ⟨a,b,hab,ha',hb',?_⟩
  intro ⟨x,y⟩
  let z (i : T) : K := if hi : i.val ∈ a then x ⟨i.val,hi⟩
    else if hj : i.val ∈ b then y ⟨i.val,hj⟩ else 0
  obtain ⟨v,hv⟩ := honto z
  refine ⟨v, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · have hv' := congrFun hv ⟨i.val,ha i.property⟩
    simpa [z,i.property] using hv'
  · have hj : j.val ∉ a := fun h => Finset.disjoint_left.mp hab h j.property
    have hv' := congrFun hv ⟨j.val,(mem_sdiff.mp (hb j.property)).1⟩
    simpa [z,j.property,hj] using hv'

private theorem unionMass {α F : Type*} [DecidableEq F] (C : ℝ) (hC : 0 ≤ C)
    (A : Finset α) (X : α → Finset F) {r : ℝ}
      (h : ∀ a ∈ A, ((X a).card : ℝ)/C ≤ r) :
      ((A.biUnion X).card : ℝ)/C ≤ A.card*r := by
  calc
      _ ≤ (↑(∑ a ∈ A, (X a).card) : ℝ)/C := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le (s:=A) (t:=X)) hC
      _ = ∑ a ∈ A, ((X a).card:ℝ)/C := by rw [Nat.cast_sum,sum_div]
      _ ≤ ∑ _a ∈ A, r := sum_le_sum h
      _ = _ := by simp

/-- One exceptional event works for every mask of the sampled form.
The bound counts masks and pairs of pivot sets with a coarse factor 8^m. -/
theorem simultaneous_nullity [Fintype K] (k : ℕ) (h₂ : (2:K) ≠ 0) :
    ∃ G : Finset (UpperPairs ι → K),
      (Gᶜ.card : ℝ) / Fintype.card (UpperPairs ι → K) ≤
        (8:ℝ)^(Fintype.card ι)/(Fintype.card K : ℝ)^(k*k) ∧
      ∀ J ∈ G, ∀ s : Finset ι, Module.finrank K (restrictedRad J s) < 2*k := by
  classical
  let F := UpperPairs ι → K
  let C : ℝ := Fintype.card F
  let P : ℝ := Fintype.card K
  let n := Fintype.card ι
  let valid (s : Finset ι) := univ.filter (fun ab : Finset s × Finset s =>
    Disjoint ab.1 ab.2 ∧ ab.1.card=k ∧ ab.2.card=k)
  let hits (s : Finset ι) (ab : Finset s × Finset s) : Finset F :=
    univ.filter fun J => HasPivots J s ab.1 ab.2
  let bad (s : Finset ι) := (valid s).biUnion (hits s)
  let allbad := univ.biUnion bad
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have localMass (s : Finset ι) : ((bad s).card : ℝ)/C ≤ (4:ℝ)^n*(1/P^(k*k)) := by
    have single (ab : Finset s × Finset s) (hab : ab ∈ valid s) :
        ((hits s ab).card:ℝ)/C ≤ 1/P^(k*k) := by
      obtain ⟨hd,ha,hb⟩ := (mem_filter.mp hab).2
      have hx := pivot_fraction (K:=K) hd h₂
      rw [ha,hb] at hx
      exact hx
    have size : (valid s).card ≤ 4^n := by
      calc
        _ ≤ Fintype.card (Finset s × Finset s) := (valid s).card_le_univ
        _ = 4^s.card := by simp [Fintype.card_finset, ← mul_pow]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) s.card_le_univ
    have size' : ((valid s).card:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast size
    have first := unionMass C hC (valid s) (hits s) (r:=1/P^(k*k)) single
    have second := mul_le_mul_of_nonneg_right size' (show 0 ≤ 1/P^(k*k) by positivity)
    exact first.trans second
  refine ⟨allbadᶜ,?_,?_⟩
  · rw [compl_compl]
    change ((allbad.card:ℝ)/C) ≤ (8:ℝ)^n/P^(k*k)
    have first := unionMass C hC (univ : Finset (Finset ι)) bad (r:=(4:ℝ)^n*(1/P^(k*k)))
      (fun s _ => localMass s)
    have factor : ((univ : Finset (Finset ι)).card:ℝ) * ((4:ℝ)^n*(1/P^(k*k))) =
        (8:ℝ)^n/P^(k*k) := by
      norm_num [Fintype.card_finset,n, ← mul_assoc, ← mul_pow,div_eq_mul_inv]
    exact first.trans_eq factor
  · intro J hJ s
    by_contra! h
    obtain ⟨a,b,hab,ha,hb,hp⟩ := pivots_of_large_rad J s k h
    exact mem_compl.mp hJ (mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr
      ⟨(a,b), mem_filter.mpr ⟨mem_univ _,hab,ha,hb⟩, mem_filter.mpr ⟨mem_univ _,hp⟩⟩⟩)

end Nonadditivity.PrincipalMinor

end
end

section

/- CapacityGap.WeylBasis -/
noncomputable section
namespace Nonadditivity.WeylBasis
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d]

variable (B : LinearMap.BilinForm (ZMod p) V) (W : V → Matrix d d ℂ)
    (ha : B.IsAlt)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v)=(W v)ᴴ)
    (htr : ∀ v, (W v).trace = if v=0 then (Fintype.card d : ℂ) else 0)

include ha hm hadj in
omit [Fintype V] [DecidableEq V] [Nonempty d] in
/-- Multiplication by the opposite displacement is the inverse. -/
theorem unitary (hz : W 0 = 1) (v : V) : W v ∈ _root_.unitary (Matrix d d ℂ) := by
  apply Unitary.mem_iff.mpr
  change (W v)ᴴ * W v = 1 ∧ W v * (W v)ᴴ=1
  rw [← hadj,hm,hm]
  simp [ha v,hz]

include ha hm hadj htr in
omit [Fintype V] [DecidableEq d] [Nonempty d] in
/-- Trace inner products vanish off the equal displacement pair. -/
theorem orthogonal (v w : V) : ((W v)ᴴ * W w).trace =
    if w=v then (Fintype.card d:ℂ) else 0 := by
  rw [←hadj,hm,Matrix.trace_smul,htr]
  by_cases h : w=v
  · simp [h,ha v]
  · have hn : -v+w ≠ 0 := fun e => h (neg_add_eq_zero.mp e).symm
    simp [h,hn]

include ha hm hadj htr in
/-- Orthogonality proves independence, with no rank assumption beyond a nonempty register. -/
theorem independent : LinearIndependent ℂ W := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have h := congrArg (fun M : Matrix d d ℂ => ((W v)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,orthogonal B W ha hm hadj htr,Matrix.trace_zero,mul_ite,mul_zero] at h
  simpa using h

include ha hm hadj htr in
/-- A physical realization with |V|=d² is a basis of the entire matrix algebra. -/
theorem spans (hdim : Fintype.card V=Fintype.card d*Fintype.card d) :
    Submodule.span ℂ (Set.range W)=⊤ := by
  apply (independent B W ha hm hadj htr).span_eq_top_of_card_eq_finrank
  simpa [Module.finrank_matrix] using hdim

end Nonadditivity.WeylBasis

end
end

section

/- CapacityGap.WeylEquivalence -/
noncomputable section
namespace Nonadditivity.WeylEquivalence
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d e : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]

/-- Agreement on a Weyl basis determines a star-algebra equivalence of
the entire physical matrix algebras. -/
theorem equivalent (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt)
    (W : V → Matrix d d ℂ) (Y : V → Matrix e e ℂ)
    (hz : W 0 = 1) (hz' : Y 0=1)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w))
    (hm' : ∀ v w, Y v * Y w = ZMod.stdAddChar (B v w/2) • Y (v+w))
    (haW : ∀ v, W (-v)=(W v)ᴴ) (haY : ∀ v, Y (-v)=(Y v)ᴴ)
    (ht : ∀ v, (W v).trace = if v=0 then (Fintype.card d:ℂ) else 0)
    (ht' : ∀ v, (Y v).trace = if v=0 then (Fintype.card e:ℂ) else 0)
    (hd : Fintype.card V = Fintype.card d*Fintype.card d)
    (he : Fintype.card V = Fintype.card e*Fintype.card e) :
    ∃ F : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ, ∀ v, F (W v) = Y v := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B W ha hm haW ht)
    (by simpa [Module.finrank_matrix] using hd)
  let c := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B Y ha hm' haY ht')
    (by simpa [Module.finrank_matrix] using he)
  let f := b.equiv c (Equiv.refl V)
  have map (v : V) : f (W v)=Y v := by
    have hb : (b : V → Matrix d d ℂ) = W := coe_basisOfLinearIndependentOfCardEqFinrank ..
    have hc : (c : V → Matrix e e ℂ) = Y := coe_basisOfLinearIndependentOfCardEqFinrank ..
    have direct : f (b v) = c v := by simp only [f,Module.Basis.equiv_apply,Equiv.refl_apply]
    exact (congrArg f (congrFun hb v).symm).trans (direct.trans (congrFun hc v))
  have mem (x : Matrix d d ℂ) : x ∈ Submodule.span ℂ (Set.range W) := by
    rw [WeylBasis.spans B W ha hm haW ht hd]
    exact Submodule.mem_top
  have right (v : V) (y : Matrix d d ℂ) : f (W v*y) = Y v * f y := by
    induction mem y using Submodule.span_induction with
    | mem y h =>
      obtain ⟨w,rfl⟩ := h
      rw [hm,map_smul,map,map,hm']
    | zero => simp
    | add x y hx hy ix iy => simp [mul_add,ix,iy]
    | smul r y hy iy => simp [iy]
  have mult (x y : Matrix d d ℂ) : f (x*y) = f x * f y := by
    induction mem x using Submodule.span_induction with
    | mem x h => obtain ⟨v,rfl⟩ := h; rw [map,right]
    | zero => simp
    | add x z hx hz ix iz => simp [add_mul,ix,iz]
    | smul r x hx ix => simp [ix]
  have star' (x : Matrix d d ℂ) : f (star x) = star (f x) := by
    induction mem x using Submodule.span_induction with
    | mem x h => obtain ⟨v,rfl⟩ := h; change f ((W v)ᴴ) = (f (W v))ᴴ; rw [←haW,map,map,haY]
    | zero => simp
    | add x y hx hy ix iy => simp [ix,iy]
    | smul r x hx ix => simp [star_smul,ix]
  let g := AlgEquiv.ofLinearEquiv f (hz ▸ (map 0).trans hz') mult
  exact ⟨{ g with map_smul' := f.map_smul, map_star' := star' },map⟩

end Nonadditivity.WeylEquivalence

end
end


