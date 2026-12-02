-- Prove2me | Definitions.hex_23.hex_b6.Def_HodgeComputerFPT_NormContactMap_CyclicRing
-- name    : HodgeComputerFPT_NormContactMap_CyclicRing
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:59:31.460863+00:00
-- url     : https://prove2.me/theorems/23b64f8b-6b2e-507f-90c4-69cab30b1bf5
-- title:
--   ## Explicit Rank-3 Free Graded Ring `CyclicGradRing K H` (`u³ = -H`) -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_CyclicRing` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
import Definitions.hex_e1.hex_15.Def_HodgeComputerFPT_NormContactSeedAPI

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

theorem mv_coeff_sum {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (m : σ →₀ ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_add, ih]

/-! ### Explicit Rank-3 Free Graded Ring `CyclicGradRing K H` (`u³ = -H`) -/

/-- Explicit rank-3 free graded `K`-algebra `S ⊕ S·u ⊕ S·u²` (`S = K[a,b,c,d]`, `u³ = -H`),
avoiding quotient boilerplate and making `μ₃` eigenspaces and deck trace literal projections. -/
@[ext]
structure CyclicGradRing (K : Type*) [CommRing K] (H : MvPolynomial (Fin 4) K) where
  p0 : MvPolynomial (Fin 4) K
  p1 : MvPolynomial (Fin 4) K
  p2 : MvPolynomial (Fin 4) K

namespace CyclicGradRing

variable {K : Type*} [CommRing K] {H : MvPolynomial (Fin 4) K}

instance : Zero (CyclicGradRing K H) := ⟨⟨0, 0, 0⟩⟩
instance : One (CyclicGradRing K H) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CyclicGradRing K H) := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2⟩⟩
instance : Neg (CyclicGradRing K H) := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2⟩⟩
instance : Sub (CyclicGradRing K H) := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2⟩⟩
instance : Mul (CyclicGradRing K H) :=
  ⟨fun x y =>
    ⟨x.p0 * y.p0 - H * (x.p1 * y.p2 + x.p2 * y.p1),
     x.p0 * y.p1 + x.p1 * y.p0 - H * (x.p2 * y.p2),
     x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0⟩⟩

@[simp] lemma zero_p0 : (0 : CyclicGradRing K H).p0 = 0 := rfl
@[simp] lemma zero_p1 : (0 : CyclicGradRing K H).p1 = 0 := rfl
@[simp] lemma zero_p2 : (0 : CyclicGradRing K H).p2 = 0 := rfl
@[simp] lemma one_p0 : (1 : CyclicGradRing K H).p0 = 1 := rfl
@[simp] lemma one_p1 : (1 : CyclicGradRing K H).p1 = 0 := rfl
@[simp] lemma one_p2 : (1 : CyclicGradRing K H).p2 = 0 := rfl
@[simp] lemma add_p0 (x y : CyclicGradRing K H) : (x + y).p0 = x.p0 + y.p0 := rfl
@[simp] lemma add_p1 (x y : CyclicGradRing K H) : (x + y).p1 = x.p1 + y.p1 := rfl
@[simp] lemma add_p2 (x y : CyclicGradRing K H) : (x + y).p2 = x.p2 + y.p2 := rfl
@[simp] lemma neg_p0 (x : CyclicGradRing K H) : (-x).p0 = -x.p0 := rfl
@[simp] lemma neg_p1 (x : CyclicGradRing K H) : (-x).p1 = -x.p1 := rfl
@[simp] lemma neg_p2 (x : CyclicGradRing K H) : (-x).p2 = -x.p2 := rfl
@[simp] lemma sub_p0 (x y : CyclicGradRing K H) : (x - y).p0 = x.p0 - y.p0 := rfl
@[simp] lemma sub_p1 (x y : CyclicGradRing K H) : (x - y).p1 = x.p1 - y.p1 := rfl
@[simp] lemma sub_p2 (x y : CyclicGradRing K H) : (x - y).p2 = x.p2 - y.p2 := rfl
@[simp] lemma mul_p0 (x y : CyclicGradRing K H) :
    (x * y).p0 = x.p0 * y.p0 - H * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
@[simp] lemma mul_p1 (x y : CyclicGradRing K H) :
    (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - H * (x.p2 * y.p2) := rfl
@[simp] lemma mul_p2 (x y : CyclicGradRing K H) :
    (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl

instance : CommRing (CyclicGradRing K H) where
  add_assoc a b c := by apply CyclicGradRing.ext <;> simp [add_assoc]
  zero_add a := by apply CyclicGradRing.ext <;> simp
  add_zero a := by apply CyclicGradRing.ext <;> simp
  add_comm a b := by apply CyclicGradRing.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CyclicGradRing.ext <;> simp
  sub_eq_add_neg a b := by apply CyclicGradRing.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)
  one_mul a := by apply CyclicGradRing.ext <;> simp
  mul_one a := by apply CyclicGradRing.ext <;> simp
  left_distrib a b c := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  right_distrib a b c := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  zero_mul a := by apply CyclicGradRing.ext <;> simp
  mul_zero a := by apply CyclicGradRing.ext <;> simp
  mul_comm a b := by apply CyclicGradRing.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)

/-- Canonical inclusion `K[a,b,c,d] →+* CyclicGradRing K H`. -/
def ofBase : MvPolynomial (Fin 4) K →+* CyclicGradRing K H where
  toFun p := ⟨p, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply CyclicGradRing.ext <;> simp
  map_zero' := rfl
  map_add' p q := by apply CyclicGradRing.ext <;> simp

/-- The degree-2 cyclic generator `u = (0, 1, 0)` satisfying `u³ = -ofBase H`. -/
def uGen : CyclicGradRing K H := ⟨0, 1, 0⟩

theorem uGen_cube : (uGen (K := K) (H := H)) ^ 3 = -ofBase H := by
  apply CyclicGradRing.ext <;> simp [pow_succ, uGen, ofBase]

instance : Algebra K (CyclicGradRing K H) where
  algebraMap := ofBase.comp MvPolynomial.C
  smul c x := ⟨c • x.p0, c • x.p1, c • x.p2⟩
  commutes' c x := by
    apply CyclicGradRing.ext <;> (dsimp [ofBase]; ring)
  smul_def' c x := by
    apply CyclicGradRing.ext
    · change c • x.p0 = MvPolynomial.C c * x.p0 - H * (0 * x.p2 + 0 * x.p1)
      simp [MvPolynomial.smul_eq_C_mul]
    · change c • x.p1 = MvPolynomial.C c * x.p1 + 0 * x.p0 - H * (0 * x.p2)
      simp [MvPolynomial.smul_eq_C_mul]
    · change c • x.p2 = MvPolynomial.C c * x.p2 + 0 * x.p1 + 0 * x.p0
      simp [MvPolynomial.smul_eq_C_mul]

@[simp] lemma smul_p0 (c : K) (x : CyclicGradRing K H) : (c • x).p0 = c • x.p0 := rfl
@[simp] lemma smul_p1 (c : K) (x : CyclicGradRing K H) : (c • x).p1 = c • x.p1 := rfl
@[simp] lemma smul_p2 (c : K) (x : CyclicGradRing K H) : (c • x).p2 = c • x.p2 := rfl
@[simp] lemma algebraMap_p0 (c : K) : (algebraMap K (CyclicGradRing K H) c).p0 = MvPolynomial.C c := rfl
@[simp] lemma algebraMap_p1 (c : K) : (algebraMap K (CyclicGradRing K H) c).p1 = 0 := rfl
@[simp] lemma algebraMap_p2 (c : K) : (algebraMap K (CyclicGradRing K H) c).p2 = 0 := rfl

/-- Degree-`n` graded piece of `CyclicGradRing K H` (`deg(x_i) = 1`, `deg(u) = 2`). -/
def grade (K : Type*) [CommRing K] (H : MvPolynomial (Fin 4) K) (n : ℕ) :
    Submodule K (CyclicGradRing K H) where
  carrier := { x | x.p0.IsHomogeneous n ∧
      (if 2 ≤ n then x.p1.IsHomogeneous (n - 2) else x.p1 = 0) ∧
      (if 4 ≤ n then x.p2.IsHomogeneous (n - 4) else x.p2 = 0) }
  zero_mem' := by
    refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
    · split_ifs
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · rfl
    · split_ifs
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · rfl
  add_mem' := by
    rintro x y ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
    refine ⟨hx0.add hy0, ?_, ?_⟩
    · split_ifs at hx1 hy1 ⊢
      · exact hx1.add hy1
      · simp [hx1, hy1]
    · split_ifs at hx2 hy2 ⊢
      · exact hx2.add hy2
      · simp [hx2, hy2]
  smul_mem' := by
    rintro c x ⟨hx0, hx1, hx2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [smul_p0, smul_eq_C_mul]; simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx0
    · split_ifs at hx1 ⊢
      · rw [smul_p1, smul_eq_C_mul]; simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx1
      · rw [smul_p1, hx1, smul_zero]
    · split_ifs at hx2 ⊢
      · rw [smul_p2, smul_eq_C_mul]; simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx2
      · rw [smul_p2, hx2, smul_zero]

/-- Componentwise degree-`n` homogeneous projection on `CyclicGradRing K H`. -/
def gradeProj (n : ℕ) (x : CyclicGradRing K H) : grade K H n :=
  ⟨⟨MvPolynomial.homogeneousComponent n x.p0,
    if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) x.p1 else 0,
    if 4 ≤ n then MvPolynomial.homogeneousComponent (n - 4) x.p2 else 0⟩,
   ⟨MvPolynomial.homogeneousComponent_isHomogeneous n x.p0,
    by
      dsimp only
      by_cases h2 : 2 ≤ n
      · simp only [h2, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
      · simp only [h2, ↓reduceIte],
    by
      dsimp only
      by_cases h4 : 4 ≤ n
      · simp only [h4, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
      · simp only [h4, ↓reduceIte]⟩⟩

private theorem homogeneousComponent_eq_zero_of_gt {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 4) R) {n : ℕ} (hn : p.totalDegree < n) :
    MvPolynomial.homogeneousComponent n p = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with he
  · by_contra hne
    have hmem : e ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : e.sum (fun _ v => v) ≤ p.totalDegree :=
      Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t.sum fun _ v => v) hmem
    have hdeg : e.degree = e.sum (fun _ v => v) := by
      rw [exp_degree_eq, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    omega
  · rfl

private theorem homogeneousComponent_eq_self_of_isHomogeneous {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 4) R} {k : ℕ} (hp : p.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent k p = p := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he
  · rfl
  · by_contra hne
    exact he (by rw [exp_degree_eq]; exact isHomogeneous_coeff_deg hp (Ne.symm hne))

private theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 4) R} {k n : ℕ} (hp : p.IsHomogeneous k) (hkn : k ≠ n) :
    MvPolynomial.homogeneousComponent n p = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with he
  · by_contra hne
    have hk := isHomogeneous_coeff_deg hp hne
    rw [exp_degree_eq] at he
    omega
  · rfl

private theorem directSum_finset_sum_apply {ι : Type*} {β : ℕ → Type*} [∀ n, AddCommMonoid (β n)]
    (s : Finset ι) (f : ι → DirectSum ℕ β) (n : ℕ) :
    (∑ m ∈ s, f m) n = ∑ m ∈ s, f m n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

/-- `GradedRing` instance on `CyclicGradRing K H` whenever `H` is homogeneous of degree `6`. -/
@[instance_reducible]
def gradedRing (hH : H.IsHomogeneous 6) : GradedRing (grade K H) where
  one_mem := by
    refine ⟨by simpa using MvPolynomial.isHomogeneous_C (Fin 4) (1 : K), by simp, by simp⟩
  mul_mem := by
    intro i j x y ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
    refine ⟨?_, ?_, ?_⟩
    · have h00 : (x.p0 * y.p0).IsHomogeneous (i + j) := hx0.mul hy0
      have h12 : (H * (x.p1 * y.p2)).IsHomogeneous (i + j) := by
        by_cases hi : 2 ≤ i
        · by_cases hj : 4 ≤ j
          · simp only [hi, hj, ↓reduceIte] at hx1 hy2
            have hmul := hH.mul (hx1.mul hy2)
            rwa [show 6 + (i - 2 + (j - 4)) = i + j by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy2
            rw [hy2, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · simp only [hi, ↓reduceIte] at hx1
          rw [hx1, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      have h21 : (H * (x.p2 * y.p1)).IsHomogeneous (i + j) := by
        by_cases hi : 4 ≤ i
        · by_cases hj : 2 ≤ j
          · simp only [hi, hj, ↓reduceIte] at hx2 hy1
            have hmul := hH.mul (hx2.mul hy1)
            rwa [show 6 + (i - 4 + (j - 2)) = i + j by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy1
            rw [hy1, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · simp only [hi, ↓reduceIte] at hx2
          rw [hx2, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      rw [mul_p0, mul_add]
      exact h00.sub (h12.add h21)
    · split_ifs with hij
      · have h01 : (x.p0 * y.p1).IsHomogeneous (i + j - 2) := by
          by_cases hj : 2 ≤ j
          · simp only [hj, ↓reduceIte] at hy1
            have hmul := hx0.mul hy1
            rwa [show i + (j - 2) = i + j - 2 by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy1
            rw [hy1, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h10 : (x.p1 * y.p0).IsHomogeneous (i + j - 2) := by
          by_cases hi : 2 ≤ i
          · simp only [hi, ↓reduceIte] at hx1
            have hmul := hx1.mul hy0
            rwa [show i - 2 + j = i + j - 2 by omega] at hmul
          · simp only [hi, ↓reduceIte] at hx1
            rw [hx1, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h22 : (H * (x.p2 * y.p2)).IsHomogeneous (i + j - 2) := by
          by_cases hi : 4 ≤ i
          · by_cases hj : 4 ≤ j
            · simp only [hi, hj, ↓reduceIte] at hx2 hy2
              have hmul := hH.mul (hx2.mul hy2)
              rwa [show 6 + (i - 4 + (j - 4)) = i + j - 2 by omega] at hmul
            · simp only [hj, ↓reduceIte] at hy2
              rw [hy2, mul_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
          · simp only [hi, ↓reduceIte] at hx2
            rw [hx2, zero_mul, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        exact (h01.add h10).sub h22
      · have hi2 : ¬ (2 ≤ i) := by omega
        have hj2 : ¬ (2 ≤ j) := by omega
        have hi4 : ¬ (4 ≤ i) := by omega
        simp only [hi2, hj2, hi4, ↓reduceIte] at hx1 hy1 hx2
        simp [hx1, hy1, hx2]
    · split_ifs with hij
      · have h02 : (x.p0 * y.p2).IsHomogeneous (i + j - 4) := by
          by_cases hj : 4 ≤ j
          · simp only [hj, ↓reduceIte] at hy2
            have hmul := hx0.mul hy2
            rwa [show i + (j - 4) = i + j - 4 by omega] at hmul
          · simp only [hj, ↓reduceIte] at hy2
            rw [hy2, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h11 : (x.p1 * y.p1).IsHomogeneous (i + j - 4) := by
          by_cases hi : 2 ≤ i
          · by_cases hj : 2 ≤ j
            · simp only [hi, hj, ↓reduceIte] at hx1 hy1
              have hmul := hx1.mul hy1
              rwa [show i - 2 + (j - 2) = i + j - 4 by omega] at hmul
            · simp only [hj, ↓reduceIte] at hy1
              rw [hy1, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
          · simp only [hi, ↓reduceIte] at hx1
            rw [hx1, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
        have h20 : (x.p2 * y.p0).IsHomogeneous (i + j - 4) := by
          by_cases hi : 4 ≤ i
          · simp only [hi, ↓reduceIte] at hx2
            have hmul := hx2.mul hy0
            rwa [show i - 4 + j = i + j - 4 by omega] at hmul
          · simp only [hi, ↓reduceIte] at hx2
            rw [hx2, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
        exact (h02.add h11).add h20
      · have hi4 : ¬ (4 ≤ i) := by omega
        have hj4 : ¬ (4 ≤ j) := by omega
        simp only [hi4, hj4, ↓reduceIte] at hx2 hy2
        have h11 : x.p1 * y.p1 = 0 := by
          by_cases hi2 : 2 ≤ i
          · have hj2 : ¬ (2 ≤ j) := by omega
            simp only [hj2, ↓reduceIte] at hy1; simp [hy1]
          · simp only [hi2, ↓reduceIte] at hx1; simp [hx1]
        simp [hx2, hy2, h11]
  decompose' x :=
    ∑ n ∈ Finset.range (max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1),
      DirectSum.of (fun n => grade K H n) n (gradeProj n x)
  left_inv x := by
    let N := max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1
    change DirectSum.coeAddMonoidHom (grade K H)
      (∑ n ∈ Finset.range N, DirectSum.of (fun n => grade K H n) n (gradeProj n x)) = x
    rw [map_sum]
    have hterm : ∀ n, DirectSum.coeAddMonoidHom (grade K H)
        (DirectSum.of (fun n => grade K H n) n (gradeProj n x)) = (gradeProj n x).1 :=
      fun n => DirectSum.coeAddMonoidHom_of (grade K H) n (gradeProj n x)
    simp_rw [hterm]
    have hp0 : (∑ n ∈ Finset.range N, (gradeProj n x).1).p0 = x.p0 := by
      have hmap : ∀ s : Finset ℕ, (∑ n ∈ s, (gradeProj n x).1).p0 =
          ∑ n ∈ s, MvPolynomial.homogeneousComponent n x.p0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_p0, ih]; rfl
      rw [hmap]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent x.p0]
      symm
      refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr ?_) (fun n _ hn => ?_)
      · rw [Finset.mem_range] at hn; omega
      · rw [Finset.mem_range] at hn
        exact homogeneousComponent_eq_zero_of_gt x.p0 (by omega)
    have hp1 : (∑ n ∈ Finset.range N, (gradeProj n x).1).p1 = x.p1 := by
      have hmap : ∀ s : Finset ℕ, (∑ n ∈ s, (gradeProj n x).1).p1 =
          ∑ n ∈ s, if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) x.p1 else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_p1, ih]; rfl
      rw [hmap]
      have hsum : ∑ n ∈ Finset.range N, (if 2 ≤ n then MvPolynomial.homogeneousComponent (n - 2) x.p1 else 0) =
          ∑ k ∈ Finset.range (N - 2), MvPolynomial.homogeneousComponent k x.p1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro k hk
          refine ⟨k + 2, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro _ _; rfl
      rw [hsum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent x.p1]
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr ?_) (fun k _ hk => ?_)
      · rw [Finset.mem_range] at hk; omega
      · rw [Finset.mem_range] at hk
        exact homogeneousComponent_eq_zero_of_gt x.p1 (by omega)
    have hp2 : (∑ n ∈ Finset.range N, (gradeProj n x).1).p2 = x.p2 := by
      have hmap : ∀ s : Finset ℕ, (∑ n ∈ s, (gradeProj n x).1).p2 =
          ∑ n ∈ s, if 4 ≤ n then MvPolynomial.homogeneousComponent (n - 4) x.p2 else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_p2, ih]; rfl
      rw [hmap]
      have hsum : ∑ n ∈ Finset.range N, (if 4 ≤ n then MvPolynomial.homogeneousComponent (n - 4) x.p2 else 0) =
          ∑ k ∈ Finset.range (N - 4), MvPolynomial.homogeneousComponent k x.p2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun n _ => n - 4) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro k hk
          refine ⟨k + 4, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro _ _; rfl
      rw [hsum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent x.p2]
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr ?_) (fun k _ hk => ?_)
      · rw [Finset.mem_range] at hk; omega
      · rw [Finset.mem_range] at hk
        exact homogeneousComponent_eq_zero_of_gt x.p2 (by omega)
    exact CyclicGradRing.ext hp0 hp1 hp2
  right_inv d := by
    have hproj_mem : ∀ (k n : ℕ) (y : grade K H k),
        gradeProj n y.1 = if h : k = n then h ▸ y else 0 := by
      intro k n ⟨y, hy0, hy1, hy2⟩
      by_cases hkn : k = n
      · subst hkn
        simp only [↓reduceDIte]
        apply Subtype.ext; apply CyclicGradRing.ext
        · exact homogeneousComponent_eq_self_of_isHomogeneous hy0
        · dsimp [gradeProj]
          by_cases hk2 : 2 ≤ k
          · simp only [hk2, ↓reduceIte] at hy1 ⊢
            exact homogeneousComponent_eq_self_of_isHomogeneous hy1
          · simp only [hk2, ↓reduceIte] at hy1 ⊢; exact hy1.symm
        · dsimp [gradeProj]
          by_cases hk4 : 4 ≤ k
          · simp only [hk4, ↓reduceIte] at hy2 ⊢
            exact homogeneousComponent_eq_self_of_isHomogeneous hy2
          · simp only [hk4, ↓reduceIte] at hy2 ⊢; exact hy2.symm
      · simp only [hkn, ↓reduceDIte]
        apply Subtype.ext; apply CyclicGradRing.ext
        · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hy0 hkn
        · dsimp [gradeProj]
          by_cases hn2 : 2 ≤ n
          · simp only [hn2, ↓reduceIte]
            by_cases hk2 : 2 ≤ k
            · simp only [hk2, ↓reduceIte] at hy1
              exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hy1 (by omega)
            · simp only [hk2, ↓reduceIte] at hy1; simp [hy1]
          · simp only [hn2, ↓reduceIte]
        · dsimp [gradeProj]
          by_cases hn4 : 4 ≤ n
          · simp only [hn4, ↓reduceIte]
            by_cases hk4 : 4 ≤ k
            · simp only [hk4, ↓reduceIte] at hy2
              exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hy2 (by omega)
            · simp only [hk4, ↓reduceIte] at hy2; simp [hy2]
          · simp only [hn4, ↓reduceIte]
    have hproj_sum : ∀ (x : CyclicGradRing K H) (n : ℕ),
        (∑ m ∈ Finset.range (max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1),
          DirectSum.of (fun m => grade K H m) m (gradeProj m x)) n = gradeProj n x := by
      intro x n
      rw [directSum_finset_sum_apply]
      by_cases hn : n < max x.p0.totalDegree (max (x.p1.totalDegree + 2) (x.p2.totalDegree + 4)) + 1
      · rw [Finset.sum_eq_single n]
        · exact DirectSum.of_eq_same _ _
        · intro m _ hmn; exact DirectSum.of_eq_of_ne _ _ _ hmn.symm
        · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
      · have hz : gradeProj n x = 0 := by
          apply Subtype.ext; apply CyclicGradRing.ext
          · exact homogeneousComponent_eq_zero_of_gt x.p0 (by omega)
          · dsimp [gradeProj]
            by_cases hn2 : 2 ≤ n
            · simp only [hn2, ↓reduceIte]; exact homogeneousComponent_eq_zero_of_gt x.p1 (by omega)
            · simp only [hn2, ↓reduceIte]
          · dsimp [gradeProj]
            by_cases hn4 : 4 ≤ n
            · simp only [hn4, ↓reduceIte]; exact homogeneousComponent_eq_zero_of_gt x.p2 (by omega)
            · simp only [hn4, ↓reduceIte]
        rw [hz]
        apply Finset.sum_eq_zero
        intro m hm
        rw [Finset.mem_range] at hm
        exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    apply DirectSum.ext
    intro n
    change (∑ m ∈ Finset.range _, DirectSum.of (fun m => grade K H m) m (gradeProj m _)) n = d n
    rw [hproj_sum]
    induction d using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, DirectSum.zero_apply]
      apply Subtype.ext; apply CyclicGradRing.ext <;> simp [gradeProj]
    | of k y =>
      rw [DirectSum.coeAddMonoidHom_of, hproj_mem]
      by_cases hkn : k = n
      · subst hkn; simp [DirectSum.of_eq_same]
      · simp only [hkn, ↓reduceDIte]
        exact (DirectSum.of_eq_of_ne (β := fun i => grade K H i) k n y (Ne.symm hkn)).symm
    | add a b ha hb =>
      have hadd : gradeProj n (DirectSum.coeAddMonoidHom (grade K H) (a + b)) =
          gradeProj n (DirectSum.coeAddMonoidHom (grade K H) a) +
          gradeProj n (DirectSum.coeAddMonoidHom (grade K H) b) := by
        apply Subtype.ext; apply CyclicGradRing.ext
        · simp [gradeProj, map_add]
        · dsimp [gradeProj]; split_ifs <;> simp [map_add]
        · dsimp [gradeProj]; split_ifs <;> simp [map_add]
      rw [hadd, ha, hb]; rfl

/-- `μ₃`-automorphism `u ↦ ζ₃ · u` on `CyclicGradRing K H`. -/
def omegaAut (ζ : K) (hζ : ζ ^ 3 = 1) : CyclicGradRing K H ≃ₐ[K] CyclicGradRing K H where
  toFun x := ⟨x.p0, ζ • x.p1, (ζ ^ 2) • x.p2⟩
  invFun x := ⟨x.p0, (ζ ^ 2) • x.p1, ζ • x.p2⟩
  left_inv x := by
    have h1 : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ]
    have h2 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
    apply CyclicGradRing.ext
    · rfl
    · simp only [smul_smul, h1, one_smul]
    · simp only [smul_smul, h2, one_smul]
  right_inv x := by
    have h1 : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ]
    have h2 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
    apply CyclicGradRing.ext
    · rfl
    · simp only [smul_smul, h2, one_smul]
    · simp only [smul_smul, h1, one_smul]
  map_add' x y := by apply CyclicGradRing.ext <;> simp [smul_add]
  map_mul' x y := by
    have h1 : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ]
    have h2 : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ]
    have hζ4 : ζ ^ 2 * ζ ^ 2 = ζ := by
      calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [hζ, one_mul]
    apply CyclicGradRing.ext
    · simp only [mul_p0, mul_smul_comm, smul_mul_assoc, smul_smul, h1, h2, one_smul]
    · simp only [mul_p1, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hζ4]
    · simp only [mul_p2, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, sq]
  commutes' c := by apply CyclicGradRing.ext <;> simp

/-- `μ₂`-involution `(a, b, c, d) ↦ (a, b, -c, -d)` on `K[a,b,c,d]`. -/
def sigmaPoly (K : Type*) [CommRing K] : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K where
  toFun := MvPolynomial.aeval (fun i : Fin 4 =>
      if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
  invFun := MvPolynomial.aeval (fun i : Fin 4 =>
      if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
  left_inv := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, ih]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg]
  right_inv := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, ih]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg]
  map_add' := map_add _
  map_mul' := map_mul _
  commutes' := MvPolynomial.aeval_C _

/-- `μ₂`-automorphism on `CyclicGradRing K H` when `H` is `σ`-even. -/
def sigmaAut (hH : sigmaPoly K H = H) : CyclicGradRing K H ≃ₐ[K] CyclicGradRing K H where
  toFun x := ⟨sigmaPoly K x.p0, sigmaPoly K x.p1, sigmaPoly K x.p2⟩
  invFun x := ⟨sigmaPoly K x.p0, sigmaPoly K x.p1, sigmaPoly K x.p2⟩
  left_inv x := by apply CyclicGradRing.ext <;> exact (sigmaPoly K).left_inv _
  right_inv x := by apply CyclicGradRing.ext <;> exact (sigmaPoly K).right_inv _
  map_add' x y := by apply CyclicGradRing.ext <;> simp [map_add]
  map_mul' x y := by apply CyclicGradRing.ext <;> simp [map_sub, map_add, map_mul, hH]
  commutes' c := by
    apply CyclicGradRing.ext
    · exact (sigmaPoly K).commutes c
    · exact map_zero (sigmaPoly K)
    · exact map_zero (sigmaPoly K)

end CyclicGradRing

theorem sigmaPoly_monomial {R : Type*} [CommRing R] (m : Fin 4 →₀ ℕ) (c : R) :
    CyclicGradRing.sigmaPoly R (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m (((-1 : R) ^ (m 2 + m 3)) * c) := by
  have hdef : ∀ p, CyclicGradRing.sigmaPoly R p =
      MvPolynomial.aeval (fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i) p :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
    show ¬((2 : Fin 4).val < 2) by decide, show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte]
  rw [neg_pow, neg_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fin.prod_univ_four, MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg,
    MvPolynomial.C_1, pow_add]
  ring

/-- Bundled general algebraic & Sylvester toolkit for `FptNormContactMap`. -/
structure AlgToolkitBundle : Prop where
  mvPolynomial_chain_rule : ∀ {R : Type} [CommRing R] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin m) R) (j : Fin n),
    MvPolynomial.pderiv j (MvPolynomial.aeval g P) =
      ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (g i)
  mvPolynomial_aeval_injective_of_jac_det_ne_zero : ∀ {F : Type} [Field F] [CharZero F]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) F)
    (piv : Fin m → Fin n) (x₀ : Fin n → F),
    (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0 →
    Function.Injective (MvPolynomial.aeval (R := F) g)
  exists_nonzero_poly_relation_of_injective_mvPoly_end : ∀ {F : Type} [Field F] {n : ℕ}
    (φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F), Function.Injective φ →
    ∀ f : MvPolynomial (Fin n) F,
    ∃ (N : ℕ) (P : Fin (N + 1) → MvPolynomial (Fin n) F),
      (∃ k, P k ≠ 0) ∧ (∑ k : Fin (N + 1), φ (P k) * f ^ k.val) = 0
  sylvester_degD_surj_of_seed : ∀ {n r D : ℕ}
    (d : Fin r → ℕ), (∀ j, d j ≤ D) →
    ∀ (g : Fin r → MvPolynomial (Fin 4) (MvPolynomial (Fin n) ℂ)),
    (∀ j, (g j).IsHomogeneous (d j)) →
    ∀ (z₀ : Fin n → ℂ),
    (∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
      ∃ q : Fin r → MvPolynomial (Fin 4) ℂ,
        (∀ j, (q j).IsHomogeneous (D - d j)) ∧
        MvPolynomial.monomial e (1 : ℂ) =
          ∑ j : Fin r, q j * MvPolynomial.map (MvPolynomial.eval z₀) (g j)) →
    ∃ δ : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval z₀ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : MvPolynomial (Fin n) ℂ →+* B),
        IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
          ∃ q : Fin r → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (D - d j)) ∧
            MvPolynomial.monomial e (1 : B) =
              ∑ j : Fin r, q j * MvPolynomial.map θ (g j)

end FptNormContactMap


