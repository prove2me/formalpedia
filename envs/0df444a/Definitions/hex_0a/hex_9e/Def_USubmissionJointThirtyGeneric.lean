-- Prove2me | Definitions.hex_0a.hex_9e.Def_USubmissionJointThirtyGeneric
-- name    : USubmissionJointThirtyGeneric
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:25:29.618864+00:00
-- url     : https://prove2.me/theorems/0a9e3622-db2b-5eaa-8228-0c9158f880e7
-- title:
--   U module Submission.JointThirtyGeneric
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_65.hex_92.Def_USubmissionJointThirtyDefs
import Definitions.hex_c1.hex_b0.Def_USubmissionAnchorPositions

/-!
# Generic-position core data for the 30-edge joint list

This file records the purely algebraic consequences of `GeneralPosition` that are
needed by the `CoreData` interface: algebraic independence of a family of
coordinates implies that no degenerate triple of points can occur, and that the
seven core points impose independent conditions on quadratic forms.
-/

namespace GridRefinement.JointThirty

open MvPolynomial
open scoped Matrix

variable {F : Type*} [Field F] {B : Subfield F}

/-- A nonzero polynomial over the base subfield does not vanish at an
algebraically independent family. -/
theorem aeval_ne_zero {ι : Type*} {v : ι → F} (hv : AlgebraicIndependent B v)
    {p : MvPolynomial ι B} (hp : p ≠ 0) : MvPolynomial.aeval v p ≠ 0 :=
  fun h => hp (hv.eq_zero_of_aeval_eq_zero p h)

/-- Two coordinates of an algebraically independent family with distinct indices
are distinct. -/
theorem ne_of_algIndep {ι : Type*} {v : ι → F} (hv : AlgebraicIndependent B v)
    {i j : ι} (h : i ≠ j) : v i ≠ v j := by
  intro hEq
  have hp : (X i - X j : MvPolynomial ι B) ≠ 0 := by
    intro h0
    exact h (MvPolynomial.X_injective (sub_eq_zero.mp h0))
  have h1 := aeval_ne_zero hv hp
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hEq, sub_self] at h1
  exact h1 rfl

/-! ## The polynomial attached to an area form -/

/-- The area of the three points `(x₁,y₁)`, `(x₂,y₂)`, `(x₃,y₃)` as a polynomial
in the individual coordinates. -/
private noncomputable def areaPoly {ι : Type*} (x₁ y₁ x₂ y₂ x₃ y₃ : ι) : MvPolynomial ι B :=
  (X x₂ - X x₁) * (X y₃ - X y₁) - (X y₂ - X y₁) * (X x₃ - X x₁)

/-- The area form only depends on the coordinates through the polynomial
`areaPoly`. -/
theorem aeval_areaPoly {ι : Type*} (v : ι → F) (x₁ y₁ x₂ y₂ x₃ y₃ : ι) :
    MvPolynomial.aeval v (areaPoly (B := B) x₁ y₁ x₂ y₂ x₃ y₃) =
      area (v x₁, v y₁) (v x₂, v y₂) (v x₃, v y₃) := by
  simp [areaPoly, area]

/-- Generic non-vanishing of the area form: if the polynomial is nonzero then the
area does not vanish at an algebraically independent family. -/
theorem area_ne_zero_of_poly {ι : Type*} {v : ι → F}
    (hv : AlgebraicIndependent B v) {x₁ y₁ x₂ y₂ x₃ y₃ : ι}
    (hp : areaPoly (B := B) x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0) :
    area (v x₁, v y₁) (v x₂, v y₂) (v x₃, v y₃) ≠ 0 := by
  rw [← aeval_areaPoly v]
  exact aeval_ne_zero hv hp

/-! ## The plane–plane placement -/

/-- Indices of a fully joint plane–plane placement: the six left coordinates and
the five anchor coordinates. -/
abbrev PPIdx : Type := (Fin 6 × Fin 2) ⊕ (Fin 5 × Fin 2)

/-- The six left points of a plane–plane placement. -/
def ppPoint (V : PPIdx → F) (i : Fin 6) : F × F := (V (Sum.inl (i, 0)), V (Sum.inl (i, 1)))

/-- The five anchor points of a plane–plane placement. -/
def ppAnchor (V : PPIdx → F) (j : Fin 5) : F × F := (V (Sum.inr (j, 0)), V (Sum.inr (j, 1)))

section PlanePlane

variable {V : PPIdx → F}

theorem pp_areaPoly_ll {i i' : Fin 6} {j : Fin 5} (h : i ≠ i') :
    areaPoly (ι := PPIdx) (B := B) (Sum.inl (i, 0)) (Sum.inl (i, 1)) (Sum.inl (i', 0)) (Sum.inl (i', 1))
      (Sum.inr (j, 0)) (Sum.inr (j, 1)) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval
    (fun s => if s = Sum.inl (i', 0) then (1 : B) else if s = Sum.inr (j, 1) then 1 else 0)) h0
  simp [areaPoly, MvPolynomial.eval_X, h] at h1

theorem pp_areaPoly_rl {i : Fin 6} {j j' : Fin 5} (h : j ≠ j') :
    areaPoly (ι := PPIdx) (B := B) (Sum.inr (j, 0)) (Sum.inr (j, 1)) (Sum.inr (j', 0)) (Sum.inr (j', 1))
      (Sum.inl (i, 0)) (Sum.inl (i, 1)) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval
    (fun s => if s = Sum.inr (j', 0) then (1 : B) else if s = Sum.inl (i, 1) then 1 else 0)) h0
  simp [areaPoly, MvPolynomial.eval_X, h] at h1

theorem pp_areaPoly_lll {i i' i'' : Fin 6} (h : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'') :
    areaPoly (ι := PPIdx) (B := B) (Sum.inl (i, 0)) (Sum.inl (i, 1)) (Sum.inl (i', 0)) (Sum.inl (i', 1))
      (Sum.inl (i'', 0)) (Sum.inl (i'', 1)) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval
    (fun s => if s = Sum.inl (i', 0) then (1 : B) else if s = Sum.inl (i'', 1) then 1 else 0)) h0
  simp [areaPoly, MvPolynomial.eval_X, h, h2, h3] at h1

theorem pp_areaPoly_rrr {j j' j'' : Fin 5} (h : j ≠ j') (h2 : j ≠ j'') (h3 : j' ≠ j'') :
    areaPoly (ι := PPIdx) (B := B) (Sum.inr (j, 0)) (Sum.inr (j, 1)) (Sum.inr (j', 0)) (Sum.inr (j', 1))
      (Sum.inr (j'', 0)) (Sum.inr (j'', 1)) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval
    (fun s => if s = Sum.inr (j', 0) then (1 : B) else if s = Sum.inr (j'', 1) then 1 else 0)) h0
  simp [areaPoly, MvPolynomial.eval_X, h, h2, h3] at h1

/-- No two left points and an anchor can be collinear. -/
theorem pp_area_left_left {hV : AlgebraicIndependent B V} {i i' : Fin 6} {j : Fin 5}
    (h : i ≠ i') : area (ppPoint V i) (ppPoint V i') (ppAnchor V j) ≠ 0 := by
  have := area_ne_zero_of_poly (v := V) hV (pp_areaPoly_ll (B := B) (j := j) h)
  simpa [ppPoint, ppAnchor] using this

/-- No two anchors and a left point can be collinear. -/
theorem pp_area_anchor_anchor {hV : AlgebraicIndependent B V} {i : Fin 6} {j j' : Fin 5}
    (h : j ≠ j') : area (ppAnchor V j) (ppAnchor V j') (ppPoint V i) ≠ 0 := by
  have := area_ne_zero_of_poly (v := V) hV (pp_areaPoly_rl (B := B) (i := i) h)
  simpa [ppPoint, ppAnchor] using this

/-- No three distinct left points are collinear. -/
theorem pp_area_three_left {hV : AlgebraicIndependent B V} {i i' i'' : Fin 6}
    (h : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'') :
    area (ppPoint V i) (ppPoint V i') (ppPoint V i'') ≠ 0 := by
  have := area_ne_zero_of_poly (v := V) hV (pp_areaPoly_lll (B := B) h h2 h3)
  simpa [ppPoint] using this

/-- No three distinct anchors are collinear. -/
theorem pp_area_three_anchor {hV : AlgebraicIndependent B V} {j j' j'' : Fin 5}
    (h : j ≠ j') (h2 : j ≠ j'') (h3 : j' ≠ j'') :
    area (ppAnchor V j) (ppAnchor V j') (ppAnchor V j'') ≠ 0 := by
  have := area_ne_zero_of_poly (v := V) hV (pp_areaPoly_rrr (B := B) h h2 h3)
  simpa [ppAnchor] using this

/-- The left `x`-coordinates are injective. -/
theorem pp_inj_left (hV : AlgebraicIndependent B V) :
    Function.Injective (fun i : Fin 6 => (ppPoint V i).1) := by
  intro i i' h
  by_contra hne
  refine ne_of_algIndep hV (show Sum.inl (i, (0 : Fin 2)) ≠ Sum.inl (i', 0) from by
    simpa using hne) ?_
  simpa [ppPoint] using h

/-- The anchor `x`-coordinates are injective. -/
theorem pp_inj_anchor (hV : AlgebraicIndependent B V) :
    Function.Injective (fun j : Fin 5 => (ppAnchor V j).1) := by
  intro j j' h
  by_contra hne
  refine ne_of_algIndep hV (show Sum.inr (j, (0 : Fin 2)) ≠ Sum.inr (j', 0) from by
    simpa using hne) ?_
  simpa [ppAnchor] using h

/-- Left and anchor `x`-coordinates never coincide. -/
theorem pp_left_ne_anchor (hV : AlgebraicIndependent B V) (i : Fin 6) (j : Fin 5) :
    (ppPoint V i).1 ≠ (ppAnchor V j).1 :=
  ne_of_algIndep hV (by simp)

end PlanePlane

/-! ## Independence of quadratic conditions at the seven core points

The seven points `p 0, …, p 3, q 0, q 1, q 2` of a fully joint plane–plane placement
impose independent conditions on quadratic forms (i.e. no nonzero conic passes through
them).  This is certified by exhibiting a `6 × 6` minor of the monomial evaluation
matrix whose determinant is a nonzero polynomial: specialising the coordinates at an
explicit numerical configuration gives the nonzero value `-12`. -/

section Monomials

/-- The vector of quadratic monomials in the two coordinates `x`, `y`. -/
private noncomputable def mons {ι : Type*} (x y : ι) : Fin 6 → MvPolynomial ι B :=
  ![1, X x, X y, X x ^ 2, X x * X y, X y ^ 2]

/-- The matrix of values of the quadratic monomials at six points. -/
private noncomputable def monMat {ι : Type*} (r : Fin 6 → ι × ι) :
    Matrix (Fin 6) (Fin 6) (MvPolynomial ι B) :=
  fun a j => mons (B := B) (r a).1 (r a).2 j

/-- The coordinates of the six core points `p 0, p 1, p 2, p 3, q 0, q 1`. -/
def coreIdx : Fin 6 → (PPIdx × PPIdx) :=
  ![(Sum.inl (0, 0), Sum.inl (0, 1)),
    (Sum.inl (1, 0), Sum.inl (1, 1)),
    (Sum.inl (2, 0), Sum.inl (2, 1)),
    (Sum.inl (3, 0), Sum.inl (3, 1)),
    (Sum.inr (0, 0), Sum.inr (0, 1)),
    (Sum.inr (1, 0), Sum.inr (1, 1))]

def numX : Fin 6 → ℤ := ![0, 1, 0, 1, 2, 3]
def numY : Fin 6 → ℤ := ![0, 0, 1, 1, 2, 4]
def numXA : Fin 5 → ℤ := ![2, 3, 0, 0, 0]
def numYA : Fin 5 → ℤ := ![2, 4, 0, 0, 0]

/-- The numerical witness values of the coordinate functions. -/
def numVal : PPIdx → ℤ
  | Sum.inl (i, ⟨0, _⟩) => numX i
  | Sum.inl (i, ⟨1, _⟩) => numY i
  | Sum.inr (j, ⟨0, _⟩) => numXA j
  | Sum.inr (j, ⟨1, _⟩) => numYA j

def numHom (F : Type*) [Field F] : PPIdx → F := fun s => ((numVal s : ℤ) : F)

/-- The monomial evaluation matrix at the numerical witness points. -/
def MnumZ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0;
     1, 0, 1, 0, 0, 1;
     1, 1, 1, 1, 1, 1;
     1, 2, 2, 4, 4, 4;
     1, 3, 4, 9, 12, 16]

set_option maxRecDepth 100000 in
theorem MnumZ_det : MnumZ.det = -12 := by decide

theorem monMat_map_numHom {F : Type*} [Field F] (B : Subfield F) :
    (MvPolynomial.eval₂Hom (algebraMap B F) (numHom F)).mapMatrix
        (monMat (B := B) coreIdx) =
      (Int.castRingHom F).mapMatrix MnumZ := by
  ext a j
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  fin_cases a <;> fin_cases j <;>
    simp [monMat, mons, coreIdx, numHom, numVal, numX, numY, numXA, numYA, MnumZ] <;>
      norm_num

/-- Evaluating the quadratic monomials and contracting with `c` gives the value of the
quadratic form `quad c`. -/
theorem mon_aeval_sum {ι : Type*} (V : ι → F) (x y : ι) (c : Fin 6 → F) :
    ∑ j : Fin 6, MvPolynomial.aeval V (mons (B := B) x y j) * c j = quad c (V x, V y) := by
  simp [mons, quad, Fin.sum_univ_six]
  ring

end Monomials

section QuadClosurePlane

variable [CharZero F]

/-- The monomial evaluation matrix has nonzero determinant as a polynomial, since its
specialisation at the numerical witness points has determinant `-12`. -/
theorem monMat_det : (monMat (B := B) coreIdx).det ≠ 0 := by
  intro h0
  have h1 : ((MvPolynomial.eval₂Hom (algebraMap B F) (numHom F)).mapMatrix
      (monMat (B := B) coreIdx)).det ≠ 0 := by
    rw [monMat_map_numHom]
    rw [← RingHom.map_det, MnumZ_det]
    norm_num
  rw [← RingHom.map_det, h0, map_zero] at h1
  exact h1 rfl

/-- A quadratic form vanishing at the four left points and at the first three anchors
of a plane–plane placement is identically zero. -/
theorem pp_quad_imp_zero {V : PPIdx → F} (hV : AlgebraicIndependent B V) {c : Fin 6 → F}
    (h4 : ∀ i : Fin 6, i.val < 4 → quad c (ppPoint V i) = 0)
    (h3 : ∀ j : Fin 5, j.val < 3 → quad c (ppAnchor V j) = 0) : c = 0 := by
  have hcomp : ∀ a : Fin 6,
      (((MvPolynomial.aeval V).toRingHom).mapMatrix (monMat (B := B) coreIdx) *ᵥ c) a = 0 := by
    intro a
    rw [Matrix.mulVec_apply_eq_sum]
    have h1 : ∀ j : Fin 6,
        (((MvPolynomial.aeval V).toRingHom).mapMatrix (monMat (B := B) coreIdx)) a j * c j =
          MvPolynomial.aeval V (mons (B := B) (coreIdx a).1 (coreIdx a).2 j) * c j := by
      intro j
      rw [RingHom.mapMatrix_apply]
      rfl
    simp only [h1]
    rw [mon_aeval_sum]
    fin_cases a
    · simpa [coreIdx, ppPoint] using h4 0 (by norm_num)
    · simpa [coreIdx, ppPoint] using h4 1 (by norm_num)
    · simpa [coreIdx, ppPoint] using h4 2 (by norm_num)
    · simpa [coreIdx, ppPoint] using h4 3 (by norm_num)
    · simpa [coreIdx, ppAnchor] using h3 0 (by norm_num)
    · simpa [coreIdx, ppAnchor] using h3 1 (by norm_num)
  have hmem : ((MvPolynomial.aeval V).toRingHom).mapMatrix (monMat (B := B) coreIdx) *ᵥ c = 0 :=
    funext hcomp
  have hdet : (((MvPolynomial.aeval V).toRingHom).mapMatrix (monMat (B := B) coreIdx)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact aeval_ne_zero hV monMat_det
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmem

/-- No nonzero conic passes through the seven core points of a plane–plane
placement: a quadratic form vanishing at `p 0, …, p 3, q 0, q 1, q 2` vanishes
everywhere. -/
theorem pp_quadClosure {V : PPIdx → F} (hV : AlgebraicIndependent B V) :
    QuadClosure (ppPoint V) (ppAnchor V) := by
  intro c h4 h3
  have hc : c = 0 := pp_quad_imp_zero (B := B) hV h4 h3
  constructor
  · intro i
    rw [hc]
    simp [quad]
  · intro j
    rw [hc]
    simp [quad]

/-- The `CoreData` of a fully joint plane–plane placement. -/
theorem pp_coreData {V : PPIdx → F} (hV : AlgebraicIndependent B V) :
    CoreData (ppPoint V) (ppAnchor V) := by
  have hmix : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' →
      area (ppPoint V i) (ppPoint V i') (ppAnchor V j) ≠ 0 :=
    fun i i' j h => pp_area_left_left (B := B) (hV := hV) h
  have hmix' : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' →
      area (ppAnchor V j) (ppAnchor V j') (ppPoint V i) ≠ 0 :=
    fun j j' i h => pp_area_anchor_anchor (B := B) (hV := hV) h
  have hp : area (ppPoint V 0) (ppPoint V 1) (ppPoint V 2) ≠ 0 :=
    pp_area_three_left (B := B) (hV := hV) (by decide) (by decide) (by decide)
  have hq : area (ppAnchor V 0) (ppAnchor V 1) (ppAnchor V 2) ≠ 0 :=
    pp_area_three_anchor (B := B) (hV := hV) (by decide) (by decide) (by decide)
  refine ⟨pp_inj_left hV, pp_inj_anchor hV, pp_left_ne_anchor hV, Or.inr ⟨hmix, hmix', ?_⟩⟩
  exact Or.inr (Or.inr (Or.inr ⟨hp, hq, pp_quadClosure hV⟩))

/-- **The plane–plane case.** If all coordinates of the plane–plane placement are
algebraically independent, the base point data of the 30-edge list is available
without permuting the indices. -/
theorem exists_coreData_of_planePlane (B : Subfield F) (P : GridPositions F 6 5)
    (joint : AlgebraicIndependent B
      (Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b))) :
    ∃ (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5)),
      CoreData (fun i => (P.z (σ i), P.w (σ i))) (fun j => (P.a (τ j), P.b (τ j))) := by
  have hV := pp_coreData (B := B) (V := Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b))
    joint
  have hp : ppPoint (Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b)) =
      fun i => (P.z i, P.w i) := by
    funext i
    simp [ppPoint, PlaneParameters]
  have hq : ppAnchor (Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b)) =
      fun j => (P.a j, P.b j) := by
    funext j
    simp [ppAnchor, PlaneParameters]
  rw [hp, hq] at hV
  exact ⟨1, 1, hV⟩

end QuadClosurePlane

/-! ## The curve placement: the anchors are constants of the coefficient field -/

section CurvePlacement

open Polynomial

/-- The six left points of a curve placement. -/
def pcPoint (P : GridPositions F 6 5) (i : Fin 6) : F × F := (P.z i, P.w i)

/-- The five anchors of a curve placement. -/
def pcAnchor (P : GridPositions F 6 5) (j : Fin 5) : F × F := (P.a j, P.b j)

/-- A nonzero polynomial over an arbitrary coefficient field does not vanish at
an algebraically independent family. -/
theorem aeval_ne_zero_of_algIndep {K : Type*} [Field K] [Algebra K F] {ι : Type*} {v : ι → F}
    (hv : AlgebraicIndependent K v) {p : MvPolynomial ι K} (hp : p ≠ 0) :
    MvPolynomial.aeval v p ≠ 0 :=
  fun h => hp (hv.eq_zero_of_aeval_eq_zero p h)

/-- The area of two points of the independent placement and a third point whose
coordinates are constants of the coefficient field. -/
private noncomputable def pcAreaPoly {K : Type*} [CommRing K] {n : ℕ} (ca cb : K)
    (x₁ y₁ x₂ y₂ : Fin n × Fin 2) : MvPolynomial (Fin n × Fin 2) K :=
  (X x₂ - X x₁) * (MvPolynomial.C cb - X y₁) - (X y₂ - X y₁) * (MvPolynomial.C ca - X x₁)

/-- The area of two points with constant coordinates and one point of the
independent placement. -/
private noncomputable def pcAreaPolyR {K : Type*} [CommRing K] {n : ℕ} (ca cb ca' cb' : K)
    (x y : Fin n × Fin 2) : MvPolynomial (Fin n × Fin 2) K :=
  (MvPolynomial.C ca' - MvPolynomial.C ca) * (X y - MvPolynomial.C cb) -
    (MvPolynomial.C cb' - MvPolynomial.C cb) * (X x - MvPolynomial.C ca)

/-- The area of three points of the independent placement. -/
private noncomputable def pcAreaPoly3 {K : Type*} [CommRing K] {n : ℕ}
    (x₁ y₁ x₂ y₂ x₃ y₃ : Fin n × Fin 2) : MvPolynomial (Fin n × Fin 2) K :=
  (X x₂ - X x₁) * (X y₃ - X y₁) - (X y₂ - X y₁) * (X x₃ - X x₁)

theorem pcAreaPoly_ne_zero {K : Type*} [Field K] {n : ℕ} {ca cb : K} {i i' : Fin n}
    (h : i ≠ i') : pcAreaPoly ca cb (i, 0) (i, 1) (i', 0) (i', 1) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun s : Fin n × Fin 2 =>
    if s.1 = i then (if s.2 = 0 then ca + 1 else cb)
    else if s.1 = i' then (if s.2 = 0 then ca else cb + 1) else 0)) h0
  simp [pcAreaPoly, Ne.symm h] at h1

theorem pcAreaPolyR_ne_zero {K : Type*} [Field K] {n : ℕ} {ca cb ca' cb' : K}
    (h : ca ≠ ca') (i : Fin n) :
    pcAreaPolyR ca cb ca' cb' (i, 0) (i, 1) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun s : Fin n × Fin 2 =>
    if s.1 = i then (if s.2 = 0 then ca else cb + 1) else 0)) h0
  simp [pcAreaPolyR] at h1
  exact h (sub_eq_zero.mp h1).symm

theorem pcAreaPoly3_ne_zero {K : Type*} [Field K] {n : ℕ} {i i' i'' : Fin n}
    (h : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'') :
    pcAreaPoly3 (K := K) (i, 0) (i, 1) (i', 0) (i', 1) (i'', 0) (i'', 1) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun s : Fin n × Fin 2 =>
    if s.1 = i' then (if s.2 = 0 then (1 : K) else 0)
    else if s.1 = i'' then (if s.2 = 0 then 0 else 1) else 0)) h0
  simp [pcAreaPoly3, h, h2] at h1
  exact h3 h1.symm

/-- Two points of an algebraically independent plane placement and a third point
whose coordinates are constants of the coefficient field are never collinear. -/
theorem area_const_left_left {K : Type*} [Field K] [Algebra K F] {n : ℕ}
    {v : Fin n × Fin 2 → F} (hv : AlgebraicIndependent K v) {ca cb : K} {i i' : Fin n}
    (h : i ≠ i') :
    area (v (i, 0), v (i, 1)) (v (i', 0), v (i', 1))
      (algebraMap K F ca, algebraMap K F cb) ≠ 0 := by
  have hp := pcAreaPoly_ne_zero (K := K) (ca := ca) (cb := cb) h
  have hid : MvPolynomial.aeval v (pcAreaPoly ca cb (i, 0) (i, 1) (i', 0) (i', 1)) =
      area (v (i, 0), v (i, 1)) (v (i', 0), v (i', 1))
        (algebraMap K F ca, algebraMap K F cb) := by
    simp [pcAreaPoly, area]
  rw [← hid]
  exact aeval_ne_zero_of_algIndep hv hp

/-- Two points with constant coordinates of the coefficient field and one point of
an algebraically independent plane placement are never collinear, as long as the
two constant points have distinct first coordinates. -/
theorem area_const_const_left {K : Type*} [Field K] [Algebra K F] {n : ℕ}
    {v : Fin n × Fin 2 → F} (hv : AlgebraicIndependent K v) {ca cb ca' cb' : K}
    (h : ca ≠ ca') (i : Fin n) :
    area (algebraMap K F ca, algebraMap K F cb) (algebraMap K F ca', algebraMap K F cb')
      (v (i, 0), v (i, 1)) ≠ 0 := by
  have hp := pcAreaPolyR_ne_zero (K := K) (ca := ca) (cb := cb) (ca' := ca') (cb' := cb') h i
  have hid : MvPolynomial.aeval v (pcAreaPolyR ca cb ca' cb' (i, 0) (i, 1)) =
      area (algebraMap K F ca, algebraMap K F cb) (algebraMap K F ca', algebraMap K F cb')
        (v (i, 0), v (i, 1)) := by
    simp [pcAreaPolyR, area]
  rw [← hid]
  exact aeval_ne_zero_of_algIndep hv hp

/-- Three distinct points of an algebraically independent plane placement are
never collinear. -/
theorem area_three_left {K : Type*} [Field K] [Algebra K F] {n : ℕ}
    {v : Fin n × Fin 2 → F} (hv : AlgebraicIndependent K v) {i i' i'' : Fin n}
    (h : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'') :
    area (v (i, 0), v (i, 1)) (v (i', 0), v (i', 1)) (v (i'', 0), v (i'', 1)) ≠ 0 := by
  have hp := pcAreaPoly3_ne_zero (K := K) (i := i) (i' := i') (i'' := i'') h h2 h3
  have hid : MvPolynomial.aeval v
      (pcAreaPoly3 (K := K) (i, 0) (i, 1) (i', 0) (i', 1) (i'', 0) (i'', 1)) =
      area (v (i, 0), v (i, 1)) (v (i', 0), v (i', 1)) (v (i'', 0), v (i'', 1)) := by
    simp [pcAreaPoly3, area]
  rw [← hid]
  exact aeval_ne_zero_of_algIndep hv hp

/-- The `x`-coordinate of an anchor as a constant of the position field. -/
noncomputable def pcA (P : GridPositions F 6 5) (j : Fin 5) : PositionField B P.a :=
  ⟨P.a j, position_parameter_mem P.a j⟩

/-- The `y`-coordinate of an anchor as a constant of the position field, using the
locus equation to spend no generator on it. -/
noncomputable def pcB (P : GridPositions F 6 5) (g : B[X][X]) (hg : g ≠ 0)
    (right : OnCurve B g P.a P.b) (ha : AlgebraicIndependent B P.a) (j : Fin 5) :
    PositionField B P.a :=
  ⟨P.b j, position_second_mem P.a P.b g hg ha right j⟩

/-- Two left points and an anchor are never collinear, the anchor being a constant
of the position field. -/
theorem pc_area_left_left (P : GridPositions F 6 5) (g : B[X][X]) (hg : g ≠ 0)
    (right : OnCurve B g P.a P.b) (ha : AlgebraicIndependent B P.a)
    (hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w))
    {i i' : Fin 6} (h : i ≠ i') (j : Fin 5) :
    area (pcPoint P i) (pcPoint P i') (pcAnchor P j) ≠ 0 := by
  have h1 := area_const_left_left (K := PositionField B P.a) (v := PlaneParameters P.z P.w) hV
    (ca := pcA P j) (cb := pcB P g hg right ha j) h
  simpa [pcPoint, pcAnchor, pcA, pcB, PlaneParameters] using h1

/-- Two anchors and a left point are never collinear, the anchors being constants
of the position field. -/
theorem pc_area_anchor_anchor (P : GridPositions F 6 5) (g : B[X][X]) (hg : g ≠ 0)
    (right : OnCurve B g P.a P.b) (ha : AlgebraicIndependent B P.a)
    (hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w))
    {j j' : Fin 5} (h : j ≠ j') (i : Fin 6) :
    area (pcAnchor P j) (pcAnchor P j') (pcPoint P i) ≠ 0 := by
  have hca : pcA P j ≠ pcA P j' := fun hEq =>
    h (ha.injective (by simpa [pcA] using congrArg (fun x : PositionField B P.a => (x : F)) hEq))
  have h1 := area_const_const_left (K := PositionField B P.a) (v := PlaneParameters P.z P.w) hV
    (ca := pcA P j) (cb := pcB P g hg right ha j)
    (ca' := pcA P j') (cb' := pcB P g hg right ha j') hca i
  simpa [pcPoint, pcAnchor, pcA, pcB, PlaneParameters] using h1

/-- Three distinct left points are never collinear. -/
theorem pc_area_three_left (P : GridPositions F 6 5)
    (hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w))
    {i i' i'' : Fin 6} (h : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'') :
    area (pcPoint P i) (pcPoint P i') (pcPoint P i'') ≠ 0 := by
  have h1 := area_three_left (K := PositionField B P.a) (v := PlaneParameters P.z P.w) hV h h2 h3
  simpa [pcPoint, PlaneParameters] using h1

/-- The left `x`-coordinates of a curve placement are injective. -/
theorem pc_inj_left (P : GridPositions F 6 5)
    (hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w)) :
    Function.Injective (fun i : Fin 6 => (pcPoint P i).1) := by
  intro i i' h
  by_contra hne
  have h1 : PlaneParameters P.z P.w (i, (0 : Fin 2)) ≠ PlaneParameters P.z P.w (i', 0) :=
    hV.injective.ne (by simpa using hne)
  exact h1 (by simpa [pcPoint, PlaneParameters] using h)

/-- The anchor `x`-coordinates of a curve placement are injective. -/
theorem pc_inj_anchor (P : GridPositions F 6 5) (ha : AlgebraicIndependent B P.a) :
    Function.Injective (fun j : Fin 5 => (pcAnchor P j).1) := by
  intro j j' h
  by_contra hne
  exact ha.injective.ne (by simpa using hne) (by simpa [pcAnchor] using h)

/-- The left and anchor `x`-coordinates of a curve placement never coincide. -/
theorem pc_left_ne_anchor (P : GridPositions F 6 5)
    (joint : AlgebraicIndependent B (Sum.elim (PlaneParameters P.z P.w) P.a))
    (i : Fin 6) (j : Fin 5) : (pcPoint P i).1 ≠ (pcAnchor P j).1 := by
  intro h
  have h1 : Sum.elim (PlaneParameters P.z P.w) P.a (Sum.inl (i, (0 : Fin 2))) =
      Sum.elim (PlaneParameters P.z P.w) P.a (Sum.inr j) := by
    simpa [pcPoint, pcAnchor, PlaneParameters] using h
  have h2 := joint.injective h1
  simp at h2

end CurvePlacement

/-! ## Stage 1: six evaluation rows at three points and their unit vertical translates -/

open Polynomial Matrix

section FieldLevel

/-- The row of the quadratic evaluation matrix at a point. -/
def qRow {K : Type*} [Field K] (p : K × K) : Fin 6 → K :=
  ![1, p.1, p.2, p.1 ^ 2, p.1 * p.2, p.2 ^ 2]

theorem qRow_dot {K : Type*} [Field K] (c : Fin 6 → K) (p : K × K) :
    (∑ j, qRow p j * c j) = quad c p := by
  simp [qRow, quad, Fin.sum_univ_six]
  ring

/-- Three points together with their unit vertical translates. -/
def wPts {K : Type*} [Field K] (q : Fin 3 → K × K) : Fin 6 → K × K :=
  ![q 0, q 1, q 2, ((q 0).1, (q 0).2 + 1), ((q 1).1, (q 1).2 + 1), ((q 2).1, (q 2).2 + 1)]

/-- The six evaluation rows at three points and their unit vertical translates. -/
def wMat {K : Type*} [Field K] (q : Fin 3 → K × K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun r j => qRow (wPts q r) j

theorem affine_eq_zero_of_three {K : Type*} [Field K] {f g : K} {a : Fin 3 → K}
    (hinj : Function.Injective a) (h : ∀ j, f + g * a j = 0) : f = 0 ∧ g = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hne01 : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr (by
    intro hc; exact absurd (hinj hc) (by decide))
  have hne02 : a 0 - a 2 ≠ 0 := sub_ne_zero.mpr (by
    intro hc; exact absurd (hinj hc) (by decide))
  have hg1 : g * (a 0 - a 1) = 0 := by linear_combination h0 - h1
  have hg2 : g * (a 0 - a 2) = 0 := by linear_combination h0 - h2
  have hg : g = 0 := by
    rcases mul_eq_zero.mp hg1 with h' | h'
    · exact h'
    · exact (hne01 h').elim
  subst hg
  refine ⟨?_, rfl⟩
  simpa using h0

theorem quadratic_eq_zero_of_three {K : Type*} [Field K] {f g h : K} {a : Fin 3 → K}
    (hinj : Function.Injective a) (hq : ∀ j, f + g * a j + h * a j ^ 2 = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 := by
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have hne01 : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr (by
    intro hc; exact absurd (hinj hc) (by decide))
  have hne02 : a 0 - a 2 ≠ 0 := sub_ne_zero.mpr (by
    intro hc; exact absurd (hinj hc) (by decide))
  have hne12 : a 1 - a 2 ≠ 0 := sub_ne_zero.mpr (by
    intro hc; exact absurd (hinj hc) (by decide))
  have e1 : g + h * (a 0 + a 1) = 0 := by
    have h' : (a 0 - a 1) * (g + h * (a 0 + a 1)) = 0 := by linear_combination h0 - h1
    exact (mul_eq_zero.mp h').resolve_left hne01
  have e2 : g + h * (a 0 + a 2) = 0 := by
    have h' : (a 0 - a 2) * (g + h * (a 0 + a 2)) = 0 := by linear_combination h0 - h2
    exact (mul_eq_zero.mp h').resolve_left hne02
  have hh : h = 0 := by
    have h' : h * (a 1 - a 2) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp h').resolve_right hne12
  subst hh
  have hg : g = 0 := by simpa using e1
  subst hg
  refine ⟨?_, rfl, rfl⟩
  simpa using h0

/-- If a quadratic vanishes at three points with distinct first coordinates and at
their unit vertical translates, then it vanishes identically. -/
theorem quad_eq_zero_of_translates {K : Type*} [Field K] [CharZero K]
    {c : Fin 6 → K} {q : Fin 3 → K × K}
    (hx : Function.Injective fun j => (q j).1)
    (ha : area (q 0) (q 1) (q 2) ≠ 0)
    (h0 : ∀ j, quad c (q j) = 0) (h1 : ∀ j, quad c ((q j).1, (q j).2 + 1) = 0) :
    c = 0 := by
  have hdiff : ∀ j : Fin 3,
      c 5 * (2 * (q j).2 + 1) + (c 2 + c 4 * (q j).1) = 0 := by
    intro j
    have h1j := h1 j
    have h0j := h0 j
    simp only [quad] at h1j h0j ⊢
    linear_combination h1j - h0j
  by_cases hc5 : c 5 = 0
  · have hlin : ∀ j : Fin 3, c 2 + c 4 * (q j).1 = 0 := by
      intro j
      have := hdiff j
      rw [hc5] at this
      simpa using this
    have hquad : ∀ j : Fin 3, c 0 + c 1 * (q j).1 + c 3 * (q j).1 ^ 2 = 0 := by
      intro j
      have h0j := h0 j
      have h2j := hlin j
      simp only [quad, hc5] at h0j
      linear_combination h0j - (q j).2 * h2j
    obtain ⟨h2, h4⟩ := affine_eq_zero_of_three (f := c 2) (g := c 4) hx hlin
    obtain ⟨h0', h1', h3⟩ := quadratic_eq_zero_of_three (f := c 0) (g := c 1) (h := c 3) hx hquad
    funext j
    fin_cases j <;> simp [h0', h1', h2, h3, h4, hc5]
  · have hlin : ∀ j : Fin 3, c 5 * (2 * (q j).2 + 1) + c 4 * (q j).1 + c 2 = 0 := by
      intro j
      have := hdiff j
      linear_combination this
    have hzero : c 5 * area ((q 0).1, 2 * (q 0).2 + 1) ((q 1).1, 2 * (q 1).2 + 1)
        ((q 2).1, 2 * (q 2).2 + 1) = 0 := by
      have h0' := hlin 0
      have h1' := hlin 1
      have h2' := hlin 2
      simp only [area]
      linear_combination ((q 1).1 - (q 0).1) * h2' - ((q 2).1 - (q 0).1) * h1' +
        (((q 2).1 - (q 0).1) - ((q 1).1 - (q 0).1)) * h0'
    have hscale : area ((q 0).1, 2 * (q 0).2 + 1) ((q 1).1, 2 * (q 1).2 + 1)
        ((q 2).1, 2 * (q 2).2 + 1) = 2 * area (q 0) (q 1) (q 2) := by
      simp only [area]
      ring
    have h2a : 2 * area (q 0) (q 1) (q 2) = 0 := by
      rw [← hscale]
      exact (mul_eq_zero.mp hzero).resolve_left hc5
    exact absurd ((mul_eq_zero.mp h2a).resolve_left (by norm_num)) ha

/-- The six evaluation rows above are linearly independent. -/
theorem wMat_det_ne_zero {K : Type*} [Field K] [CharZero K] {q : Fin 3 → K × K}
    (hx : Function.Injective fun j => (q j).1)
    (ha : area (q 0) (q 1) (q 2) ≠ 0) :
    (wMat q).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hcne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have key : ∀ r : Fin 6, quad c (wPts q r) = 0 := by
    intro r
    have hr : (wMat q *ᵥ c) r = 0 := by rw [hc]; rfl
    rw [Matrix.mulVec_apply_eq_sum] at hr
    rw [← qRow_dot c (wPts q r)]
    exact hr
  have h0 : ∀ j : Fin 3, quad c (q j) = 0 := by
    intro j
    fin_cases j
    · simpa [wPts] using key 0
    · simpa [wPts] using key 1
    · simpa [wPts] using key 2
  have h1 : ∀ j : Fin 3, quad c ((q j).1, (q j).2 + 1) = 0 := by
    intro j
    fin_cases j
    · simpa [wPts] using key 3
    · simpa [wPts] using key 4
    · simpa [wPts] using key 5
  exact hcne (quad_eq_zero_of_translates hx ha h0 h1)

end FieldLevel

/-! ## Stage 2: the mixed anchor/plane evaluation matrix as a polynomial -/

section MixedMatrix

private noncomputable def pcRowC {K : Type*} [Field K] (p : K × K) :
    Fin 6 → MvPolynomial (Fin 6 × Fin 2) K :=
  fun j => MvPolynomial.C (qRow p j)

private noncomputable def pcRowV {K : Type*} [CommRing K] (i : Fin 6) :
    Fin 6 → MvPolynomial (Fin 6 × Fin 2) K :=
  ![(1 : MvPolynomial (Fin 6 × Fin 2) K), MvPolynomial.X (i, 0), MvPolynomial.X (i, 1),
    MvPolynomial.X (i, 0) ^ 2, MvPolynomial.X (i, 0) * MvPolynomial.X (i, 1),
    MvPolynomial.X (i, 1) ^ 2]

private noncomputable def pcMatP {K : Type*} [Field K] (q : Fin 3 → K × K) :
    Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 6 × Fin 2) K) :=
  Matrix.of fun r => ![pcRowC (q 0), pcRowC (q 1), pcRowC (q 2), pcRowV 0, pcRowV 1, pcRowV 2] r

private noncomputable def pcPtsF {K : Type*} [Field K] [Algebra K F] (v : Fin 6 × Fin 2 → F)
    (q : Fin 3 → K × K) : Fin 6 → F × F :=
  ![(algebraMap K F (q 0).1, algebraMap K F (q 0).2),
    (algebraMap K F (q 1).1, algebraMap K F (q 1).2),
    (algebraMap K F (q 2).1, algebraMap K F (q 2).2),
    (v ((0 : Fin 6), 0), v ((0 : Fin 6), 1)),
    (v ((1 : Fin 6), 0), v ((1 : Fin 6), 1)),
    (v ((2 : Fin 6), 0), v ((2 : Fin 6), 1))]

private noncomputable def pcMatF {K : Type*} [Field K] [Algebra K F] (v : Fin 6 × Fin 2 → F)
    (q : Fin 3 → K × K) : Matrix (Fin 6) (Fin 6) F :=
  Matrix.of fun r j => qRow (pcPtsF v q r) j

theorem aeval_pcMatP {K : Type*} [Field K] [Algebra K F] (v : Fin 6 × Fin 2 → F)
    (q : Fin 3 → K × K) :
    (MvPolynomial.aeval v).mapMatrix (pcMatP q) = pcMatF v q := by
  ext r j
  fin_cases r <;> fin_cases j <;>
    simp [pcMatP, pcMatF, pcPtsF, pcRowC, pcRowV, qRow]

theorem pcMatP_det_ne_zero {K : Type*} [Field K] [CharZero K] {q : Fin 3 → K × K}
    (hx : Function.Injective fun j => (q j).1) (ha : area (q 0) (q 1) (q 2) ≠ 0) :
    (pcMatP q).det ≠ 0 := by
  intro h0
  set σ : Fin 6 × Fin 2 → K := fun s =>
    ![![(q 0).1, (q 1).1, (q 2).1, 0, 0, 0] s.1,
      ![(q 0).2 + 1, (q 1).2 + 1, (q 2).2 + 1, 0, 0, 0] s.1] s.2 with hσ
  have h1 : MvPolynomial.eval σ (pcMatP q).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det] at h1
  have h2 : (MvPolynomial.eval σ).mapMatrix (pcMatP q) = wMat q := by
    ext r j
    fin_cases r <;> fin_cases j <;>
      simp [pcMatP, pcRowC, pcRowV, wMat, wPts, qRow, hσ]
  rw [h2] at h1
  exact wMat_det_ne_zero hx ha h1

theorem pcMatF_det_ne_zero {K : Type*} [Field K] [CharZero K] [Algebra K F]
    {v : Fin 6 × Fin 2 → F} (hv : AlgebraicIndependent K v) {q : Fin 3 → K × K}
    (hx : Function.Injective fun j => (q j).1) (ha : area (q 0) (q 1) (q 2) ≠ 0) :
    (pcMatF v q).det ≠ 0 := by
  have hp : (pcMatP q).det ≠ 0 := pcMatP_det_ne_zero hx ha
  have h := aeval_ne_zero_of_algIndep hv hp
  rw [AlgHom.map_det, aeval_pcMatP] at h
  exact h

theorem sum_pcMatF_mulVec {K : Type*} [Field K] [Algebra K F]
    (v : Fin 6 × Fin 2 → F) (q : Fin 3 → K × K) (c : Fin 6 → F) (r : Fin 6) :
    (pcMatF v q *ᵥ c) r = quad c (pcPtsF v q r) := by
  rw [Matrix.mulVec_apply_eq_sum]
  exact qRow_dot c (pcPtsF v q r)

end MixedMatrix

/-! ## Stage 3: anchor triples force the quadratic to vanish -/

section Anchors

variable [CharZero F]

/-- A quadratic vanishing at three non-collinear anchors and at the first four
plane points is zero. -/
theorem pc_quad_imp_zero (P : GridPositions F 6 5) (g : B[X][X]) (hg : g ≠ 0)
    (right : OnCurve B g P.a P.b) (ha : AlgebraicIndependent B P.a)
    (hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w))
    {j0 j1 j2 : Fin 5} (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2)
    (harea : area (pcAnchor P j0) (pcAnchor P j1) (pcAnchor P j2) ≠ 0)
    {c : Fin 6 → F} (hc0 : quad c (pcAnchor P j0) = 0)
    (hc1 : quad c (pcAnchor P j1) = 0) (hc2 : quad c (pcAnchor P j2) = 0)
    (hcp : ∀ i : Fin 6, i.val < 4 → quad c (pcPoint P i) = 0) : c = 0 := by
  set is : Fin 3 → Fin 5 := ![j0, j1, j2] with his
  have hisinj : Function.Injective is := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  set q : Fin 3 → (PositionField B P.a) × (PositionField B P.a) :=
    fun j => (pcA P (is j), pcB P g hg right ha (is j)) with hq
  have hareaK : area (q 0) (q 1) (q 2) ≠ 0 := by
    intro hK
    apply harea
    have hmap : ((area (q 0) (q 1) (q 2) : PositionField B P.a) : F) =
        area (pcAnchor P j0) (pcAnchor P j1) (pcAnchor P j2) := by
      simp [area, q, pcA, pcB, pcAnchor, his]
    rw [hK] at hmap
    simpa using hmap.symm
  have hx : Function.Injective fun j : Fin 3 => (q j).1 := by
    intro a b hab
    apply hisinj
    exact ha.injective (by simpa [q, pcA] using congrArg (fun x : PositionField B P.a => (x : F)) hab)
  have hM : (pcMatF (PlaneParameters P.z P.w) q).det ≠ 0 := pcMatF_det_ne_zero hV hx hareaK
  refine Matrix.eq_zero_of_mulVec_eq_zero hM ?_
  funext r
  rw [Pi.zero_apply, sum_pcMatF_mulVec]
  fin_cases r
  · simpa [pcPtsF, q, pcA, pcB, pcAnchor, his] using hc0
  · simpa [pcPtsF, q, pcA, pcB, pcAnchor, his] using hc1
  · simpa [pcPtsF, q, pcA, pcB, pcAnchor, his] using hc2
  · simpa [pcPtsF, pcPoint, PlaneParameters] using hcp 0 (by decide)
  · simpa [pcPtsF, pcPoint, PlaneParameters] using hcp 1 (by decide)
  · simpa [pcPtsF, pcPoint, PlaneParameters] using hcp 2 (by decide)

/-- Quadratic closure of the plane placement, with the anchor order given by a
permutation whose first three entries are non-collinear. -/
theorem pc_quadClosure_perm (P : GridPositions F 6 5) (g : B[X][X]) (hg : g ≠ 0)
    (right : OnCurve B g P.a P.b) (ha : AlgebraicIndependent B P.a)
    (hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w))
    (τ : Equiv.Perm (Fin 5))
    (harea : area (pcAnchor P (τ 0)) (pcAnchor P (τ 1)) (pcAnchor P (τ 2)) ≠ 0) :
    QuadClosure (pcPoint P) (fun j => pcAnchor P (τ j)) := by
  intro c h4 h3
  have h01 : τ 0 ≠ τ 1 := fun h => by simpa using τ.injective h
  have h02 : τ 0 ≠ τ 2 := fun h => by simpa using τ.injective h
  have h12 : τ 1 ≠ τ 2 := fun h => by simpa using τ.injective h
  have hc : c = 0 :=
    pc_quad_imp_zero P g hg right ha hV h01 h02 h12 harea (h3 0 (by decide)) (h3 1 (by decide))
      (h3 2 (by decide)) h4
  subst hc
  exact ⟨fun i => by simp [quad], fun j => by simp [quad]⟩

end Anchors

/-! ## Stage 4: the `planeCurve` branch of `CoreData` -/

section PlaneCurve

variable [CharZero F]

/-- The plane-curve case of the general-position core-data reduction. -/
theorem exists_coreData_of_planeCurve (P : GridPositions F 6 5) (g : B[X][X]) (hg : g ≠ 0)
    (right : OnCurve B g P.a P.b)
    (joint : AlgebraicIndependent B (Sum.elim (PlaneParameters P.z P.w) P.a))
    (_distinct : Function.Injective P.b) :
    ∃ (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5)),
      CoreData (fun i => (P.z (σ i), P.w (σ i))) (fun j => (P.a (τ j), P.b (τ j))) := by
  have ha : AlgebraicIndependent B P.a := joint.comp Sum.inr Sum.inr_injective
  have hV : AlgebraicIndependent (PositionField B P.a) (PlaneParameters P.z P.w) :=
    independent_over_positions _ _ joint
  have hinjL : Function.Injective fun i : Fin 6 => (pcPoint P i).1 := pc_inj_left P hV
  have hinjA : Function.Injective fun j : Fin 5 => (pcAnchor P j).1 := pc_inj_anchor P ha
  have hsep : ∀ i j, (pcPoint P i).1 ≠ (pcAnchor P j).1 := fun i j => pc_left_ne_anchor P joint i j
  have hareaL : area (pcPoint P 0) (pcPoint P 1) (pcPoint P 2) ≠ 0 :=
    pc_area_three_left P hV (by decide) (by decide) (by decide)
  have hmix1 : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' →
      area (pcPoint P i) (pcPoint P i') (pcAnchor P j) ≠ 0 :=
    fun i i' j h => pc_area_left_left P g hg right ha hV h j
  have hmix2 : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' →
      area (pcAnchor P j) (pcAnchor P j') (pcPoint P i) ≠ 0 :=
    fun j j' i h => pc_area_anchor_anchor P g hg right ha hV h i
  have hp : (pcPoint P) = fun i => (P.z i, P.w i) := by
    funext i
    simp [pcPoint]
  by_cases hline : OnLine (pcAnchor P)
  · have hcore : CoreData (pcPoint P) (pcAnchor P) :=
      ⟨hinjL, hinjA, hsep, Or.inr ⟨hmix1, hmix2, Or.inr (Or.inr (Or.inl ⟨hareaL, hline⟩))⟩⟩
    have hq : (pcAnchor P) = fun j => (P.a j, P.b j) := by
      funext j
      simp [pcAnchor]
    rw [hp, hq] at hcore
    exact ⟨1, 1, hcore⟩
  · rw [OnLine] at hline
    push Not at hline
    obtain ⟨i, hi⟩ := hline
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hi (by simp only [area]; ring)
    have hi1 : i ≠ 1 := by
      rintro rfl
      exact hi (by simp only [area]; ring)
    rcases eq_or_ne i 2 with rfl | hi2
    · have hqc : QuadClosure (pcPoint P) (pcAnchor P) :=
        pc_quadClosure_perm P g hg right ha hV 1 (by simpa using hi)
      have hcore : CoreData (pcPoint P) (pcAnchor P) :=
        ⟨hinjL, hinjA, hsep, Or.inr ⟨hmix1, hmix2,
          Or.inr (Or.inr (Or.inr ⟨hareaL, hi, hqc⟩))⟩⟩
      have hq : (pcAnchor P) = fun j => (P.a j, P.b j) := by
        funext j
        simp [pcAnchor]
      rw [hp, hq] at hcore
      exact ⟨1, 1, hcore⟩
    · set τ : Equiv.Perm (Fin 5) := Equiv.swap i 2 with hτdef
      have hτ0 : τ 0 = 0 := by
        simp [hτdef, Equiv.swap_apply_def, Ne.symm hi0, (by decide : (0 : Fin 5) ≠ 2)]
      have hτ1 : τ 1 = 1 := by
        simp [hτdef, Equiv.swap_apply_def, Ne.symm hi1, (by decide : (1 : Fin 5) ≠ 2)]
      have hτ2 : τ 2 = i := by
        simp [hτdef]
      have hareaτ : area (pcAnchor P (τ 0)) (pcAnchor P (τ 1)) (pcAnchor P (τ 2)) ≠ 0 := by
        rw [hτ0, hτ1, hτ2]
        exact hi
      have hqc : QuadClosure (pcPoint P) (fun j => pcAnchor P (τ j)) :=
        pc_quadClosure_perm P g hg right ha hV τ hareaτ
      have hinjA' : Function.Injective fun j : Fin 5 => (pcAnchor P (τ j)).1 :=
        hinjA.comp τ.injective
      have hmix2' : ∀ (j j' : Fin 5) (i' : Fin 6), j ≠ j' →
          area (pcAnchor P (τ j)) (pcAnchor P (τ j')) (pcPoint P i') ≠ 0 :=
        fun j j' i' h => hmix2 _ _ _ (fun hc => h (τ.injective hc))
      have hmix1' : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' →
          area (pcPoint P i) (pcPoint P i') (pcAnchor P (τ j)) ≠ 0 :=
        fun i i' j h => hmix1 i i' (τ j) h
      have hcore : CoreData (pcPoint P) (fun j => pcAnchor P (τ j)) :=
        ⟨hinjL, hinjA', fun i j => hsep i (τ j), Or.inr ⟨hmix1', hmix2',
          Or.inr (Or.inr (Or.inr ⟨hareaL, hareaτ, hqc⟩))⟩⟩
      have hq : (fun j => pcAnchor P (τ j)) = fun j => (P.a (τ j), P.b (τ j)) := by
        funext j
        simp [pcAnchor]
      rw [hp, hq] at hcore
      exact ⟨1, τ, hcore⟩

end PlaneCurve


open MvPolynomial Polynomial

variable {F : Type*} [Field F] {B : Subfield F}

section CurvePlane

/-- The position field generated by the curve parameters of the left block. -/
abbrev CurveField (B : Subfield F) (P : GridPositions F 6 5) : Type _ :=
  PositionField (ρ := Fin 6 × Fin 1) B (CurveParameters P.z)

/-- The left `x`-coordinate as a constant of the curve position field. -/
noncomputable def cpZ (B : Subfield F) (P : GridPositions F 6 5) (i : Fin 6) : CurveField B P :=
  ⟨P.z i, position_parameter_mem (CurveParameters P.z) (i, 0)⟩

/-- The left `y`-coordinate as a constant of the curve position field, using the
locus equation to spend no generator on it. -/
noncomputable def cpW (B : Subfield F) (P : GridPositions F 6 5) (f : B[X][X]) (hf : f ≠ 0)
    (left : OnCurve B f P.z P.w) (hz : AlgebraicIndependent B (CurveParameters P.z))
    (i : Fin 6) : CurveField B P :=
  ⟨P.w i,
    position_second_mem (CurveParameters P.z) (CurveParameters P.w) f hf hz
      (fun j => left j.1) (i, 0)⟩

/-- The left `x`-coordinates of a curve placement are injective. -/
theorem cp_inj_left (P : GridPositions F 6 5)
    (hz : AlgebraicIndependent B (CurveParameters P.z)) :
    Function.Injective P.z := by
  intro a b hab
  have h2 : CurveParameters P.z ((a, (0 : Fin 1))) = CurveParameters P.z ((b, 0)) := hab
  simpa using hz.injective h2

/-- Two left points with distinct first coordinates and one anchor are never
collinear, the left points being constants of the curve position field. -/
theorem cp_area_left_left (P : GridPositions F 6 5) (f : B[X][X]) (hf : f ≠ 0)
    (left : OnCurve B f P.z P.w) (hz : AlgebraicIndependent B (CurveParameters P.z))
    (hV : AlgebraicIndependent (CurveField B P) (PlaneParameters P.a P.b))
    {i i' : Fin 6} (h : i ≠ i') (j : Fin 5) :
    area (pcPoint P i) (pcPoint P i') (pcAnchor P j) ≠ 0 := by
  have hca : cpZ B P i ≠ cpZ B P i' := by
    intro hEq
    apply h
    apply cp_inj_left P hz
    have h2 : ((cpZ B P i : CurveField B P) : F) = ((cpZ B P i' : CurveField B P) : F) := by rw [hEq]
    simpa [cpZ] using h2
  have h1 := area_const_const_left (K := CurveField B P)
    (v := PlaneParameters P.a P.b) hV (ca := cpZ B P i) (cb := cpW B P f hf left hz i)
    (ca' := cpZ B P i') (cb' := cpW B P f hf left hz i') hca j
  simpa [pcPoint, pcAnchor, cpZ, cpW, PlaneParameters] using h1

/-- Two anchors and one left point are never collinear, the anchors being points
of an algebraically independent plane placement over the curve position field. -/
theorem cp_area_anchor_anchor (P : GridPositions F 6 5) (f : B[X][X]) (hf : f ≠ 0)
    (left : OnCurve B f P.z P.w) (hz : AlgebraicIndependent B (CurveParameters P.z))
    (hV : AlgebraicIndependent (CurveField B P) (PlaneParameters P.a P.b))
    {j j' : Fin 5} (h : j ≠ j') (i : Fin 6) :
    area (pcAnchor P j) (pcAnchor P j') (pcPoint P i) ≠ 0 := by
  have h1 := area_const_left_left (K := CurveField B P)
    (v := PlaneParameters P.a P.b) hV (ca := cpZ B P i) (cb := cpW B P f hf left hz i)
    (i := j) (i' := j') h
  simpa [pcPoint, pcAnchor, cpZ, cpW, PlaneParameters] using h1

/-- Three distinct anchors are never collinear. -/
theorem cp_area_three_anchor (P : GridPositions F 6 5)
    (hV : AlgebraicIndependent (CurveField B P) (PlaneParameters P.a P.b))
    {j j' j'' : Fin 5} (h : j ≠ j') (h2 : j ≠ j'') (h3 : j' ≠ j'') :
    area (pcAnchor P j) (pcAnchor P j') (pcAnchor P j'') ≠ 0 := by
  have h1 := area_three_left (K := CurveField B P) (v := PlaneParameters P.a P.b) hV h h2 h3
  simpa [pcAnchor, PlaneParameters] using h1

/-- The anchor `x`-coordinates of a curve--plane placement are injective. -/
theorem cp_inj_anchor_a (P : GridPositions F 6 5)
    (hV : AlgebraicIndependent (CurveField B P) (PlaneParameters P.a P.b)) :
    Function.Injective P.a := by
  intro j j' hjj
  have h2 : PlaneParameters P.a P.b ((j, (0 : Fin 2))) = PlaneParameters P.a P.b ((j', 0)) := hjj
  simpa using hV.injective h2

/-- The anchor `y`-coordinates of a curve--plane placement are injective. -/
theorem cp_inj_anchor_b (P : GridPositions F 6 5)
    (hV : AlgebraicIndependent (CurveField B P) (PlaneParameters P.a P.b)) :
    Function.Injective P.b := by
  intro j j' hjj
  have h2 : PlaneParameters P.a P.b ((j, (1 : Fin 2))) = PlaneParameters P.a P.b ((j', 1)) := hjj
  simpa using hV.injective h2

/-- The left and anchor `x`-coordinates of a curve--plane placement never
coincide. -/
theorem cp_left_ne_anchor (P : GridPositions F 6 5)
    (joint : AlgebraicIndependent B
      (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b)))
    (i : Fin 6) (j : Fin 5) : P.z i ≠ P.a j := by
  intro h
  have h1 : Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b) (Sum.inl (i, (0 : Fin 1))) =
      Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b) (Sum.inr (j, (0 : Fin 2))) := h
  have h2 := joint.injective h1
  simp at h2

end CurvePlane


open MvPolynomial Polynomial

variable {F : Type*} [Field F] {B : Subfield F}

section CurvePlaneInput

open Polynomial

/-- An irreducible curve is a nonzero bivariate polynomial. -/
theorem cp_f_ne_zero {g : B[X][X]} (hg : Irreducible (mapLocus (algebraMap B F) g)) :
    g ≠ 0 := by
  rintro rfl
  exact Irreducible.ne_zero hg (by simp [mapLocus])

/-- The left parameters of the curve--plane case are algebraically independent. -/
theorem cp_hz (P : GridPositions F 6 5)
    (joint : AlgebraicIndependent B
      (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b))) :
    AlgebraicIndependent B (CurveParameters P.z) :=
  joint.comp Sum.inl Sum.inl_injective

/-- The anchor parameters are algebraically independent over the curve position
field. -/
theorem cp_hV (P : GridPositions F 6 5)
    (joint : AlgebraicIndependent B
      (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b))) :
    AlgebraicIndependent (CurveField B P) (PlaneParameters P.a P.b) := by
  have hff : ((Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b)) ∘
      (Equiv.sumComm (Fin 6 × Fin 1) (Fin 5 × Fin 2)).symm) =
      Sum.elim (PlaneParameters P.a P.b) (CurveParameters P.z) := by
    funext s
    cases s <;> rfl
  have h1 : AlgebraicIndependent B
      (Sum.elim (PlaneParameters P.a P.b) (CurveParameters P.z)) :=
    (algebraicIndependent_equiv' _ hff).mpr joint
  exact independent_over_positions (PlaneParameters P.a P.b) (CurveParameters P.z) h1

end CurvePlaneInput

end GridRefinement.JointThirty


