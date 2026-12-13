-- Prove2me | Definitions.hex_40.hex_85.Def_USubmissionJointThirtyClassification
-- name    : USubmissionJointThirtyClassification
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:46:03.091822+00:00
-- url     : https://prove2.me/theorems/4085f990-f16b-5fdf-92ab-8b3dd8277af0
-- title:
--   U module Submission.JointThirtyClassification
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_75.hex_ff.Def_USubmissionJointThirtyCoreClassify
import Definitions.hex_1c.hex_8b.Def_USubmissionJointThirtyQuad

namespace GridRefinement.JointThirty

open Polynomial

universe u
variable {F : Type u} [Field F] [CharZero F] (B : Subfield F)

omit [CharZero F] in
theorem area_cycle (x y z : F × F) : area x y z = area y z x := by
  cases x; cases y; cases z
  simp only [area]
  ring

omit [CharZero F] in
theorem area_swap (x y z : F × F) : area x y z = -area y x z := by
  cases x; cases y; cases z
  simp only [area]
  ring

omit [CharZero F] in
/-- No line through two different other vertices contains an independently
placed plane anchor; when the two vertices coincide the propagation is trivial. -/
theorem cp_propagatesRight (P : GridPositions F 6 5) {f : B[X][X]}
    (hf : f ≠ 0) (hl : OnCurve B f P.z P.w)
    (hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b))) :
    PropagatesRight (Sum.elim (pcPoint P) (pcAnchor P)) := by
  intro a b k hak hbk h
  by_cases hab : a = b
  · subst b
    intro j
    simp [area]
  have hz := cp_hz P hj
  have hV := cp_hV P hj
  exfalso
  rcases a with i | i <;> rcases b with j | j
  · exact cp_area_left_left P f hf hl hz hV (fun h => hab (congrArg Sum.inl h)) k h
  · have had : j ≠ k := fun he => hbk (congrArg Sum.inr he)
    exact cp_area_anchor_anchor P f hf hl hz hV had i ((area_cycle (pcPoint P i)
      (pcAnchor P j) (pcAnchor P k)).symm.trans h)
  · have had : i ≠ k := fun he => hak (congrArg Sum.inr he)
    have he : area (pcPoint P j) (pcAnchor P i) (pcAnchor P k) = 0 := by
      rw [area_swap (pcPoint P j), show area (pcAnchor P i) (pcPoint P j) (pcAnchor P k) = 0 from h, neg_zero]
    exact cp_area_anchor_anchor P f hf hl hz hV had j ((area_cycle (pcPoint P j)
      (pcAnchor P i) (pcAnchor P k)).symm.trans he)
  · exact cp_area_three_anchor P hV (fun he => hab (congrArg Sum.inr he))
      (fun he => hak (congrArg Sum.inr he)) (fun he => hbk (congrArg Sum.inr he)) h

omit [CharZero F] in
/-- Injectivity of all the abscissae, including across the two vertex families. -/
theorem vertexX_injective {P : GridPositions F 6 5} {δ : Type*} (Y : Fin 5 → δ → F)
    (t : δ) (hy : ∀ j, Y j t = P.a j)
    (h : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (fun jt : Fin 5 × δ => Y jt.1 jt.2))) :
    Function.Injective fun v => (Sum.elim (pcPoint P) (pcAnchor P) v).1 := by
  let e : Vertices → (Fin 6 × Fin 1) ⊕ (Fin 5 × δ) :=
    Sum.map (fun i => (i, 0)) (fun j => (j, t))
  have he : Function.Injective e := Sum.map_injective.mpr ⟨fun _ _ h => congrArg Prod.fst h,
    fun _ _ h => congrArg Prod.fst h⟩
  convert (h.comp e he).injective using 1
  funext v
  cases v with
  | inl i => rfl
  | inr j => exact (hy j).symm

/-- Write collinearity as a quadratic with only constant and linear coefficients. -/
theorem area_eq_zero_of_generic_curve (C : Subfield F) (hBC : B ≤ C)
    {f : B[X][X]} (hf : Irreducible (mapLocus (algebraMap B F) f)) (fd : f.natDegree ≠ 0)
    (x y p q : F × F) (hx : x.1 ∈ C ∧ x.2 ∈ C) (hy : y.1 ∈ C ∧ y.2 ∈ C)
    (ht : Transcendental C p.1)
    (hp : f.eval₂ (aeval p.1).toRingHom p.2 = 0)
    (hq : f.eval₂ (aeval q.1).toRingHom q.2 = 0)
    (h : area x y p = 0) : area x y q = 0 := by
  let x₁ : C := ⟨x.1, hx.1⟩
  let x₂ : C := ⟨x.2, hx.2⟩
  let a : C := ⟨y.1, hy.1⟩ - x₁
  let b : C := ⟨y.2, hy.2⟩ - x₂
  let c : Fin 6 → C := ![b * x₁ - a * x₂, -b, a, 0, 0, 0]
  have he (t : F × F) : quad (fun k => (c k : F)) t = area x y t := by
    simp [quad, c, a, b, x₁, x₂, area]
    ring
  rw [← he]
  exact quad_zero_of_curve_generic B C hBC hf fd p q ht hp hq c ((he p).trans h)

theorem propagateLeft_from_row (P : GridPositions F 6 5) {f : B[X][X]}
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (fd : f.natDegree ≠ 0)
    (hl : OnCurve B f P.z P.w)
    (hrow : ∀ i : Fin 6, ∃ C : Subfield F, B ≤ C ∧ Transcendental C (P.z i) ∧
      ∀ v : Vertices, v ≠ .inl i →
        let x := Sum.elim (pcPoint P) (pcAnchor P) v
        x.1 ∈ C ∧ x.2 ∈ C) : PropagatesLeft (Sum.elim (pcPoint P) (pcAnchor P)) := by
  intro a b i ha hb h j
  obtain ⟨C, hBC, ht, hm⟩ := hrow i
  exact area_eq_zero_of_generic_curve B C hBC hf fd _ _ (pcPoint P i) (pcPoint P j)
    (hm a ha) (hm b hb) ht (hl i) (hl j) h

/-- The selected left abscissa is generic over the rest of a curve–plane grid. -/
theorem cp_propagatesLeft_geom (P : GridPositions F 6 5) (f : B[X][X])
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (fd : f.natDegree ≠ 0)
    (hl : OnCurve B f P.z P.w)
    (hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b))) :
    PropagatesLeft (Sum.elim (pcPoint P) (pcAnchor P)) := by
  apply propagateLeft_from_row B P hf fd hl
  intro i
  refine ⟨curvePlaneRowField B P i, fun _ hx => curvePlaneRow_base_mem B P i hx,
    curvePlaneRow_transcendental B P hj i, ?_⟩
  intro v hv
  cases v with
  | inl k =>
    have hk : k ≠ i := fun h => hv (congrArg Sum.inl h)
    exact ⟨curvePlaneRow_z_mem B P i hk,
      curvePlaneRow_w_mem B P (cp_f_ne_zero hf) (cp_hz P hj) hl i hk⟩
  | inr j => exact ⟨curvePlaneRow_anchor_mem B P i j 0, curvePlaneRow_anchor_mem B P i j 1⟩

/-- The selected left abscissa is generic over the rest of a curve–curve grid. -/
theorem cc_propagatesLeft_geom (P : GridPositions F 6 5) (f g : B[X][X])
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (hg : Irreducible (mapLocus (algebraMap B F) g))
    (fd : f.natDegree ≠ 0) (hl : OnCurve B f P.z P.w) (hr : OnCurve B g P.a P.b)
    (hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a)) :
    PropagatesLeft (Sum.elim (pcPoint P) (pcAnchor P)) := by
  apply propagateLeft_from_row B P hf fd hl
  intro i
  refine ⟨curveCurveRowField B P i, fun _ hx => curveCurveRow_base_mem B P i hx,
    curveCurveRow_transcendental B P hj i, ?_⟩
  intro v hv
  cases v with
  | inl k =>
    have hk : k ≠ i := fun h => hv (congrArg Sum.inl h)
    exact ⟨curveCurveRow_z_mem B P i hk,
      curveCurveRow_w_mem B P (cp_f_ne_zero hf) (hj.comp Sum.inl Sum.inl_injective) hl i hk⟩
  | inr j =>
    exact ⟨curveCurveRow_a_mem B P i j,
      curveCurveRow_b_mem B P (cp_f_ne_zero hg) (hj.comp Sum.inr Sum.inr_injective) hr i j⟩

/-- The right side in a curve–curve placement propagates collinearity. -/
theorem cc_propagatesRight (P : GridPositions F 6 5) {f g : B[X][X]}
    (hf : f ≠ 0) (hg : Irreducible (mapLocus (algebraMap B F) g)) (gd : g.natDegree ≠ 0)
    (hl : OnCurve B f P.z P.w) (hr : OnCurve B g P.a P.b)
    (hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a)) :
    PropagatesRight (Sum.elim (pcPoint P) (pcAnchor P)) := by
  let e : (Fin 5 × Fin 1) ⊕ (Fin 6 × Fin 1) → (Fin 6 × Fin 1) ⊕ Fin 5 :=
    Sum.elim (fun jt => .inr jt.1) Sum.inl
  have hai : AlgebraicIndependent B (Sum.elim (CurveParameters P.a) (CurveParameters P.z)) := by
    have he : Function.Injective e := by
      apply Sum.elim_injective.mpr
      exact ⟨Sum.inr_injective.comp (fun i j h => Prod.ext h (Subsingleton.elim _ _)),
        Sum.inl_injective, fun _ _ => by simp⟩
    convert hj.comp e he using 1
    funext x
    cases x <;> rfl
  have ha := hai.comp Sum.inl Sum.inl_injective
  have hz := hj.comp Sum.inl Sum.inl_injective
  intro a b k hak hbk h t
  let r : ({j : Fin 5 // j ≠ k} × Fin 1) ⊕ (Fin 6 × Fin 1) → F :=
    Sum.elim (fun p => CurveParameters P.a (p.1.1, p.2)) (CurveParameters P.z)
  let C := (PositionField B r).toSubfield
  have ht := (independent_row_block B (CurveParameters P.a) (CurveParameters P.z) hai k).transcendental 0
  let x := Sum.elim (pcPoint P) (pcAnchor P)
  have hm (v : Vertices) (hv : v ≠ .inr k) : (x v).1 ∈ C ∧ (x v).2 ∈ C := by
    cases v with
    | inl i => exact ⟨position_parameter_mem r (Sum.inr (i, 0)),
        ordinate_mem_positions B r (Sum.inr (i, 0)) _ hf (hz.transcendental (i, 0)) (hl i)⟩
    | inr j =>
      exact omitPointField_curve_mem B P.a P.b (CurveParameters P.z)
        (cp_f_ne_zero hg) hr ha k j (fun h => hv (congrArg Sum.inr h))
  exact area_eq_zero_of_generic_curve B C (fun _ hx => position_base_mem r hx) hg gd
    (x a) (x b) (pcAnchor P k) (pcAnchor P t) (hm a hak) (hm b hbk) ht (hr k) (hr t) h

/-- The curve–plane classification given propagation on the curve side. -/
theorem cp_coreData_of_propagates (P : GridPositions F 6 5) {f : B[X][X]}
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (fd : f.natDegree ≠ 0)
    (hl : OnCurve B f P.z P.w)
    (hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b)))
    (hprop : PropagatesLeft (Sum.elim (pcPoint P) (pcAnchor P))) :
    CoreData (pcPoint P) (pcAnchor P) :=
  coreData_of_propagates _ _ (vertexX_injective B (fun j t => PlaneParameters P.a P.b (j,t)) 0
    (fun _ => rfl) hj) hprop (cp_propagatesRight B P (cp_f_ne_zero hf) hl hj)
    (cp_quadClosure B P f hf fd hl hj)

/-- The curve–curve classification given propagation on both curve sides. -/
theorem cc_coreData_of_propagates (P : GridPositions F 6 5) {f g : B[X][X]}
    (hf : Irreducible (mapLocus (algebraMap B F) f)) (hg : Irreducible (mapLocus (algebraMap B F) g))
    (fd : f.natDegree ≠ 0) (gd : g.natDegree ≠ 0)
    (hl : OnCurve B f P.z P.w) (hr : OnCurve B g P.a P.b)
    (hj : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a))
    (hL : PropagatesLeft (Sum.elim (pcPoint P) (pcAnchor P)))
    (hR : PropagatesRight (Sum.elim (pcPoint P) (pcAnchor P))) :
    CoreData (pcPoint P) (pcAnchor P) := by
  have h : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (CurveParameters P.a)) := by
    let e : (Fin 6 × Fin 1) ⊕ (Fin 5 × Fin 1) → (Fin 6 × Fin 1) ⊕ Fin 5 := Sum.map id Prod.fst
    have he : Function.Injective e := Sum.map_injective.mpr ⟨Function.injective_id,
      fun x y h => Prod.ext h (Subsingleton.elim _ _)⟩
    convert hj.comp e he using 1
    funext s
    cases s <;> rfl
  exact coreData_of_propagates _ _ (vertexX_injective B (fun j (_ : Fin 1) => P.a j) 0 (fun _ => rfl) h)
    hL hR (cc_quadClosure B P f g hf hg fd gd hl hr hj)

end GridRefinement.JointThirty


