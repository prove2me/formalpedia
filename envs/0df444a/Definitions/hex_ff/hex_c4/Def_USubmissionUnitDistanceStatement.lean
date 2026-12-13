-- Prove2me | Definitions.hex_ff.hex_c4.Def_USubmissionUnitDistanceStatement
-- name    : USubmissionUnitDistanceStatement
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:20:24.86155+00:00
-- url     : https://prove2.me/theorems/ffc49c84-862e-54b0-ae62-d1cc04d468f8
-- title:
--   U module Submission.UnitDistanceStatement
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Mathlib

/-! A proposed statement for the general final-grid obstruction. The coordinates
and individual edge equations are inputs. The conclusion rules out rectangular
label relations on the very same indexed edges. -/
namespace GridRefinement

universe u

variable {F : Type u} [Field F] [CharZero F]

structure GridPositions (F : Type u) (n m : ℕ) where
  z : Fin n → F
  w : Fin n → F
  a : Fin m → F
  b : Fin m → F

open Polynomial

abbrev PlaneParameters {n : ℕ} (a b : Fin n → F) : Fin n × Fin 2 → F :=
  fun ij => ![a ij.1,b ij.1] ij.2

abbrev CurveParameters {n : ℕ} (a : Fin n → F) : Fin n × Fin 1 → F := fun ij => a ij.1

def OnCurve {n : ℕ} (B : Subfield F) (f : B[X][X]) (a b : Fin n → F) : Prop :=
  ∀ i, f.eval₂ (aeval (a i)).toRingHom (b i) = 0

noncomputable abbrev mapLocus {B K : Type*} [Field B] [Field K]
    (f : B →+* K) : B[X][X] →+* K[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom f)

/-- The locus data used by the rank-two obstruction. All independence claims
refer to a single selection of left vertices and anchors. -/
inductive GeneralPosition {n m : ℕ} (B : Subfield F) (P : GridPositions F n m) : Prop
  | planePlane
      (joint : AlgebraicIndependent B
        (Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b)))
  | planeCurve (g : B[X][X]) (hg : g ≠ 0) (right : OnCurve B g P.a P.b)
      (joint : AlgebraicIndependent B (Sum.elim (PlaneParameters P.z P.w) P.a))
      (distinct : Function.Injective P.b)
  | curvePlane (f : B[X][X]) (hf : Irreducible (mapLocus (algebraMap B F) f))
      (degree : f.natDegree ≠ 0) (left : OnCurve B f P.z P.w)
      (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) (PlaneParameters P.a P.b)))
  | curveCurve (f g : B[X][X]) (hf : Irreducible (mapLocus (algebraMap B F) f))
      (hg : Irreducible (mapLocus (algebraMap B F) g))
      (fd : f.natDegree ≠ 0) (gd : g.natDegree ≠ 0)
      (fs : (Bivariate.swap f).natDegree = f.natDegree) (gs : (Bivariate.swap g).natDegree ≠ 0)
      (left : OnCurve B f P.z P.w) (right : OnCurve B g P.a P.b)
      (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a))
      (distinct : Function.Injective P.b)
      (nonunit : g ∣ f → ∀ s t : B, ∃ z w : F,
        f.eval₂ (aeval z).toRingHom w = 0 ∧ (z-(s : F))*(w-(t : F)) ≠ 1)

variable {k : Type u} [Field k] [CharZero k] [Algebra k F]

/-- The rectangle relations that the final step must exclude. The field here
is the small-height constant field, which need not equal the locus field. -/
def Rectangular {n m : ℕ} [NeZero n] [NeZero m] (labels : Fin n → Fin m → F) : Prop :=
  ∀ i j, ∃ c : k, labels i j * labels 0 0 = labels i 0 * labels 0 j * algebraMap k F c

/-- A grid shape certifies the obstruction if every generic placement with
transcendental distance labels has a failed rectangle relation. -/
def GridObstruction (n m : ℕ) [NeZero n] [NeZero m] : Prop :=
  ∀ (B : Subfield F) (I : F), I ^ 2 = -1 →
    ∀ (P : GridPositions F n m), GeneralPosition B P →
      ∀ (labels : Fin n → Fin m → F),
        (∀ i j, Transcendental k (labels i j)) →
        (∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - labels i j - (labels i j)⁻¹) →
        ¬ Rectangular (k := k) labels

variable [IsAlgClosed F]

/-- The finite obstruction over every ambient field and constant field. -/
abbrev UniversalGridObstruction (n m : ℕ) [NeZero n] [NeZero m] : Prop :=
  ∀ (k F : Type u) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [IsAlgClosed F], GridObstruction (k := k) (F := F) n m

/-- The score bounds the number of indexed edges on which the obstruction holds. -/
def Bound (v : ℕ) : Prop :=
  ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m),
    Fintype.card (Fin n × Fin m) ≤ v ∧ UniversalGridObstruction.{u} n m

end GridRefinement


