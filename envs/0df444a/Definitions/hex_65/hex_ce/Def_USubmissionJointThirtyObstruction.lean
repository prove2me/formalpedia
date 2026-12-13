-- Prove2me | Definitions.hex_65.hex_ce.Def_USubmissionJointThirtyObstruction
-- name    : USubmissionJointThirtyObstruction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:42:50.810523+00:00
-- url     : https://prove2.me/theorems/65ce56c5-786e-5238-96de-11cb1a12b116
-- title:
--   U module Submission.JointThirtyObstruction
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_0e.hex_33.Def_USubmissionJointThirtyCore
import Definitions.hex_0a.hex_9e.Def_USubmissionJointThirtyGeneric
import Definitions.hex_84.hex_09.Def_USubmissionJointThirtyLabels
import Definitions.hex_e9.hex_98.Def_USubmissionJointThirtyReindex
import Definitions.hex_23.hex_d6.Def_USubmissionJointThirtyRational
import Definitions.hex_3c.hex_a9.Def_USubmissionJointThirtySystem

namespace GridRefinement.JointThirty

open Polynomial OAI.PlanarUnitDistances.Radicals

universe u

variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]

/-- The algebraic contradiction once the two geometric inputs have been supplied
on the same `6 × 5` grid. -/
theorem not_rectangular_of_core (B : Subfield F) (P : GridPositions F 6 5)
    (hcore : CoreData (fun i => (P.z i, P.w i)) (fun j => (P.a j, P.b j)))
    (hsq : SquareIndependent (gridRadList B P))
    (l : Fin 6 → Fin 5 → F) (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹) :
    ¬ Rectangular (k := k) l := by
  intro hrect
  let G : LabelGrid k F 6 5 := ⟨P.z, P.w, P.a, P.b, l, ht, hrect, hd⟩
  obtain ⟨H, U, A, T, heq, hne⟩ := LabelGrid.exists_joint_system G
  let K := positions B P
  let p : Fin 6 → K × K := fun i => (⟨P.z i, z_mem_positions B P i⟩, ⟨P.w i, w_mem_positions B P i⟩)
  let q : Fin 5 → K × K := fun j => (⟨P.a j, a_mem_positions B P j⟩, ⟨P.b j, b_mem_positions B P j⟩)
  have hall := Linear.joint_solution_constants K.subtype p q (gridRadK B P) (labelRoot l)
    (labelRoot_sq B ht hd) hsq (eqOnComplement_of_coreData _ _ hcore) H U A T heq
  exact hne 0 0 (hall 0 0)

/-- A completed branch of the 30-edge obstruction: both point families generic
in the plane. This does not assert an obstruction for the remaining loci. -/
theorem not_rectangular_planePlane (B : Subfield F) (P : GridPositions F 6 5)
    (hp : AlgebraicIndependent B (Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b)))
    (l : Fin 6 → Fin 5 → F) (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹) :
    ¬ Rectangular (k := k) l := by
  have hcore : CoreData (fun i => (P.z i, P.w i)) (fun j => (P.a j, P.b j)) := by
    let v := Sum.elim (PlaneParameters P.z P.w) (PlaneParameters P.a P.b)
    have hl : ppPoint v = (fun i => (P.z i, P.w i)) := by
      funext i
      simp [v, ppPoint, PlaneParameters]
    have hr : ppAnchor v = (fun j => (P.a j, P.b j)) := by
      funext j
      simp [v, ppAnchor, PlaneParameters]
    simpa only [hl, hr] using pp_coreData (V := v) hp
  exact not_rectangular_of_core B P hcore
    (squareIndependent_of_planePlane B P hp (gridRad_ne_zero B ht hd)) l ht hd

omit [CharZero k] [CharZero F] in
/-- Restore the rectangle relation after permuting both families, even though
its base row and column are fixed at index zero in the statement. -/
theorem rectangular_reindex (l : Fin 6 → Fin 5 → F)
    (ht : ∀ i j, Transcendental k (l i j)) (h : Rectangular (k := k) l)
    (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5)) :
    Rectangular (k := k) (fun i j => l (σ i) (τ j)) := by
  let G (i : Fin 6) (j : Fin 5) := l i 0 * l 0 j
  have hl (i : Fin 6) (j : Fin 5) : l i j ≠ 0 := fun h => ht i j (h ▸ isAlgebraic_zero)
  intro i j
  obtain ⟨c, hc⟩ := h (σ i) (τ j)
  obtain ⟨d, hd⟩ := h (σ 0) (τ 0)
  obtain ⟨e, he⟩ := h (σ i) (τ 0)
  obtain ⟨f, hf⟩ := h (σ 0) (τ j)
  refine ⟨c*d/(e*f), ?_⟩
  change l (σ i) (τ j) * l (σ 0) (τ 0) =
    l (σ i) (τ 0) * l (σ 0) (τ j) * algebraMap k F (c*d/(e*f))
  have he0 : algebraMap k F e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at he
    exact mul_ne_zero (hl _ _) (hl _ _) he
  have hf0 : algebraMap k F f ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf
    exact mul_ne_zero (hl _ _) (hl _ _) hf
  have hk (x : F) (i : Fin 6) (j : Fin 5) (hx : l i j * l 0 0 = G i j * x) :
      l i j = G i j * x / l 0 0 := (eq_div_iff (hl 0 0)).mpr hx
  rw [hk _ _ _ hc, hk _ _ _ hd, hk _ _ _ he, hk _ _ _ hf, map_div₀, map_mul, map_mul]
  unfold G
  field_simp [hl, he0, hf0]

/-- The geometric hypotheses may be supplied with a convenient ordering of the
vertices. The square independence hypothesis is required on the reordered grid. -/
theorem not_rectangular_of_reindexed_core (B : Subfield F) (P : GridPositions F 6 5)
    (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5))
    (hcore : CoreData (fun i => (P.z (σ i), P.w (σ i))) (fun j => (P.a (τ j), P.b (τ j))))
    (hsq : SquareIndependent (gridRadList B (reindexPositions P σ τ)))
    (l : Fin 6 → Fin 5 → F) (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹) :
    ¬ Rectangular (k := k) l := by
  intro h
  exact not_rectangular_of_core B (reindexPositions P σ τ) hcore hsq
    (fun i j => l (σ i) (τ j)) (fun i j => ht (σ i) (τ j)) (fun i j => hd (σ i) (τ j))
    (rectangular_reindex l ht h σ τ)

/-- The right-hand locus need not be irreducible in the plane–curve case. -/
theorem not_rectangular_planeCurve (B : Subfield F) (P : GridPositions F 6 5)
    (g : B[X][X]) (hg : g ≠ 0) (right : OnCurve B g P.a P.b)
    (joint : AlgebraicIndependent B (Sum.elim (PlaneParameters P.z P.w) P.a))
    (distinct : Function.Injective P.b)
    (l : Fin 6 → Fin 5 → F) (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹) :
    ¬ Rectangular (k := k) l := by
  obtain ⟨σ, τ, hcore⟩ := exists_coreData_of_planeCurve (B := B) P g hg right joint distinct
  let P' := reindexPositions P σ τ
  have hj : AlgebraicIndependent B (Sum.elim (PlaneParameters P'.z P'.w) P'.a) := by
    convert joint.comp _ (((σ.prodCongr (Equiv.refl (Fin 2))).sumCongr τ).injective) using 1
    funext x
    cases x <;> rfl
  exact not_rectangular_of_reindexed_core B P σ τ hcore
    (squareIndependent_of_planeCurve B P' g hg (fun j => right (τ j)) hj
      (gridRad_ne_zero B (fun i j => ht (σ i) (τ j)) (fun i j => hd (σ i) (τ j)))) l ht hd

/-- Given the generic core classification, the joint system obstructs all
rectangular labels on the `6 × 5` grid. -/
theorem grid_obstruction_of_generic_core [IsAlgClosed F]
    (core : ∀ (B : Subfield F) (P : GridPositions F 6 5), GeneralPosition B P →
      ∃ (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5)),
        CoreData (fun i => (P.z (σ i), P.w (σ i))) (fun j => (P.a (τ j), P.b (τ j)))) :
    GridObstruction (k := k) (F := F) 6 5 := by
  intro B _ _ P hpos l ht hd
  obtain ⟨σ, τ, hcore⟩ := core B P hpos
  exact not_rectangular_of_reindexed_core B P σ τ hcore
    (squareIndependent_of_generalPosition B _ (generalPosition_reindex hpos σ τ)
      (gridRad_ne_zero B (fun i j => ht (σ i) (τ j)) (fun i j => hd (σ i) (τ j)))) l ht hd

end GridRefinement.JointThirty


