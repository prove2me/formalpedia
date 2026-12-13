-- Prove2me | Definitions.hex_c1.hex_b0.Def_USubmissionAnchorPositions
-- name    : USubmissionAnchorPositions
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:20:02.694285+00:00
-- url     : https://prove2.me/theorems/c1b07fa2-ba82-5890-8283-9506eec621b9
-- title:
--   U module Submission.AnchorPositions
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_5c.hex_e0.Def_USubmissionPreparedGrid

namespace GridRefinement
open Polynomial OAI.PlanarUnitDistances

universe u
variable {F : Type u} [Field F] [CharZero F] {B : Subfield F}
variable {ι ρ : Type*}

omit [CharZero F] in
/-- No independent generator is spent on the other coordinate of a curve
anchor: the locus equation gives an algebraic relation whose leading
coefficient survives evaluation at its transcendental parameter. -/
lemma second_coordinate_algebraic
    (f : B[X][X]) (hf : f ≠ 0) (a b : F) (ha : Transcendental B a)
    {C : Subfield F} (hBC : B ≤ C) (haC : a ∈ C)
    (hb : f.eval₂ (aeval a).toRingHom b = 0) : IsAlgebraic C b := by
  let a' : C := ⟨a, haC⟩
  let c : B →+* C := Subfield.inclusion hBC
  let φ : B[X] →+* C := eval₂RingHom c a'
  have hφ : (algebraMap C F).comp φ = (aeval a).toRingHom := by
    ext x <;> simp [φ, c, a'] <;> rfl
  refine ⟨f.map φ, ?_, ?_⟩
  · intro h
    have hl : φ f.leadingCoeff ≠ 0 := by
      intro hl
      apply GenericCurve.fiber_leadingCoeff_ne_zero f hf a ha
      have hz : ((algebraMap C F).comp φ) f.leadingCoeff = 0 :=
        congrArg (algebraMap C F) hl
      rw [hφ] at hz
      exact hz
    apply hl
    have hc := congrArg (fun p : C[X] => p.coeff f.natDegree) h
    have hcoeff : φ (f.coeff f.natDegree) = 0 := by
      simpa only [coeff_map, coeff_zero] using hc
    simpa only [leadingCoeff] using hcoeff
  · change (f.map φ).eval₂ (algebraMap C F) b = 0
    simpa only [eval₂_map, hφ] using hb

abbrev PositionField (B : Subfield F) (r : ρ → F) :=
  algebraicClosure (IntermediateField.adjoin B (Set.range r)) F

omit [CharZero F] in
lemma position_base_mem (r : ρ → F) {x : F} (hx : x ∈ B) : x ∈ PositionField B r := by
  rw [mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨x, (IntermediateField.adjoin B (Set.range r)).algebraMap_mem
    (⟨x, hx⟩ : B)⟩ : IntermediateField.adjoin B (Set.range r))

omit [CharZero F] in
lemma position_parameter_mem (r : ρ → F) (j : ρ) : r j ∈ PositionField B r := by
  rw [mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨r j, IntermediateField.subset_adjoin B _ ⟨j, rfl⟩⟩ :
    IntermediateField.adjoin B (Set.range r))

omit [CharZero F] in
lemma position_second_mem (a b : ρ → F) (f : B[X][X]) (hf : f ≠ 0)
    (ha : AlgebraicIndependent B a) (hb : ∀ j, f.eval₂ (aeval (a j)).toRingHom (b j) = 0)
    (j : ρ) : b j ∈ PositionField B a := by
  rw [mem_algebraicClosure_iff]
  apply second_coordinate_algebraic f hf (a j) (b j) (ha.transcendental j) _ _ (hb j)
  · intro x hx
    exact (IntermediateField.adjoin B (Set.range a)).algebraMap_mem (⟨x, hx⟩ : B)
  · exact IntermediateField.subset_adjoin B _ ⟨j, rfl⟩

omit [CharZero F] in
lemma position_imaginary_mem (r : ρ → F) (I : F) (hI : I^2 = -1) :
    I ∈ PositionField B r := by
  rw [mem_algebraicClosure_iff]
  refine ⟨X^2+1, ?_, ?_⟩
  · have hn : (X^2+1 : (IntermediateField.adjoin B (Set.range r))[X]).natDegree = 2 := by
      exact natDegree_X_pow_add_C
    exact ne_zero_of_natDegree_gt (n := 0)
      (show 0 < (X^2+1 : (IntermediateField.adjoin B (Set.range r))[X]).natDegree by
        rw [hn]
        omega)
  · simp [hI]

omit [CharZero F] in
lemma independent_over_positions {n : ℕ} {δ : Type*} [Fintype δ]
    (x : Fin n × δ → F) (r : ρ → F)
    (h : AlgebraicIndependent B (Sum.elim x r)) : AlgebraicIndependent (PositionField B r) x :=
  (independent_over_anchor_parameters x r h).algebraicClosure

end GridRefinement


