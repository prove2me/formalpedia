-- Prove2me | Definitions.hex_23.hex_d6.Def_USubmissionJointThirtyRational
-- name    : USubmissionJointThirtyRational
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:32:27.215984+00:00
-- url     : https://prove2.me/theorems/23d60529-43d4-59f1-8930-94573152c7d8
-- title:
--   U module Submission.JointThirtyRational
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_6b.hex_f2.Def_USubmissionJointThirtyRadicals

/-! Square independence when both families lie on the same line or circle. -/
namespace GridRefinement.JointThirty

open Polynomial OAI.PlanarUnitDistances OAI.PlanarUnitDistances.Radicals

universe u
variable {F : Type u} [Field F] [CharZero F] [IsAlgClosed F]
variable (B : Subfield F) (P : GridPositions F 6 5)

omit [IsAlgClosed F] in
/-- A rational row model is sufficient if every other vertex lies in the constant field. -/
theorem prod_ne_sq_of_rational_row (i : Fin 6) (D : Subfield F) [IsAlgClosed D]
    (hBD : B ≤ D) (hz : ∀ k, k ≠ i → P.z k ∈ D) (hw : ∀ k, k ≠ i → P.w k ∈ D)
    (a b : Fin 5 → D) (ha : ∀ j, (a j : F) = P.a j) (hb : ∀ j, (b j : F) = P.b j)
    (ht : Transcendental D (P.z i)) (w : RatFunc D)
    (hwi : GenericCurve.ratEval (P.z i) ht w = P.w i)
    (hrow : ∀ J : Finset (Fin 5), J.Nonempty → ∀ y : RatFunc D,
      (∏ j ∈ J, let d := (RatFunc.X - RatFunc.C (a j)) * (w - RatFunc.C (b j)); d * (d - 4)) ≠ y^2)
    (hne : ∀ e : Edges, gridRad P e ≠ 0)
    (s : Finset Edges) (hs : ∃ e ∈ s, e.1 = i) (y : positions B P) :
    (∏ e ∈ s, gridRadK B P e) ≠ y^2 := by
  let φ : RatFunc D →+* F := (GenericCurve.ratEval (P.z i) ht).toRingHom
  have hφX : φ RatFunc.X = P.z i := GenericCurve.ratEval_X (P.z i) ht
  have hφC (x : D) : φ (RatFunc.C x) = (x : F) := GenericCurve.ratEval_C (P.z i) ht x
  have hφw : φ w = P.w i := hwi
  let z' (k : Fin 6) : RatFunc D := if h : k = i then RatFunc.X else RatFunc.C ⟨P.z k, hz k h⟩
  let w' (k : Fin 6) : RatFunc D := if h : k = i then w else RatFunc.C ⟨P.w k, hw k h⟩
  have hz' (k : Fin 6) : φ (z' k) = P.z k := by
    by_cases h : k = i
    · simp [z', h, hφX]
    · simp [z', h, hφC]
  have hw' (k : Fin 6) : φ (w' k) = P.w k := by
    by_cases h : k = i
    · simp [w', h, hφw]
    · simp [w', h, hφC]
  let d (e : Edges) := (z' e.1 - RatFunc.C (a e.2)) * (w' e.1 - RatFunc.C (b e.2))
  let r (e : Edges) := d e * (d e - 4)
  have hr (e : Edges) : φ (r e) = gridRad P e := by
    simp only [r, d, gridRad, gridDist, map_mul, map_sub, map_ofNat, hz', hw', hφC, ha, hb]
  refine prod_ne_sq_of_row_factor B P φ φ.injective r hr ?_ i ?_ ?_ s hs y
  · apply Subfield.closure_le.mpr
    rintro x (hx | ⟨⟨k, t⟩, rfl⟩)
    · exact RingHom.mem_fieldRange.mpr ⟨RatFunc.C ⟨x, hBD hx⟩, hφC _⟩
    · apply RingHom.mem_fieldRange.mpr
      rcases k with k | j <;> fin_cases t
      · exact ⟨z' k, hz' k⟩
      · exact ⟨w' k, hw' k⟩
      · exact ⟨RatFunc.C (a j), (hφC _).trans (ha _)⟩
      · exact ⟨RatFunc.C (b j), (hφC _).trans (hb _)⟩
  · intro e he
    let δ : D := (⟨P.z e.1, hz e.1 he⟩ - a e.2) * (⟨P.w e.1, hw e.1 he⟩ - b e.2)
    have heq : r e = RatFunc.C (δ * (δ - 4)) := by
      simp only [r, d, z', w', dif_neg he, δ, map_mul, map_sub, map_ofNat]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (δ * (δ - 4)) (n := 2) (by decide)
    refine ⟨RatFunc.C c, ?_, by rw [← map_pow, hc, heq]⟩
    intro h
    apply hne e
    rw [← hr, heq, ← hc, map_pow, h, zero_pow (by decide), map_zero]
  · intro J hJ y
    have hz' : z' i = RatFunc.X := by simp [z']
    have hw' : w' i = w := by simp [w']
    simpa only [r, d, hz', hw'] using hrow J hJ y

abbrev rationalRowParams (i : Fin 6) : ({k : Fin 6 // k ≠ i} × Fin 1) ⊕ Fin 5 → F :=
  Sum.elim (fun p => CurveParameters P.z (p.1.1, p.2)) P.a

abbrev rationalRowField (i : Fin 6) : Subfield F :=
  (PositionField B (rationalRowParams P i)).toSubfield

omit [IsAlgClosed F] in
theorem rationalRow_setup
    (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a)) (i : Fin 6) :
    let D := rationalRowField B P i
    B ≤ D ∧ (∀ k, k ≠ i → P.z k ∈ D) ∧ (∀ j, P.a j ∈ D) ∧ Transcendental D (P.z i) := by
  exact ⟨fun _ h => position_base_mem _ h,
    fun k hk => position_parameter_mem (rationalRowParams P i) (Sum.inl (⟨k, hk⟩, 0)),
    fun j => position_parameter_mem (rationalRowParams P i) (Sum.inr j),
    (independent_row_block B (CurveParameters P.z) P.a joint i).transcendental 0⟩

omit [IsAlgClosed F] in
theorem squareIndependent_of_rational_rows
    (hrow : ∀ (i : Fin 6) (s : Finset Edges), (∃ e ∈ s, e.1 = i) →
      ∀ y : positions B P, (∏ e ∈ s, gridRadK B P e) ≠ y^2) :
    SquareIndependent (gridRadList B P) := by
  apply squareIndependent_of_forall_finset
  intro s hs y
  obtain ⟨e, he⟩ := hs
  exact hrow e.1 s ⟨e, he, rfl⟩ y

/-- Square independence on a shared affine line of nonzero slope. -/
theorem squareIndependent_of_commonLine (slope intercept : B) (hsl : slope ≠ 0)
    (hl : ∀ i, P.w i = (slope : F) * P.z i + (intercept : F))
    (hr : ∀ j, P.b j = (slope : F) * P.a j + (intercept : F))
    (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a))
    (hne : ∀ e : Edges, gridRad P e ≠ 0) : SquareIndependent (gridRadList B P) := by
  apply squareIndependent_of_rational_rows
  intro i s hs y
  let D := rationalRowField B P i
  obtain ⟨hBD, hz, ha, ht⟩ := rationalRow_setup B P joint i
  let : Algebra B D := (Subfield.inclusion hBD).toAlgebra
  let : IsScalarTower B D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsAlgClosed D := positionField_isAlgClosed B (rationalRowParams P i)
  let e : D := algebraMap B D slope
  let c : D := algebraMap B D intercept
  let a (j : Fin 5) : D := ⟨P.a j, ha j⟩
  let b (j : Fin 5) : D := e * a j + c
  have hw (k : Fin 6) (hk : k ≠ i) : P.w k ∈ D := by
    rw [hl]
    exact add_mem (mul_mem (hBD slope.2) (hz k hk)) (hBD intercept.2)
  let w : RatFunc D := RatFunc.C e * RatFunc.X + RatFunc.C c
  have hwi : GenericCurve.ratEval (P.z i) ht w = P.w i := by
    simp only [w, map_add, map_mul, GenericCurve.ratEval_C, GenericCurve.ratEval_X]
    exact (hl i).symm
  have haI : AlgebraicIndependent B a :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B D F)
      (show AlgebraicIndependent B P.a from joint.comp Sum.inr Sum.inr_injective)
  refine prod_ne_sq_of_rational_row B P i D hBD hz hw a b (fun _ => rfl) (fun j => (hr j).symm)
    ht w hwi ?_ hne s hs y
  intro J hJ y
  have hind := line_radicands_squareIndependent_over_constants slope hsl J.toList J.nodup_toList haI
  have hex (j : Fin 5) :
      (RatFunc.X - RatFunc.C (a j)) * (w - RatFunc.C (b j)) =
        algebraMap D[X] (RatFunc D) (lineDistancePoly e (a j)) := by
    simp only [w, b, lineDistancePoly, map_mul, map_pow, map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, map_add]
    ring
  have h := hind _ (List.Sublist.refl _) (by simpa using hJ.ne_empty) y
  rw [Finset.prod_map_toList] at h
  simpa only [hex, lineRadicandPoly, map_mul, map_sub, map_ofNat] using h

/-- Square independence on a shared split circle other than a unit circle. -/
theorem squareIndependent_of_commonCircle (u v c : B) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (hl : ∀ i, (P.z i - (u : F)) * (P.w i - (v : F)) = (c : F))
    (hr : ∀ j, (P.a j - (u : F)) * (P.b j - (v : F)) = (c : F))
    (joint : AlgebraicIndependent B (Sum.elim (CurveParameters P.z) P.a))
    (hne : ∀ e : Edges, gridRad P e ≠ 0) : SquareIndependent (gridRadList B P) := by
  have ordinate (x t : F) (h : (x - (u : F)) * (t - (v : F)) = (c : F)) :
      t = (v : F) + (c : F) / (x - (u : F)) := by
    have hne : x - (u : F) ≠ 0 := by
      intro h0
      apply hc
      apply Subtype.ext
      change (c : F) = 0
      simpa only [h0, zero_mul] using h.symm
    apply mul_left_cancel₀ hne
    field_simp
    linear_combination h
  apply squareIndependent_of_rational_rows
  intro i s hs y
  let D := rationalRowField B P i
  obtain ⟨hBD, hz, ha, ht⟩ := rationalRow_setup B P joint i
  let : Algebra B D := (Subfield.inclusion hBD).toAlgebra
  let : IsScalarTower B D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsAlgClosed D := positionField_isAlgClosed B (rationalRowParams P i)
  let uD : D := algebraMap B D u
  let vD : D := algebraMap B D v
  let cD : D := algebraMap B D c
  let a (j : Fin 5) : D := ⟨P.a j, ha j⟩
  let b (j : Fin 5) : D := vD + cD / (a j - uD)
  have hb (j : Fin 5) : (b j : F) = P.b j := (ordinate _ _ (hr j)).symm
  have hw (k : Fin 6) (hk : k ≠ i) : P.w k ∈ D := by
    rw [ordinate _ _ (hl k)]
    exact add_mem (hBD v.2) (div_mem (hBD c.2) (sub_mem (hz k hk) (hBD u.2)))
  let w : RatFunc D := RatFunc.C vD + RatFunc.C cD / (RatFunc.X - RatFunc.C uD)
  have hwi : GenericCurve.ratEval (P.z i) ht w = P.w i := by
    simp only [w, map_add, map_div₀, map_sub, GenericCurve.ratEval_C, GenericCurve.ratEval_X]
    exact (ordinate _ _ (hl i)).symm
  have haI : AlgebraicIndependent B a :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B D F)
      (show AlgebraicIndependent B P.a from joint.comp Sum.inr Sum.inr_injective)
  refine prod_ne_sq_of_rational_row B P i D hBD hz hw a b (fun _ => rfl) hb ht w hwi ?_ hne s hs y
  intro J hJ y
  have hind := circle_radicands_squareIndependent_over_constants c u hc hc1 J.toList J.nodup_toList haI
  have hex (j : Fin 5) :
      (RatFunc.X - RatFunc.C (a j)) * (w - RatFunc.C (b j)) = circleDistance cD uD (a j) := by
    apply circleDistance_is_locus_distance
    · intro heq
      exact haI.transcendental j (heq ▸ isAlgebraic_algebraMap u)
    · apply (algebraMap D F).injective
      simp only [map_mul, map_sub]
      change (P.a j - (u : F)) * ((b j : F) - (v : F)) = (c : F)
      rw [hb]
      exact hr j
  have h := hind _ (List.Sublist.refl _) (by simpa using hJ.ne_empty) y
  rw [Finset.prod_map_toList] at h
  simpa only [hex, circleRadicand] using h

/-- All four general-position cases have square-independent grid radicands. -/
theorem squareIndependent_of_generalPosition (hp : GeneralPosition B P)
    (hne : ∀ e : Edges, gridRad P e ≠ 0) : SquareIndependent (gridRadList B P) := by
  cases hp with
  | planePlane h => exact squareIndependent_of_planePlane B P h hne
  | planeCurve g hg hr h _ => exact squareIndependent_of_planeCurve B P g hg hr h hne
  | curvePlane f hf fd hl h => exact squareIndependent_of_curvePlane B P f hf fd hl h hne
  | curveCurve f g hf hg fd gd fs gs hl hr h _ hunit =>
    by_cases hdegree : 2 ≤ f.natDegree
    · exact squareIndependent_of_curveCurve B P hf hg fd gd gs hl hr h
        (fun _ => Or.inr hdegree) hne
    have hir := irreducible_of_mapLocus (algebraMap B F) (algebraMap B F).injective hf fd
    by_cases hgf : g ∣ f
    · have h1 : f.natDegree = 1 := by omega
      have hrf (j) : f.eval₂ (aeval (P.a j)).toRingHom (P.b j) = 0 := by
        obtain ⟨q, hq⟩ := hgf
        rw [hq, eval₂_mul, hr j, zero_mul]
      rcases BiAffine.line_or_circle (U := F) f hir h1 (fs.trans h1) with hline | hcircle
      · obtain ⟨e, c, he, heval⟩ := hline
        exact squareIndependent_of_commonLine B P e c he
          (fun i => (heval _ _).mp (hl i)) (fun j => (heval _ _).mp (hrf j)) h hne
      · obtain ⟨u, v, c, hc, heval⟩ := hcircle
        have hc1 : c ≠ 1 := by
          intro h1
          obtain ⟨z, w, hz, hw⟩ := hunit hgf u v
          apply hw
          change (z - algebraMap B F u) * (w - algebraMap B F v) = 1
          simpa only [h1, map_one] using (heval z w).mp hz
        exact squareIndependent_of_commonCircle B P u v c hc hc1
          (fun i => (heval _ _).mp (hl i)) (fun j => (heval _ _).mp (hrf j)) h hne
    · have hAI : AlgebraicIndependent B P.a := h.comp Sum.inr Sum.inr_injective
      have hg' := irreducible_of_mapLocus (algebraMap B F) (algebraMap B F).injective hg gd
      exact squareIndependent_of_curveCurve B P hf hg fd gd gs hl hr h
        (fun j => Or.inl (CurveSeparation.eval_ne_zero g f hg' gd hgf _ _ (hAI.transcendental j) (hr j))) hne

end GridRefinement.JointThirty


