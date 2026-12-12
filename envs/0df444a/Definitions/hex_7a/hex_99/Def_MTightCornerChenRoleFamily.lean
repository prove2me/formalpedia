-- Prove2me | Definitions.hex_7a.hex_99.Def_MTightCornerChenRoleFamily
-- name    : MTightCornerChenRoleFamily
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:44:29.198417+00:00
-- url     : https://prove2.me/theorems/7a997512-6fe4-57f5-bb95-0b45b55bd305
-- title:
--   Matroid prophet module Submission.TightCorner.ChenRoleFamily
-- statement:
--   Module `Submission.TightCorner.ChenRoleFamily` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenRoleFamily.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_9c.hex_7f.Def_MTightCornerChenRoleAffine

/-! The family for the tilt bound is selected before the focal D/C bits are
exposed. Loops and labels outside the test group get constant negative signs. -/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- The generator labels and witness labels can be recovered from the role
alone, irrespective of birth dates and retained old occurrences. -/
def chenRoleGenerators {L : Type*} [Fintype L] [DecidableEq L] (r : L → Fin 6) : Finset L :=
  recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 2 ∪
    recordSixRoleAssignmentClass r 3 ∪ recordSixRoleAssignmentClass r 4

theorem mem_chenRoleGenerators {L : Type*} [Fintype L] [DecidableEq L]
    (r : L → Fin 6) (i : L) :
    i ∈ chenRoleGenerators r ↔ r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 4 := by
  simp [chenRoleGenerators, recordSixRoleAssignmentClass]

/-- A residual in a fixed, focal-local index set, certified by two chronological
streams. The ambient matroid includes the nonfocal labels of the old streams. -/
structure ChenRoleStreamWitness {n : ℕ} {a : ℤ} {ε : Fin 2} {L I G Z : Type*}
    [Fintype G] [Fintype Z] [DecidableEq L]
    (M : Matroid (Fin n)) (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (label : L → Fin n) (gi : G → L) (zi : Z → L) (test : L → Prop)
    (ι : I → L) (role : L → Fin 6) (R : Finset L) where
  time : G → ℤ
  time_bounds : ∀ i, a ≤ time i ∧ time i ≤ 0
  time_gap : ∀ i, time i ≠ a + 1
  β : Z → ParityWindow a ε
  kept : G → Bool
  role_gen : ∀ i, role (gi i) = if time i = a then 1 else
    if kept i then (if time i % 2 = (ε.val : ℤ) then 2 else 3) else 4
  keepFirst : ∀ i : G, Sum.inr i ∈ keptOccurrences M
    (blockLabel (fun k : IntWindow a => F k.val) (label ∘ gi))
    (chenFirstTime (F := F) (a := a) (label ∘ gi) time)
  keepGen : ∀ i : G, Sum.inr (.inl i) ∈ keptOccurrences M
    (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
      (Sum.elim (label ∘ gi) (label ∘ zi)))
    (chenPhaseTime (F := F) (K := K) (label ∘ gi) (label ∘ zi) time β) ↔ role (gi i) ≠ 4
  keepWit : ∀ i : Z, Sum.inr (.inr i) ∈ keptOccurrences M
    (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
      (Sum.elim (label ∘ gi) (label ∘ zi)))
    (chenPhaseTime (F := F) (K := K) (label ∘ gi) (label ∘ zi) time β)
  pivotFirst : I → ChenFirstOld F a ⊕ G
  pivotSecond : I → ChenPhaseOld F a ε K ⊕ (G ⊕ Z)
  isPivotFirst : ∀ i, IsPivot M (blockLabel (fun k : IntWindow a => F k.val) (label ∘ gi))
    (chenFirstTime (F := F) (a := a) (label ∘ gi) time) (label (ι i)) (pivotFirst i)
  isPivotSecond : ∀ i, IsPivot M
    (blockLabel (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
      (Sum.elim (label ∘ gi) (label ∘ zi)))
    (chenPhaseTime (F := F) (K := K) (label ∘ gi) (label ∘ zi) time β) (label (ι i)) (pivotSecond i)
  residual_iff : ∀ i, ι i ∈ R ↔
    (validBirthMark a ε (blockStage (fun k : IntWindow a => F k.val)
      (windowPlacement a time time_bounds) (pivotFirst i)) = true ∧
    (ofLex (blockStage (phaseOld (fun b : ParityWindow a ε => F b.val.val) K)
      (phasePlacement (parityPlacement a ε time time_bounds) β) (pivotSecond i))).2 = true)
  residual_test : ∀ i ∈ R, test i

/-- One affine pair per possible role, valid for every residual certified by
that same role. The dimension is the exact ambient-local tilt dimension. -/
theorem chen_role_family_affine {n : ℕ} {a : ℤ} {ε : Fin 2} {L : Type*}
    [Fintype L] [DecidableEq L]
    (M : Matroid (Fin n)) (hE : M.E = univ) (fallback : Fin n)
    (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (label : L → Fin n) (hl : Function.Injective label) (test : L → Prop) [DecidablePred test]
    (r : L → Fin 6) :
    let G := chenRoleGenerators r
    let Z := recordSixRoleAssignmentClass r 5
    ∃ v : Fin 2 × L → (Fin (recordSixRoleResidualDimension r) → ℝ) →ₗ[ℝ] ℝ,
      ∃ c : Fin 2 × L → ℝ,
        ∀ R : Finset L, ChenRoleStreamWitness M F K label (Subtype.val : G → L)
          (Subtype.val : Z → L) test (Subtype.val : {i // test i} → L) r R →
          ∃ x : Fin (recordSixRoleResidualDimension r) → ℝ,
            (∀ s i, v (s, i) x + c (s, i) ≠ 0) ∧
            ∀ i, i ∈ R ↔ 0 < v (0, i) x + c (0, i) ∧ 0 < v (1, i) x + c (1, i) := by
  classical
  intro G Z
  have hz (j : Z) : r j.val = 5 := (Finset.mem_filter.mp j.property).2
  have h5 (j : Fin 6) (hj : j = 5) : ¬ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) := by
    subst j
    decide
  have hmov : Function.Injective (Sum.elim (Subtype.val : G → L) (Subtype.val : Z → L)) := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      have hh := (mem_chenRoleGenerators r i.val).mp i.property
      rw [show i.val = j'.val from h] at hh
      exact h5 _ (hz j') hh
    · exfalso
      have hh := (mem_chenRoleGenerators r i'.val).mp i'.property
      rw [show i'.val = j.val from h.symm] at hh
      exact h5 _ (hz j) hh
    · exact congrArg Sum.inr (Subtype.ext h)
  obtain ⟨v, c, hv⟩ := chen_role_affine M hE fallback F K label hl
    (Subtype.val : G → L) (Subtype.val : Z → L) hmov
    (fun i : {i // test i} => label i.val) r hz
  refine ⟨fun s => if h : test s.2 then v (s.1, ⟨s.2, h⟩) else 0,
    fun s => if h : test s.2 then c (s.1, ⟨s.2, h⟩) else -1, ?_⟩
  intro R W
  obtain ⟨x, hx⟩ := hv W.time W.time_bounds W.time_gap W.β W.kept W.role_gen W.keepFirst
    W.keepGen W.keepWit W.pivotFirst W.pivotSecond W.isPivotFirst W.isPivotSecond
  have pos {q : Bool} {b : ℝ} (h : if q then 0 < b else b < 0) :
      b ≠ 0 ∧ (q = true ↔ 0 < b) := by
    cases q
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      exact ⟨ne_of_lt h, (iff_false_intro (not_lt_of_ge (le_of_lt h))).symm⟩
    · simp only [ite_true] at h ⊢
      exact ⟨ne_of_gt h, iff_of_true trivial h⟩
  have hsign (i : {i // test i}) := And.intro (pos (hx i).1) (pos (hx i).2)
  refine ⟨x, ?_, ?_⟩
  · intro s i
    by_cases h : test i
    · have hsign' : ∀ s : Fin 2, v (s, ⟨i, h⟩) x + c (s, ⟨i, h⟩) ≠ 0 := by
        intro s
        fin_cases s
        · exact (hsign ⟨i, h⟩).1.1
        · exact (hsign ⟨i, h⟩).2.1
      simpa [h] using hsign' s
    · simp [h]
  · intro i
    by_cases h : test i
    · have hi := (W.residual_iff ⟨i, h⟩).trans (and_congr (hsign ⟨i, h⟩).1.2 (hsign ⟨i, h⟩).2.2)
      simpa [h] using hi
    · simp [h, show i ∉ R from fun hi => h (W.residual_test i hi)]

/-- The fixed family excludes impossible residuals without imposing a budget
or conditioning on listing. This is one family for every tail threshold. -/
noncomputable def chenFixedRoleFamily {n : ℕ} {a : ℤ} {ε : Fin 2} {L : Type*}
    [Fintype L] [DecidableEq L] (M : Matroid (Fin n)) (F : ℤ → Set (Fin n))
    (K : ParityWindow a ε → Set (Fin n)) (label : L → Fin n) (Y : Finset L)
    (r : L → Fin 6) : Finset (Finset L) := by
  classical
  exact Finset.univ.filter fun R =>
    Disjoint (recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 3 ∪
      recordSixRoleAssignmentClass r 5) R ∧ R ⊆ Y ∧ recordSixRoleAssignmentClass r 5 ⊆ Y ∧
      Nonempty (ChenRoleStreamWitness M F K label (Subtype.val : chenRoleGenerators r → L)
        (Subtype.val : recordSixRoleAssignmentClass r 5 → L) (fun i => i ∈ Y)
        (Subtype.val : {i // i ∈ Y} → L) r R)

theorem mem_chenFixedRoleFamily {n : ℕ} {a : ℤ} {ε : Fin 2} {L : Type*}
    [Fintype L] [DecidableEq L] (M : Matroid (Fin n)) (F : ℤ → Set (Fin n))
    (K : ParityWindow a ε → Set (Fin n)) (label : L → Fin n) (Y : Finset L)
    (r : L → Fin 6) (R : Finset L) :
    R ∈ chenFixedRoleFamily M F K label Y r ↔
    Disjoint (recordSixRoleAssignmentClass r 1 ∪ recordSixRoleAssignmentClass r 3 ∪
      recordSixRoleAssignmentClass r 5) R ∧ R ⊆ Y ∧ recordSixRoleAssignmentClass r 5 ⊆ Y ∧
      Nonempty (ChenRoleStreamWitness M F K label (Subtype.val : chenRoleGenerators r → L)
        (Subtype.val : recordSixRoleAssignmentClass r 5 → L) (fun i => i ∈ Y)
        (Subtype.val : {i // i ∈ Y} → L) r R) := by
  classical
  simp [chenFixedRoleFamily]

theorem chenFixedRoleFamily_affine {n : ℕ} {a : ℤ} {ε : Fin 2} {L : Type*}
    [Fintype L] [DecidableEq L] (M : Matroid (Fin n)) (hE : M.E = univ) (fallback : Fin n)
    (F : ℤ → Set (Fin n)) (K : ParityWindow a ε → Set (Fin n))
    (label : L → Fin n) (hl : Function.Injective label) (Y : Finset L) :
    ∃ (vfun : ∀ r : L → Fin 6, Fin 2 × L → (Fin (recordSixRoleResidualDimension r) → ℝ) →ₗ[ℝ] ℝ)
      (cfun : (L → Fin 6) → Fin 2 × L → ℝ),
      ∀ r R, R ∈ chenFixedRoleFamily M F K label Y r →
        ∃ x : Fin (recordSixRoleResidualDimension r) → ℝ,
          (∀ s i, vfun r (s, i) x + cfun r (s, i) ≠ 0) ∧
          ∀ i, i ∈ R ↔ 0 < vfun r (0, i) x + cfun r (0, i) ∧ 0 < vfun r (1, i) x + cfun r (1, i) := by
  classical
  choose v c h using fun r => chen_role_family_affine M hE fallback F K label hl (fun i => i ∈ Y) r
  refine ⟨v, c, fun r R hR => ?_⟩
  obtain ⟨W⟩ := ((mem_chenFixedRoleFamily M F K label Y r R).mp hR).2.2.2
  exact h r R W

end TightCorner


