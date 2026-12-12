-- Prove2me | Definitions.hex_5f.hex_3d.Def_MTightCornerPairedPivotAffine
-- name    : MTightCornerPairedPivotAffine
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:40:28.524602+00:00
-- url     : https://prove2.me/theorems/5f3daa71-851e-5f87-b10b-e71aff0394d2
-- title:
--   Matroid prophet module Submission.TightCorner.PairedPivotAffine
-- statement:
--   Module `Submission.TightCorner.PairedPivotAffine` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/PairedPivotAffine.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ff.hex_a5.Def_MOAIProbabilityMatroidProphetPivotsPatterns
import Definitions.hex_ca.hex_22.Def_MOAIProbabilityMatroidProphetPivotsCompleteness
import Definitions.hex_c4.hex_31.Def_MOAIProbabilityMatroidProphetPivotsScores
import Definitions.hex_f3.hex_21.Def_MOAIProbabilityMatroidProphetPivotsSign
import Definitions.hex_04.hex_22.Def_MTightCornerRecordSignPatterns

/-! A paired-stream affine-realization lemma for the shared-variable encoding used by the
residual tail argument. The hypothesis package isolates the remaining matroid work: reconstruct
both fixed supports, exhibit a dominating pivot in each, and express each occurrence score as a
fixed old score or a coefficient times one shared variable. -/

namespace TightCorner

open scoped BigOperators
open OAI.MatroidProphet.Pivots

/-- A finite union of residual families indexed first by generator types and then by paired
retained bases has cardinality at most the product of the index bound and the per-pair pattern
bound. This is the union-counting step needed to combine the `3^j` type and `4^(2j+z)` basis
factors with the affine arrangement count. -/
theorem card_nested_residual_family_le
    {G B ι : Type*} [DecidableEq G] [DecidableEq B] [DecidableEq (Finset ι)]
    (types : Finset G) (bases : G → Finset B)
    (residuals : G → B → Finset (Finset ι)) (basisBound patternBound : ℕ)
    (hbases : ∀ g ∈ types, (bases g).card ≤ basisBound)
    (hpatterns : ∀ g ∈ types, ∀ b ∈ bases g, (residuals g b).card ≤ patternBound) :
    (types.biUnion fun g => (bases g).biUnion fun b => residuals g b).card ≤
      types.card * basisBound * patternBound := by
  calc
    (types.biUnion fun g => (bases g).biUnion fun b => residuals g b).card ≤
        ∑ g ∈ types, ((bases g).biUnion fun b => residuals g b).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ g ∈ types, ∑ b ∈ bases g, (residuals g b).card := by
      apply Finset.sum_le_sum
      intro g hg
      exact Finset.card_biUnion_le
    _ ≤ ∑ g ∈ types, (basisBound * patternBound) := by
      apply Finset.sum_le_sum
      intro g hg
      calc
        ∑ b ∈ bases g, (residuals g b).card ≤
            ∑ b ∈ bases g, patternBound := by
          apply Finset.sum_le_sum
          intro b hb
          exact hpatterns g hg b hb
        _ = (bases g).card * patternBound := by simp
        _ ≤ basisBound * patternBound := Nat.mul_le_mul_right _ (hbases g hg)
    _ = types.card * basisBound * patternBound := by simp [Nat.mul_assoc]

/-- Combining the three-way generator-type choices, paired retained-basis choices, and a
uniform residual-pattern bound gives the corresponding exact product estimate. The hypotheses
are kept explicit so a policy-specific construction can supply the basis and pattern bounds. -/
theorem card_three_way_paired_residual_family_le
    {j z : ℕ} {B ι : Type*} [DecidableEq B] [DecidableEq (Finset ι)]
    (bases : (Fin j → Fin 3) → Finset B)
    (residuals : (Fin j → Fin 3) → B → Finset (Finset ι))
    (patternBound : ℕ)
    (hbases : ∀ g, (bases g).card ≤ 4 ^ (2 * j + z))
    (hpatterns : ∀ g b, b ∈ bases g → (residuals g b).card ≤ patternBound) :
    ((Finset.univ : Finset (Fin j → Fin 3)).biUnion fun g =>
      (bases g).biUnion fun b => residuals g b).card ≤
        3 ^ j * 4 ^ (2 * j + z) * patternBound := by
  have h := card_nested_residual_family_le
    (types := (Finset.univ : Finset (Fin j → Fin 3))) bases residuals
    (4 ^ (2 * j + z)) patternBound
    (by intro g _; exact hbases g)
    (by intro g _ b hb; exact hpatterns g b hb)
  simpa using h

/-- Sum of the variable coefficients on each paired support, as a linear functional in one
shared `Fin d → ℝ` vector. `none` marks fixed old occurrences. -/
noncomputable def pairedPivotLinear {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (S : Fin 2 → ι → Finset Ω) (coord : Fin 2 → Ω → Option (Fin d))
    (a : Fin 2 → Ω → ℝ) (s : Fin 2) (i : ι) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ o ∈ S s i, match coord s o with
    | none => 0
    | some j => a s o • LinearMap.proj j

/-- Sum of the fixed old-occurrence terms on one paired support. -/
def pairedPivotConstant {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (S : Fin 2 → ι → Finset Ω) (coord : Fin 2 → Ω → Option (Fin d))
    (b : Fin 2 → Ω → ℝ) (s : Fin 2) (i : ι) : ℝ :=
  ∑ o ∈ S s i, match coord s o with
    | none => b s o
    | some _ => 0

/-- The paired-pivot sign-pattern bound for residuals defined as intersections of the two
streamwise positive pivot sets. Mixed signs outside the residual are permitted, as required for
the two-stream residual event. -/
theorem pairedPivot_intersection_residual_card_bound
    {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (S : Fin 2 → ι → Finset Ω)
    (coord : Fin 2 → Ω → Option (Fin d))
    (a b : Fin 2 → Ω → ℝ) (F : Finset (Finset ι))
    (hF : ∀ R ∈ F, ∃ x : Fin d → ℝ,
      (∀ s i, pairedPivotLinear S coord a s i x + pairedPivotConstant S coord b s i ≠ 0) ∧
      ∀ i, i ∈ R ↔
        (0 < pairedPivotLinear S coord a 0 i x + pairedPivotConstant S coord b 0 i ∧
         0 < pairedPivotLinear S coord a 1 i x + pairedPivotConstant S coord b 1 i)) :
    F.card ≤ ∑ k ∈ Finset.Iic d, (2 * Fintype.card ι).choose k := by
  have h := two_stream_affine_intersection_residual_bound
    (v := fun (s, i) => pairedPivotLinear S coord a s i)
    (c := fun (s, i) => pairedPivotConstant S coord b s i) F ?_
  · simpa using h
  · intro R hR
    obtain ⟨x, hstrict, hRiff⟩ := hF R hR
    exact ⟨x, hstrict, hRiff⟩

/-- The occurrence score induced by a shared variable vector. -/
def pairedPivotScore {Ω : Type*} {d : ℕ}
    (coord : Fin 2 → Ω → Option (Fin d)) (a b : Fin 2 → Ω → ℝ)
    (x : Fin d → ℝ) (s : Fin 2) (o : Ω) : ℝ :=
  match coord s o with
  | none => b s o
  | some j => a s o * x j

theorem pairedPivot_score_sum_eq {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (S : Fin 2 → ι → Finset Ω) (coord : Fin 2 → Ω → Option (Fin d))
    (a b : Fin 2 → Ω → ℝ) (x : Fin d → ℝ) (s : Fin 2) (i : ι) :
    (∑ o ∈ S s i, pairedPivotScore coord a b x s o) =
      pairedPivotLinear S coord a s i x + pairedPivotConstant S coord b s i := by
  classical
  simp only [pairedPivotScore, pairedPivotLinear, pairedPivotConstant,
    LinearMap.sum_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o ho
  cases hc : coord s o with
  | none => simp
  | some j => simp [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- If each of two supports has a dominating signed pivot, the two actual sign vectors are
realized by affine functionals of the same shared coordinates. This is the finite paired-stream
step needed before applying the affine arrangement count. -/
theorem pairedPivot_dominant_affine_realization {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] {d : ℕ}
    (R : Fin 2 → Finset ι) (S : Fin 2 → ι → Finset Ω)
    (coord : Fin 2 → Ω → Option (Fin d)) (a b : Fin 2 → Ω → ℝ)
    (x : Fin d → ℝ) (pivot : Fin 2 → ι → Ω)
    (hpivot : ∀ s i, pivot s i ∈ S s i)
    (hdom : ∀ s i,
      (∑ o ∈ (S s i).erase (pivot s i),
        |pairedPivotScore coord a b x s o|) <
        |pairedPivotScore coord a b x s (pivot s i)|)
    (hmark : ∀ s i, if i ∈ R s then
      0 < pairedPivotScore coord a b x s (pivot s i) else
      pairedPivotScore coord a b x s (pivot s i) < 0) :
    ∃ x' : Fin d → ℝ, ∀ s i,
      if i ∈ R s then
        0 < pairedPivotLinear S coord a s i x' + pairedPivotConstant S coord b s i
      else
        pairedPivotLinear S coord a s i x' + pairedPivotConstant S coord b s i < 0 := by
  refine ⟨x, ?_⟩
  intro s i
  rw [← pairedPivot_score_sum_eq S coord a b x s i]
  have hpos := sum_positive_iff_pivot_positive (S s i)
    (pairedPivotScore coord a b x s) (hpivot s i) (hdom s i)
  have hneg := sum_negative_iff_pivot_negative (S s i)
    (pairedPivotScore coord a b x s) (hpivot s i) (hdom s i)
  by_cases hi : i ∈ R s
  · simp only [hi, ↓reduceIte]
    exact hpos.mpr (by simpa [hi] using hmark s i)
  · simp only [hi, ↓reduceIte]
    exact hneg.mpr (by simpa [hi] using hmark s i)

/-- The paired realization theorem with the dominance inequalities discharged from the same
strictly increasing, injective exponent system used in the retained-occurrence pivot argument.
This is convenient when path analysis supplies time maxima and exact powers-of-two score
magnitudes, as `RecordsPivots` does. -/
theorem pairedPivot_maxExponent_affine_realization {ι Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [DecidableEq ι] {d : ℕ}
    (R : Fin 2 → Finset ι) (S : Fin 2 → ι → Finset Ω)
    (coord : Fin 2 → Ω → Option (Fin d)) (a b : Fin 2 → Ω → ℝ)
    (x : Fin d → ℝ) (pivot : Fin 2 → ι → Ω) (exponent : Fin 2 → Ω → ℕ)
    (hpivot : ∀ s i, pivot s i ∈ S s i)
    (hinj : ∀ s i, Set.InjOn (exponent s) (S s i))
    (hmax : ∀ s i o, o ∈ S s i → o ≠ pivot s i →
      exponent s o < exponent s (pivot s i))
    (habs : ∀ s i o, o ∈ S s i →
      |pairedPivotScore coord a b x s o| = 2 ^ exponent s o)
    (hmark : ∀ s i, if i ∈ R s then
      0 < pairedPivotScore coord a b x s (pivot s i) else
      pairedPivotScore coord a b x s (pivot s i) < 0) :
    ∃ x' : Fin d → ℝ, ∀ s i,
      if i ∈ R s then
        0 < pairedPivotLinear S coord a s i x' + pairedPivotConstant S coord b s i
      else
        pairedPivotLinear S coord a s i x' + pairedPivotConstant S coord b s i < 0 := by
  apply pairedPivot_dominant_affine_realization R S coord a b x pivot hpivot ?_ hmark
  intro s i
  calc
    (∑ o ∈ (S s i).erase (pivot s i),
        |pairedPivotScore coord a b x s o|) =
        ∑ o ∈ (S s i).erase (pivot s i), (2 : ℝ) ^ exponent s o := by
          apply Finset.sum_congr rfl
          intro o ho
          exact habs s i o (Finset.mem_of_mem_erase ho)
    _ = ∑ j ∈ ((S s i).erase (pivot s i)).image (exponent s), (2 : ℝ) ^ j := by
          rw [Finset.sum_image]
          intro o ho o' ho' heq
          exact hinj s i (Finset.mem_of_mem_erase ho)
            (Finset.mem_of_mem_erase ho') heq
    _ < 2 ^ exponent s (pivot s i) := by
          apply sum_two_pow_lt
          intro j hj
          obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hj
          exact hmax s i o (Finset.mem_of_mem_erase ho) (Finset.ne_of_mem_erase ho)
    _ = |pairedPivotScore coord a b x s (pivot s i)| := (habs s i (pivot s i) (hpivot s i)).symm


/-- Tagged retained occurrence supports for two streams; tagging prevents collisions between
otherwise identical occurrence indices while retaining a common movable-coordinate type. -/
noncomputable def pairedRecordsSupport {α : Type*} [Fintype α] [DecidableEq α]
    {r q n : ℕ} (M : Fin 2 → Matroid α) (b : Fin 2 → ℕ → α)
    (a : Fin 2 → Fin q → α) (test : Fin 2 → Fin n → α)
    (time : Fin 2 → Occurrence r q → ℕ) (s : Fin 2) (f : Fin n) :
    Finset (Fin 2 × Occurrence r q) :=
  (occurrenceSupport (M s) (occurrenceLabel (b s) (a s))
    (retained (M s) (b s) (a s) (time s)) (test s f)).image (fun o => (s, o))

def pairedRecordsCoord {r q : ℕ} (s : Fin 2)
    (z : Fin 2 × Occurrence r q) : Option (Fin q) :=
  if z.1 = s then
    match z.2 with | Sum.inl _ => none | Sum.inr j => some j
  else none

def pairedRecordsExponent {r q : ℕ} (scale : ℕ)
    (time : Fin 2 → Occurrence r q → ℕ) (s : Fin 2)
    (z : Fin 2 × Occurrence r q) : ℕ :=
  scoreExponent scale (time s) z.2

def pairedRecordsCoefficient {r q : ℕ} (scale : ℕ)
    (time : Fin 2 → Occurrence r q → ℕ)
    (movableMark : Fin 2 → Fin q → Bool) (baseMark : Fin q → Bool)
    (s : Fin 2) (z : Fin 2 × Occurrence r q) : ℝ :=
  match z.2 with
  | Sum.inl _ => (2 : ℝ) ^ pairedRecordsExponent scale time s z
  | Sum.inr j => if movableMark s j = baseMark j then
      (2 : ℝ) ^ pairedRecordsExponent scale time s z
    else -(2 : ℝ) ^ pairedRecordsExponent scale time s z

def pairedRecordsConstant {r q : ℕ} (scale : ℕ)
    (time : Fin 2 → Occurrence r q → ℕ) (oldMark : Fin 2 → Fin r → Bool)
    (s : Fin 2) (z : Fin 2 × Occurrence r q) : ℝ :=
  match z.2 with
  | Sum.inl i => if oldMark s i then
      (2 : ℝ) ^ pairedRecordsExponent scale time s z
    else -(2 : ℝ) ^ pairedRecordsExponent scale time s z
  | Sum.inr _ => 0

/-- Two source `RecordsPivots` witnesses with stream-dependent movable marks can be realized
simultaneously. A shared coordinate vector is used, with stream-dependent coefficient signs
absorbing differences from the first stream's mark. The tagged supports may have different
matroids, labels, orders, and old marks. -/
theorem pairedRecordsPivots_affine {α : Type*} [Fintype α] [DecidableEq α]
    {r q n : ℕ} (M : Fin 2 → Matroid α)
    (b : Fin 2 → ℕ → α) (a : Fin 2 → Fin q → α)
    (test : Fin 2 → Fin n → α) (time : Fin 2 → Occurrence r q → ℕ)
    (scale : ℕ) (hqs : q ≤ scale)
    (oldMark : Fin 2 → Fin r → Bool)
    (movableMark : Fin 2 → Fin q → Bool)
    (t : Fin 2 → Finset (Fin n))
    (horder : ∀ s, OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (hground : ∀ s (o : Occurrence r q), occurrenceLabel (b s) (a s) o ∈ (M s).E)
    (hrecords : ∀ s, RecordsPivots (M s) (occurrenceLabel (b s) (a s))
      (test s) (time s) (oldMark s) (movableMark s) (t s)) :
    ∃ x : Fin q → ℝ, ∀ s f,
      if f ∈ t s then
        0 < pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s f x +
          pairedPivotConstant (pairedRecordsSupport M b a test time)
            pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f
      else
        pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s f x +
          pairedPivotConstant (pairedRecordsSupport M b a test time)
            pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f < 0 := by
  classical
  let S : Fin 2 → Fin n → Finset (Fin 2 × Occurrence r q) :=
    pairedRecordsSupport M b a test time
  let coord : Fin 2 → Fin 2 × Occurrence r q → Option (Fin q) := pairedRecordsCoord
  let exponent : Fin 2 → Fin 2 × Occurrence r q → ℕ :=
    pairedRecordsExponent scale time
  let coef : Fin 2 → Fin 2 × Occurrence r q → ℝ :=
    pairedRecordsCoefficient scale time movableMark (movableMark 0)
  let old : Fin 2 → Fin 2 × Occurrence r q → ℝ :=
    pairedRecordsConstant scale time oldMark
  let x : Fin q → ℝ := fun j => if movableMark 0 j then 1 else -1
  let pivot : Fin 2 → Fin n → Fin 2 × Occurrence r q :=
    fun s f => (s, Classical.choose (hrecords s f))
  change ∃ x' : Fin q → ℝ, ∀ s f,
    if f ∈ t s then
      0 < pairedPivotLinear S coord coef s f x' + pairedPivotConstant S coord old s f
    else pairedPivotLinear S coord coef s f x' + pairedPivotConstant S coord old s f < 0
  have hraw (s : Fin 2) (f : Fin n) :=
    pivot_mem_support_and_max (M s) (occurrenceLabel (b s) (a s)) (time s)
      (hground s) (htime s) (Classical.choose_spec (hrecords s f)).1
  have hpivot : ∀ s f, pivot s f ∈ S s f := by
    intro s f
    dsimp [pivot, S, pairedRecordsSupport]
    apply Finset.mem_image.mpr
    refine ⟨Classical.choose (hrecords s f), ?_, rfl⟩
    change Classical.choose (hrecords s f) ∈ occurrenceSupport (M s)
      (occurrenceLabel (b s) (a s)) (retained (M s) (b s) (a s) (time s)) (test s f)
    exact (hraw s f).1
  have hinj : ∀ s f, Set.InjOn (exponent s) (S s f) := by
    intro s f z hz z' hz' heq
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨o', ho', rfl⟩ := Finset.mem_image.mp hz'
    apply Prod.ext
    · rfl
    · exact scoreExponent_injective scale hqs (time s) (horder s) (htime s) heq
  have hmax : ∀ s f z, z ∈ S s f → z ≠ pivot s f →
      exponent s z < exponent s (pivot s f) := by
    intro s f z hz hne
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hz
    have hp := hraw s f
    change Classical.choose (hrecords s f) ∈ occurrenceSupport (M s)
        (occurrenceLabel (b s) (a s))
        (retained (M s) (b s) (a s) (time s)) (test s f) ∧
      (∀ p ∈ occurrenceSupport (M s) (occurrenceLabel (b s) (a s))
        (retained (M s) (b s) (a s) (time s)) (test s f), time s p ≤
          time s (Classical.choose (hrecords s f))) at hp
    have hne' : o ≠ Classical.choose (hrecords s f) := by
      intro heq
      apply hne
      simp [pivot, heq]
    dsimp [exponent, pairedRecordsExponent]
    apply scoreExponent_preserves_order scale hqs (time s) (horder s)
    exact lt_of_le_of_ne (hp.2 o ho) (fun heq => hne' (htime s heq))
  have hscore : ∀ s f o, (s, o) ∈ S s f →
      pairedPivotScore coord coef old x s (s, o) =
        markedScore scale (time s) (oldMark s) (movableMark s) o := by
    intro s f o ho
    cases o with
    | inl i => simp [coord, pairedRecordsCoord, coef, old, x, pairedPivotScore,
        pairedRecordsConstant, pairedRecordsCoefficient, pairedRecordsExponent, markedScore,
        occurrenceMark, scoreExponent] <;> rfl
    | inr j =>
      cases hbase : movableMark 0 j <;> cases hstream : movableMark s j <;>
        simp [coord, pairedRecordsCoord, coef, pairedRecordsCoefficient, x, pairedPivotScore,
          pairedRecordsExponent, markedScore, occurrenceMark, scoreExponent, hbase, hstream] <;> ring
  have habs : ∀ s f z, z ∈ S s f →
      |pairedPivotScore coord coef old x s z| = 2 ^ exponent s z := by
    intro s f z hz
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hz
    rw [hscore s f o (by dsimp [S, pairedRecordsSupport]; exact Finset.mem_image.mpr ⟨o, ho, rfl⟩)]
    exact abs_markedScore scale (time s) (oldMark s) (movableMark s) o
  have hmark : ∀ s f, if f ∈ t s then
      0 < pairedPivotScore coord coef old x s (pivot s f)
    else pairedPivotScore coord coef old x s (pivot s f) < 0 := by
    intro s f
    have hspec := Classical.choose_spec (hrecords s f)
    have hmem := hpivot s f
    have heq : pairedPivotScore coord coef old x s (pivot s f) =
        markedScore scale (time s) (oldMark s) (movableMark s) (Classical.choose (hrecords s f)) := by
      exact hscore s f (Classical.choose (hrecords s f)) (by
        simpa [pivot] using hmem)
    by_cases hf : f ∈ t s
    · simp only [hf, ↓reduceIte]
      have hm := hspec.2.mpr hf
      rw [heq]
      simp [markedScore, hm]
    · simp only [hf, ↓reduceIte]
      have hm : occurrenceMark (oldMark s) (movableMark s)
          (Classical.choose (hrecords s f)) = false := by
        cases hh : occurrenceMark (oldMark s) (movableMark s)
            (Classical.choose (hrecords s f)) with
        | false => rfl
        | true => exact False.elim (hf (hspec.2.mp hh))
      rw [heq]
      simp [markedScore, hm]
  exact pairedPivot_maxExponent_affine_realization t S coord coef old x pivot exponent
    hpivot hinj hmax habs hmark

/-- Convert two streamwise strict sign realizations into the exact intersection-residual
interface consumed by the record tail bound. Off the intersection, no uniform sign across the
streams is asserted. -/
theorem pairedPositiveIntersection_affine_spec
    {ι X : Type*} [DecidableEq ι] [AddCommGroup X] [Module ℝ X]
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (t : Fin 2 → Finset ι) (x : X)
    (hsign : ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t s then 0 < v (s, i) x + c (s, i)
      else v (s, i) x + c (s, i) < 0) :
    (∀ s i, v (s, i) x + c (s, i) ≠ 0) ∧
      ∀ i, i ∈ t 0 ∩ t 1 ↔
        (0 < v (0, i) x + c (0, i) ∧ 0 < v (1, i) x + c (1, i)) := by
  constructor
  · intro s i
    by_cases hi : i ∈ t s
    · have hs := hsign s i
      simp only [if_pos hi] at hs
      exact ne_of_gt hs
    · have hs := hsign s i
      simp only [if_neg hi] at hs
      exact ne_of_lt hs
  · intro i
    constructor
    · intro hi
      have h0 : i ∈ t 0 := (Finset.mem_inter.mp hi).1
      have h1 : i ∈ t 1 := (Finset.mem_inter.mp hi).2
      have hs0 := hsign 0 i
      have hs1 := hsign 1 i
      simp only [if_pos h0] at hs0
      simp only [if_pos h1] at hs1
      exact ⟨hs0, hs1⟩
    · rintro ⟨h0, h1⟩
      apply Finset.mem_inter.mpr
      constructor
      · by_contra hn
        have hneg := hsign 0 i
        simp [hn] at hneg
        linarith
      · by_contra hn
        have hneg := hsign 1 i
        simp [hn] at hneg
        linarith

/-- Paired matroid pivot realizations packaged directly as affine intersection residuals, ready
for the two-stream tail count. -/
theorem pairedRecordsPivots_intersection_affine {α : Type*} [Fintype α] [DecidableEq α]
    {r q n : ℕ} (M : Fin 2 → Matroid α)
    (b : Fin 2 → ℕ → α) (a : Fin 2 → Fin q → α)
    (test : Fin 2 → Fin n → α) (time : Fin 2 → Occurrence r q → ℕ)
    (scale : ℕ) (hqs : q ≤ scale)
    (oldMark : Fin 2 → Fin r → Bool)
    (movableMark : Fin 2 → Fin q → Bool)
    (t : Fin 2 → Finset (Fin n))
    (horder : ∀ s, OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (hground : ∀ s (o : Occurrence r q), occurrenceLabel (b s) (a s) o ∈ (M s).E)
    (hrecords : ∀ s, RecordsPivots (M s) (occurrenceLabel (b s) (a s))
      (test s) (time s) (oldMark s) (movableMark s) (t s)) :
    ∃ x : Fin q → ℝ, ∀ f : Fin n,
      (∀ s, pairedPivotLinear (pairedRecordsSupport M b a test time)
        pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0))
        s f x + pairedPivotConstant (pairedRecordsSupport M b a test time)
        pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f ≠ 0) ∧
      (f ∈ t 0 ∩ t 1 ↔
        (0 < pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0))
          0 f x + pairedPivotConstant (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsConstant scale time oldMark) 0 f ∧
         0 < pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0))
          1 f x + pairedPivotConstant (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsConstant scale time oldMark) 1 f)) := by
  obtain ⟨x, hsign⟩ := pairedRecordsPivots_affine M b a test time scale hqs
    oldMark movableMark t horder htime hground hrecords
  refine ⟨x, ?_⟩
  intro f
  obtain ⟨hnonzero, hiff⟩ := pairedPositiveIntersection_affine_spec
    (fun (s, i) => pairedPivotLinear (pairedRecordsSupport M b a test time)
      pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s i)
    (fun (s, i) => pairedPivotConstant (pairedRecordsSupport M b a test time)
      pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s i)
    t x hsign
  exact ⟨fun s => hnonzero s f, hiff f⟩

/-- The paired affine realization also applies when pivot patterns are obtained by the standard
nonloop-and-spanning existence theorem independently in each stream. This keeps the two pattern
sets separate while preserving the one shared movable-coordinate vector. -/
theorem pairedRecordsPivots_affine_of_spanning
    {α : Type*} [Fintype α] [DecidableEq α]
    {r q n : ℕ} (M : Fin 2 → Matroid α)
    (b : Fin 2 → ℕ → α) (a : Fin 2 → Fin q → α)
    (test : Fin 2 → Fin n → α) (time : Fin 2 → Occurrence r q → ℕ)
    (scale : ℕ) (hqs : q ≤ scale)
    (oldMark : Fin 2 → Fin r → Bool)
    (movableMark : Fin 2 → Fin q → Bool)
    (horder : ∀ s, OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (hground : ∀ s (o : Occurrence r q), occurrenceLabel (b s) (a s) o ∈ (M s).E)
    (hnonloop : ∀ s f, test s f ∉ (M s).closure ∅)
    (hspan : ∀ s f, test s f ∈ (M s).closure
      (Set.range (occurrenceLabel (r := r) (b s) (a s)))) :
    ∃ t : Fin 2 → Finset (Fin n), ∃ x : Fin q → ℝ, ∀ s f,
      if f ∈ t s then
        0 < pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s f x +
          pairedPivotConstant (pairedRecordsSupport M b a test time)
            pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f
      else
        pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s f x +
          pairedPivotConstant (pairedRecordsSupport M b a test time)
            pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f < 0 := by
  classical
  have hexists (s : Fin 2) : ∃ t : Finset (Fin n),
      RecordsPivots (M s) (occurrenceLabel (b s) (a s)) (test s) (time s)
        (oldMark s) (movableMark s) t :=
    recordsPivots_exists (M s) (occurrenceLabel (b s) (a s)) (test s) (time s)
      (oldMark s) (movableMark s) (hnonloop s) (hspan s)
  choose t ht using hexists
  exact ⟨t, pairedRecordsPivots_affine M b a test time scale hqs oldMark movableMark t
    horder htime hground ht⟩

/-- Prefix-spanning old occurrences provide the nonloop/spanning conditions needed for the
independent streamwise pivot-pattern construction, so the two affine realizations can then be
made with one shared movable vector. -/
theorem pairedRecordsPivots_affine_of_old_spanning
    {α : Type*} [Fintype α] [DecidableEq α]
    {r q n : ℕ} (M : Fin 2 → Matroid α)
    (b : Fin 2 → ℕ → α) (a : Fin 2 → Fin q → α)
    (test : Fin 2 → Fin n → α) (time : Fin 2 → Occurrence r q → ℕ)
    (scale : ℕ) (hqs : q ≤ scale)
    (oldMark : Fin 2 → Fin r → Bool)
    (movableMark : Fin 2 → Fin q → Bool)
    (horder : ∀ s, OldOrdered (time s))
    (htime : ∀ s, Function.Injective (time s))
    (hground : ∀ s (o : Occurrence r q), occurrenceLabel (b s) (a s) o ∈ (M s).E)
    (holdspan : ∀ s, (M s).closure (oldPrefix (b s) r) = (M s).E)
    (htest : ∀ s f, test s f ∈ (M s).E ∧ test s f ∉ (M s).closure ∅) :
    ∃ t : Fin 2 → Finset (Fin n), ∃ x : Fin q → ℝ, ∀ s f,
      if f ∈ t s then
        0 < pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s f x +
          pairedPivotConstant (pairedRecordsSupport M b a test time)
            pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f
      else
        pairedPivotLinear (pairedRecordsSupport M b a test time)
          pairedRecordsCoord (pairedRecordsCoefficient scale time movableMark (movableMark 0)) s f x +
          pairedPivotConstant (pairedRecordsSupport M b a test time)
            pairedRecordsCoord (pairedRecordsConstant scale time oldMark) s f < 0 := by
  classical
  have hx (s : Fin 2) : ∃ t : Finset (Fin n),
      t ∈ markedPivotPatterns (M s) (b s) (a s) (test s) (oldMark s) ∧
      RecordsPivots (M s) (occurrenceLabel (b s) (a s)) (test s) (time s)
        (oldMark s) (movableMark s) t :=
    recorded_pattern_exists_of_old_spanning (M s) (b s) (a s) (test s) (oldMark s)
      (holdspan s) (htest s) (time s) (horder s) (htime s) (movableMark s)
  choose t ht using hx
  exact ⟨t, pairedRecordsPivots_affine M b a test time scale hqs oldMark movableMark t
    horder htime hground (fun s => (ht s).2)⟩

end TightCorner


