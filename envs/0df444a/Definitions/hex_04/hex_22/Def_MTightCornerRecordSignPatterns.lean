-- Prove2me | Definitions.hex_04.hex_22.Def_MTightCornerRecordSignPatterns
-- name    : MTightCornerRecordSignPatterns
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:38:14.919905+00:00
-- url     : https://prove2.me/theorems/0422fb47-d397-5dd2-8495-02dba20fe6e4
-- title:
--   Matroid prophet module Submission.TightCorner.RecordSignPatterns
-- statement:
--   Module `Submission.TightCorner.RecordSignPatterns` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RecordSignPatterns.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_f3.hex_21.Def_MOAIProbabilityMatroidProphetPivotsSign

/-!
Finite-dimensional affine sign-pattern bounds used by the residual-family argument
in Chen's proof.  These are counting primitives only: they do not assert that the
target matroid residuals admit the required affine encoding.
-/

namespace TightCorner

open OAI.MatroidProphet.Pivots

/-- Any family of strict sign patterns of finitely many affine functionals on a
finite-dimensional real vector space has the standard binomial bound. -/
theorem affine_residual_sign_patterns_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (v : ι → X →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (F : Finset (Finset ι)) (hF : F ⊆ affinePatterns v c) :
    F.card ≤ ∑ k ∈ Finset.Iic (Module.finrank ℝ X), (Fintype.card ι).choose k := by
  exact (Finset.card_le_card hF).trans (card_affinePatterns_le v c)

/-- Restrict a vector of `d` real coordinates to its first `q` coordinates. -/
def finPrefixLinear {q d : ℕ} (hqd : q ≤ d) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun x i := x (Fin.castLE hqd i)
  map_add' x y := by
    funext i
    rfl
  map_smul' a x := by
    funext i
    rfl

/-- Extend a `q`-coordinate vector by zero to `d` coordinates. -/
def finZeroExtend {q d : ℕ} (hqd : q ≤ d) (x : Fin q → ℝ) : Fin d → ℝ :=
  fun i => if hi : i.val < q then x ⟨i.val, hi⟩ else 0

@[simp] theorem finPrefixLinear_finZeroExtend {q d : ℕ} (hqd : q ≤ d)
    (x : Fin q → ℝ) : finPrefixLinear hqd (finZeroExtend hqd x) = x := by
  funext i
  simp [finPrefixLinear, finZeroExtend]

/-- Every affine sign pattern expressible in `q` coordinates remains expressible when the
coordinate space is padded with unused zero coordinates. This lets a paired-pivot witness use
its natural movable-coordinate count while downstream counting uses a larger residual space. -/
theorem affinePatterns_finPrefix_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q d : ℕ} (hqd : q ≤ d)
    (v : ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    affinePatterns v c ⊆ affinePatterns (fun i => v i ∘ₗ finPrefixLinear hqd) c := by
  intro t ht
  rw [mem_affinePatterns] at ht ⊢
  obtain ⟨x, hx⟩ := ht
  refine ⟨finZeroExtend hqd x, ?_⟩
  intro i
  simpa [LinearMap.comp_apply] using hx i

/-- Pad a paired affine realization from its movable coordinates into the larger residual
coordinate space used by the six-role sign-pattern count. -/
theorem two_stream_affine_realization_finZeroExtend
    {ι : Type*} [DecidableEq ι] {q d : ℕ} (hqd : q ≤ d)
    (v : Fin 2 × ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ R ∈ F, ∃ x : Fin q → ℝ, ∀ s i,
      if i ∈ R then 0 < v (s, i) x + c (s, i)
      else v (s, i) x + c (s, i) < 0) :
    ∀ R ∈ F, ∃ y : Fin d → ℝ, ∀ s i,
      if i ∈ R then
        (v (s, i) ∘ₗ finPrefixLinear hqd) y + c (s, i) > 0
      else (v (s, i) ∘ₗ finPrefixLinear hqd) y + c (s, i) < 0 := by
  intro R hR
  obtain ⟨x, hx⟩ := hF R hR
  refine ⟨finZeroExtend hqd x, ?_⟩
  intro s i
  simpa [LinearMap.comp_apply] using hx s i

/-- Pad paired strict-sign realizations into the larger residual space and package their
positive-set intersection in the exact nonzero affine form used by the residual-family bound. -/
theorem two_stream_affine_intersection_realization_finZeroExtend
    {ι : Type*} [DecidableEq ι] {q d : ℕ} (hqd : q ≤ d)
    (v : Fin 2 × ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ R ∈ F, ∃ x : Fin q → ℝ, ∀ s i,
      if i ∈ R then 0 < v (s, i) x + c (s, i)
      else v (s, i) x + c (s, i) < 0) :
    ∀ R ∈ F, ∃ y : Fin d → ℝ,
      (∀ s i, (v (s, i) ∘ₗ finPrefixLinear hqd) y + c (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔
        (0 < (v (0, i) ∘ₗ finPrefixLinear hqd) y + c (0, i) ∧
         0 < (v (1, i) ∘ₗ finPrefixLinear hqd) y + c (1, i)) := by
  intro R hR
  obtain ⟨y, hy⟩ := two_stream_affine_realization_finZeroExtend hqd v c F hF R hR
  refine ⟨y, ?_, ?_⟩
  · intro s i
    by_cases hi : i ∈ R
    · have hp := hy s i
      simp only [hi, ↓reduceIte] at hp
      exact ne_of_gt hp
    · have hn := hy s i
      simp only [hi, ↓reduceIte] at hn
      exact ne_of_lt hn
  · intro i
    constructor
    · intro hi
      have h0 := hy 0 i
      have h1 := hy 1 i
      simp only [hi, ↓reduceIte] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      by_contra hn
      have hneg := hy 0 i
      simp only [hn, ↓reduceIte] at hneg
      linarith

/-- Six per-label roles matching the record's generator split: none, activation, retained
active generator, shifted active generator, omitted active generator, and witness. Only the
first and third active-generator subroles pay the tested-label overlap correction. -/
noncomputable def recordSixRoleChoiceWeight {ι : Type*} [DecidableEq ι]
    (Y : Finset ι) (a₀ a₁ p w : ℝ) (e : ι) (r : Fin 6) : ℝ :=
  if r = 0 then 1
  else if r = 1 then a₀
  else if r = 2 then (if e ∈ Y then a₁ / p else a₁)
  else if r = 3 then a₁
  else if r = 4 then (if e ∈ Y then a₁ / p else a₁)
  else if e ∈ Y then w else 0

/-- Labels assigned one of the six record roles by a finite role assignment. -/
def recordSixRoleAssignmentClass {ι : Type*} [Fintype ι]
    (f : ι → Fin 6) (k : Fin 6) : Finset ι :=
  Finset.univ.filter (fun e => f e = k)

/-- Distinct six-way roles always determine disjoint label sets. -/
theorem recordSixRoleAssignmentClass_disjoint {ι : Type*} [Fintype ι]
    (f : ι → Fin 6) (a b : Fin 6) (hab : a ≠ b) :
    Disjoint (recordSixRoleAssignmentClass f a) (recordSixRoleAssignmentClass f b) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  simp only [recordSixRoleAssignmentClass, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hab (ha.symm.trans hb)

/-- The cardinality of a union of four distinct role classes is the sum of their sizes. -/
theorem recordSixRoleAssignmentClass_four_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (recordSixRoleAssignmentClass f a ∪ recordSixRoleAssignmentClass f b ∪
      recordSixRoleAssignmentClass f c ∪ recordSixRoleAssignmentClass f d).card =
      (recordSixRoleAssignmentClass f a).card +
        (recordSixRoleAssignmentClass f b).card +
        (recordSixRoleAssignmentClass f c).card +
        (recordSixRoleAssignmentClass f d).card := by
  have hAB : Disjoint (recordSixRoleAssignmentClass f a)
      (recordSixRoleAssignmentClass f b) := recordSixRoleAssignmentClass_disjoint f a b hab
  have hABC : Disjoint
      (recordSixRoleAssignmentClass f a ∪ recordSixRoleAssignmentClass f b)
      (recordSixRoleAssignmentClass f c) := by
    rw [Finset.disjoint_left]
    intro x hx hc
    rcases Finset.mem_union.mp hx with ha | hb
    · exact (Finset.disjoint_left.mp
        (recordSixRoleAssignmentClass_disjoint f a c hac) ha) hc
    · exact (Finset.disjoint_left.mp
        (recordSixRoleAssignmentClass_disjoint f b c hbc) hb) hc
  have hABCD : Disjoint
      (recordSixRoleAssignmentClass f a ∪ recordSixRoleAssignmentClass f b ∪
        recordSixRoleAssignmentClass f c)
      (recordSixRoleAssignmentClass f d) := by
    rw [Finset.disjoint_left]
    intro x hx hd
    rcases Finset.mem_union.mp hx with habc | hc
    · rcases Finset.mem_union.mp habc with ha | hb
      · exact (Finset.disjoint_left.mp
          (recordSixRoleAssignmentClass_disjoint f a d had) ha) hd
      · exact (Finset.disjoint_left.mp
          (recordSixRoleAssignmentClass_disjoint f b d hbd) hb) hd
    · exact (Finset.disjoint_left.mp
        (recordSixRoleAssignmentClass_disjoint f c d hcd) hc) hd
  rw [Finset.card_union_of_disjoint hABCD,
      Finset.card_union_of_disjoint hABC,
      Finset.card_union_of_disjoint hAB]

/-- The four-generator and residual-variable cardinalities used by the probability/tilt bridge. -/
theorem recordSixRole_generator_card_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) :
    (recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 2 ∪
      recordSixRoleAssignmentClass f 3 ∪ recordSixRoleAssignmentClass f 4).card =
      (recordSixRoleAssignmentClass f 1).card +
        (recordSixRoleAssignmentClass f 2).card +
        (recordSixRoleAssignmentClass f 3).card +
        (recordSixRoleAssignmentClass f 4).card := by
  exact recordSixRoleAssignmentClass_four_card f 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- All four six-role generator classes are disjoint from the witness class. -/
theorem recordSixRole_generator_witness_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) :
    Disjoint (recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 2 ∪
      recordSixRoleAssignmentClass f 3 ∪ recordSixRoleAssignmentClass f 4)
      (recordSixRoleAssignmentClass f 5) := by
  rw [Finset.disjoint_left]
  intro e he hz
  simp only [Finset.mem_union] at he
  rcases he with (((h1 | h2) | h3) | h4)
  · exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 1 5 (by decide)) h1) hz
  · exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 2 5 (by decide)) h2) hz
  · exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 3 5 (by decide)) h3) hz
  · exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 4 5 (by decide)) h4) hz

/-- Group the per-label six-role weight product by the role classes of an assignment. -/
theorem recordSixRoleChoiceWeight_product_classes {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w : ℝ) (f : ι → Fin 6) :
    (∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      ∏ k : Fin 6, ∏ e ∈ recordSixRoleAssignmentClass f k,
        recordSixRoleChoiceWeight Y a₀ a₁ p w e k := by
  classical
  have hgroup :
      (∏ k : Fin 6, ∏ e ∈ Finset.univ with f e = k,
        recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
        ∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e) := by
    simpa using (Finset.prod_fiberwise_eq_prod_filter Finset.univ Finset.univ f
      (fun e => recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)))
  calc
    _ = ∏ k : Fin 6, ∏ e ∈ Finset.univ with f e = k,
          recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e) := hgroup.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro k hk
      apply Finset.prod_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]

/-- Product of the tested/untested active-label tilt factors, expressed using the size of
its tested overlap. -/
theorem prod_if_mem_div_card {ι : Type*} [DecidableEq ι] (S Y : Finset ι)
    (a p : ℝ) (hp : p ≠ 0) :
    (∏ e ∈ S, if e ∈ Y then a / p else a) =
      a ^ S.card / p ^ (S ∩ Y).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    by_cases hy : e ∈ Y
    · simp [he, hy, ih, Finset.card_insert_of_notMem, pow_succ] <;>
        field_simp [hp] <;> ring
    · simp [he, hy, ih, Finset.card_insert_of_notMem, pow_succ] <;>
        field_simp [hp] <;> ring

/-- Explicitly factor the six-role product into generator, tested-overlap, and witness
contributions. The witness class must lie inside the tested labels, as in the residual-tail event. -/
theorem recordSixRoleChoiceWeight_product_class_factors {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w : ℝ) (f : ι → Fin 6)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y) :
    (∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      a₀ ^ (recordSixRoleAssignmentClass f 1).card *
        (∏ e ∈ recordSixRoleAssignmentClass f 2,
          if e ∈ Y then a₁ / p else a₁) *
        a₁ ^ (recordSixRoleAssignmentClass f 3).card *
        (∏ e ∈ recordSixRoleAssignmentClass f 4,
          if e ∈ Y then a₁ / p else a₁) *
        w ^ (recordSixRoleAssignmentClass f 5).card := by
  rw [recordSixRoleChoiceWeight_product_classes]
  have hw :
      (∏ e ∈ recordSixRoleAssignmentClass f 5, if e ∈ Y then w else 0) =
        w ^ (recordSixRoleAssignmentClass f 5).card := by
    calc
      _ = ∏ e ∈ recordSixRoleAssignmentClass f 5, w := by
        apply Finset.prod_congr rfl
        intro e he
        simp [h5 he]
      _ = _ := by simp
  simp [recordSixRoleChoiceWeight, Fin.prod_univ_succ, Fin.prod_univ_zero, h5]
  rw [hw]
  ring

/-- The factored tilt product with the two tested-overlap correction powers made explicit. -/
theorem recordSixRoleChoiceWeight_product_overlap_card_formula {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w : ℝ) (f : ι → Fin 6)
    (hp : p ≠ 0) (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y) :
    (∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      a₀ ^ (recordSixRoleAssignmentClass f 1).card *
        (a₁ ^ (recordSixRoleAssignmentClass f 2).card /
          p ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
        a₁ ^ (recordSixRoleAssignmentClass f 3).card *
        (a₁ ^ (recordSixRoleAssignmentClass f 4).card /
          p ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
        w ^ (recordSixRoleAssignmentClass f 5).card := by
  rw [recordSixRoleChoiceWeight_product_class_factors Y a₀ a₁ p w f h5]
  rw [prod_if_mem_div_card (recordSixRoleAssignmentClass f 2) Y a₁ p hp]
  rw [prod_if_mem_div_card (recordSixRoleAssignmentClass f 4) Y a₁ p hp]

/-- The weighted integer count certificate for a residual set implies the exact rational
resource slack used by the record-seed tilt, specialized to an actual six-role assignment. -/
theorem recordSixRole_weighted_count_to_resource_slack {ι : Type*} [Fintype ι]
    (f : ι → Fin 6) (R : Finset ι)
    (h : (81 : ℝ) * (recordSixRoleAssignmentClass f 1).card +
      (83 : ℝ) * (recordSixRoleAssignmentClass f 2).card +
      (83 : ℝ) * (recordSixRoleAssignmentClass f 3).card +
      (83 : ℝ) * (recordSixRoleAssignmentClass f 4).card +
      (84 : ℝ) * (recordSixRoleAssignmentClass f 5).card ≤ (8 : ℝ) * R.card) :
    0 ≤ (R.card : ℝ) - (81 / 8 : ℝ) * (recordSixRoleAssignmentClass f 1).card -
      (83 / 8 : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (83 / 8 : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (83 / 8 : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (84 / 8 : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
  nlinarith

/-- The number of active-generator and witness variables in a six-role assignment. -/
def recordSixRoleResidualDimension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) : ℕ :=
  (recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
    recordSixRoleAssignmentClass f 4 ∪ recordSixRoleAssignmentClass f 5).card

theorem recordSixRoleResidualDimension_card_sum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → Fin 6) :
    recordSixRoleResidualDimension f =
      (recordSixRoleAssignmentClass f 2).card +
        (recordSixRoleAssignmentClass f 3).card +
        (recordSixRoleAssignmentClass f 4).card +
        (recordSixRoleAssignmentClass f 5).card := by
  exact recordSixRoleAssignmentClass_four_card f 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The residual-coordinate space includes at least the entire retained-generator role, so any
movable-coordinate count bounded by that role's cardinality also fits in the residual dimension. -/
theorem recordSixRoleResidualDimension_ge_class_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → Fin 6) :
    (recordSixRoleAssignmentClass f 2).card ≤ recordSixRoleResidualDimension f := by
  rw [recordSixRoleResidualDimension_card_sum]
  omega

theorem recordSixRoleResidualDimension_ge_of_le_class_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → Fin 6) (q : ℕ)
    (hq : q ≤ (recordSixRoleAssignmentClass f 2).card) :
    q ≤ recordSixRoleResidualDimension f :=
  hq.trans (recordSixRoleResidualDimension_ge_class_two f)

theorem recordSixRoleResidualDimension_ge_of_injective_role_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (q : ℕ) (a : Fin q → ι)
    (hinj : Function.Injective a)
    (hrole : ∀ j, a j ∈ recordSixRoleAssignmentClass f 2) :
    q ≤ recordSixRoleResidualDimension f := by
  let g : Fin q → {e : ι // e ∈ recordSixRoleAssignmentClass f 2} :=
    fun j => ⟨a j, hrole j⟩
  have hg : Function.Injective g := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  calc
    q = Fintype.card (Fin q) := by simp
    _ ≤ Fintype.card {e : ι // e ∈ recordSixRoleAssignmentClass f 2} :=
      Fintype.card_le_of_injective g hg
    _ = (recordSixRoleAssignmentClass f 2).card := by simp
    _ ≤ recordSixRoleResidualDimension f := recordSixRoleResidualDimension_ge_class_two f

/-- An injective choice of movable labels from role 2 is sufficient to lift strict paired signs
into the six-role residual dimension, yielding the exact affine-intersection interface. -/
theorem recordSixRole_affine_intersection_of_injective_movable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Fin 6) {q : ℕ}
    (a : Fin q → ι) (hinj : Function.Injective a)
    (hrole : ∀ j, a j ∈ recordSixRoleAssignmentClass f 2)
    (v : Fin 2 × ι → (Fin q → ℝ) →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ R ∈ F, ∃ x : Fin q → ℝ, ∀ s i,
      if i ∈ R then 0 < v (s, i) x + c (s, i)
      else v (s, i) x + c (s, i) < 0) :
    ∀ R ∈ F, ∃ y : Fin (recordSixRoleResidualDimension f) → ℝ,
      (∀ s i,
        (v (s, i) ∘ₗ finPrefixLinear
          (recordSixRoleResidualDimension_ge_of_injective_role_two f q a hinj hrole)) y +
            c (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔
        (0 < (v (0, i) ∘ₗ finPrefixLinear
          (recordSixRoleResidualDimension_ge_of_injective_role_two f q a hinj hrole)) y +
            c (0, i) ∧
         0 < (v (1, i) ∘ₗ finPrefixLinear
          (recordSixRoleResidualDimension_ge_of_injective_role_two f q a hinj hrole)) y +
            c (1, i)) := by
  exact two_stream_affine_intersection_realization_finZeroExtend
    (recordSixRoleResidualDimension_ge_of_injective_role_two f q a hinj hrole)
    v c F hF

/-- A finite retained-generator set in role 2 can be converted to the injective movable-label
interface needed by the paired-pivot dimension bound. The caller still has to establish that the
actual policy's chosen movable labels lie in such a set. -/
theorem exists_fin_embedding_role_two_of_finset
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (K : Finset ι) (hK : ∀ e ∈ K,
      e ∈ recordSixRoleAssignmentClass f 2) (q : ℕ) (hq : q ≤ K.card) :
    ∃ a : Fin q → ι, Function.Injective a ∧
      (∀ j, a j ∈ recordSixRoleAssignmentClass f 2) ∧
      q ≤ recordSixRoleResidualDimension f := by
  let a : Fin q → ι := fun j => ((K.equivFin).symm (Fin.castLE hq j)).val
  have ha : ∀ j, a j ∈ recordSixRoleAssignmentClass f 2 := by
    intro j
    exact hK _ ((K.equivFin).symm (Fin.castLE hq j)).property
  have hinj : Function.Injective a := by
    intro i j hij
    have heq : ((K.equivFin).symm (Fin.castLE hq i)) =
        ((K.equivFin).symm (Fin.castLE hq j)) := Subtype.ext hij
    have hcast : Fin.castLE hq i = Fin.castLE hq j := (K.equivFin).symm.injective heq
    exact Fin.castLE_injective hq hcast
  exact ⟨a, hinj, ha, recordSixRoleResidualDimension_ge_of_injective_role_two
    f q a hinj ha⟩

/-- Set-valued generator families, as returned by the nominal-rank construction, have the same
role-two embedding interface when their finite cardinality is large enough. -/
theorem exists_fin_embedding_role_two_of_finite_set
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (K : Set ι) (hKfinite : K.Finite)
    (hK : ∀ e ∈ K, e ∈ recordSixRoleAssignmentClass f 2)
    (q : ℕ) (hq : q ≤ K.ncard) :
    ∃ a : Fin q → ι, Function.Injective a ∧
      (∀ j, a j ∈ recordSixRoleAssignmentClass f 2) ∧
      q ≤ recordSixRoleResidualDimension f := by
  classical
  let k : Finset ι := hKfinite.toFinset
  have hk : (k : Set ι) = K := by simp [k]
  have hkc : K.ncard = k.card := by
    simpa [k] using Set.ncard_eq_toFinset_card K hKfinite
  have hrole : ∀ e ∈ k, e ∈ recordSixRoleAssignmentClass f 2 := by
    intro e he
    exact hK e (hk ▸ (Finset.mem_coe.mpr he))
  have hq' : q ≤ k.card := hkc ▸ hq
  exact exists_fin_embedding_role_two_of_finset f k hrole q hq'

/-- The residual exclusion in the paper's six-role encoding (no activation, opposite-parity,
or witness role occurs in the residual) supplies the three disjointness premises used by the
fixed-role seed law. -/
theorem recordSixRole_exclusions_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R : Finset ι)
    (h : Disjoint (recordSixRoleAssignmentClass f 1 ∪
      recordSixRoleAssignmentClass f 3 ∪ recordSixRoleAssignmentClass f 5) R) :
    Disjoint (recordSixRoleAssignmentClass f 1) R ∧
      Disjoint (recordSixRoleAssignmentClass f 3) R ∧
      Disjoint (recordSixRoleAssignmentClass f 5) R := by
  have h1 : recordSixRoleAssignmentClass f 1 ⊆
      recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 5 := by
    intro e he
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl he)))
  have h3 : recordSixRoleAssignmentClass f 3 ⊆
      recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 5 := by
    intro e he
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr he)))
  have h5 : recordSixRoleAssignmentClass f 5 ⊆
      recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 5 := by
    intro e he
    exact Finset.mem_union.mpr (Or.inr he)
  exact ⟨Finset.disjoint_of_subset_left h1 h,
    Finset.disjoint_of_subset_left h3 h,
    Finset.disjoint_of_subset_left h5 h⟩

/-- Under the six-state residual exclusions, only the retained and omitted active classes can
contribute to the tested-set overlap correction. -/
theorem recordSixRole_overlap_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Fin 6) (R Y : Finset ι)
    (hR0 : Disjoint (recordSixRoleAssignmentClass f 1) R)
    (hRminus : Disjoint (recordSixRoleAssignmentClass f 3) R)
    (hRY : R ⊆ Y) :
    ((recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 2 ∪
        recordSixRoleAssignmentClass f 3 ∪ recordSixRoleAssignmentClass f 4) ∩ R) ⊆
      (recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 4) ∩ Y := by
  classical
  intro e he
  simp only [Finset.mem_inter, Finset.mem_union] at he ⊢
  rcases he.1 with (((h1 | h2) | h3) | h4)
  · exact False.elim ((Finset.disjoint_left.mp hR0 h1) he.2)
  · exact ⟨Or.inl h2, hRY he.2⟩
  · exact False.elim ((Finset.disjoint_left.mp hRminus h3) he.2)
  · exact ⟨Or.inr h4, hRY he.2⟩

/-- Exact local generating product for the six roles, with overlap charges only on the two
roles whose residual intersection is allowed by the affine encoding. -/
theorem recordSixRoleChoice_generating_function {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w : ℝ) :
    (∑ f : ι → Fin 6, ∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      (∏ e, if e ∈ Y then 1 + a₀ + a₁ / p + a₁ + a₁ / p + w
        else 1 + a₀ + 3 * a₁) := by
  classical
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro e he
  by_cases h : e ∈ Y
  · simp [recordSixRoleChoiceWeight, h, Fin.sum_univ_succ] <;> ring
  · simp [recordSixRoleChoiceWeight, h, Fin.sum_univ_succ] <;> ring

private def pairedIndexLift {ι : Type*} (t : Finset ι) : Finset (Fin 2 × ι) :=
  Finset.univ ×ˢ t

private lemma pairedIndexLift_injective {ι : Type*} :
    Function.Injective (pairedIndexLift (ι := ι)) := by
  intro s t h
  ext i
  have hi := congrArg (fun u : Finset (Fin 2 × ι) => ((0 : Fin 2), i) ∈ u) h
  simpa [pairedIndexLift] using hi

/-- Labels receiving one fixed role in a `Fin 4` assignment. -/
def recordRoleAssignmentClass {ι : Type*} [Fintype ι] (f : ι → Fin 4) (k : Fin 4) :
    Finset ι := Finset.univ.filter (fun e => f e = k)

/-- Distinct choices of a four-role assignment induce disjoint label sets. -/
theorem recordRoleAssignmentClass_disjoint {ι : Type*} [Fintype ι]
    (f : ι → Fin 4) (a b : Fin 4) (hab : a ≠ b) :
    Disjoint (recordRoleAssignmentClass f a) (recordRoleAssignmentClass f b) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  simp only [recordRoleAssignmentClass, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hab (ha.symm.trans hb)

/-- The activation, active, and witness label sets extracted from one assignment satisfy
exactly the pairwise-disjointness side conditions of the role-tuple union theorem. -/
theorem recordRoleAssignment_classes_disjoint {ι : Type*} [Fintype ι]
    (f : ι → Fin 4) :
    Disjoint (recordRoleAssignmentClass f 1) (recordRoleAssignmentClass f 2) ∧
    Disjoint (recordRoleAssignmentClass f 1) (recordRoleAssignmentClass f 3) ∧
    Disjoint (recordRoleAssignmentClass f 2) (recordRoleAssignmentClass f 3) := by
  exact ⟨recordRoleAssignmentClass_disjoint f 1 2 (by decide),
    recordRoleAssignmentClass_disjoint f 1 3 (by decide),
    recordRoleAssignmentClass_disjoint f 2 3 (by decide)⟩

/-- At each label the four disjoint choices are none, activation generator, active
 generator, and witness. A generator on a tested label pays the overlap correction `1/p`; a
witness is only allowed on tested labels. -/
noncomputable def recordRoleChoiceWeight {ι : Type*} [DecidableEq ι] (Y : Finset ι)
    (a₀ a₁ p w : ℝ) (e : ι) (r : Fin 4) : ℝ :=
  if r = 0 then 1 else if r = 1 then (if e ∈ Y then a₀ / p else a₀)
    else if r = 2 then (if e ∈ Y then a₁ / p else a₁)
    else if e ∈ Y then w else 0

/-- Enumerating the disjoint choices yields the exact local generating factors. This is an
algebraic identity; the separate role-probability theorem is still needed to justify weights. -/
theorem recordRoleChoice_generating_function {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (a₀ a₁ p w : ℝ) :
    (∑ f : ι → Fin 4, ∏ e, recordRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      ∏ e, if e ∈ Y then 1 + a₀ / p + a₁ / p + w else 1 + a₀ + a₁ := by
  classical
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro e he
  by_cases h : e ∈ Y
  · simp [recordRoleChoiceWeight, h, Fin.sum_univ_succ] <;> ring
  · simp [recordRoleChoiceWeight, h, Fin.sum_univ_succ] <;> ring

/-- Splitting the generating product into tested and untested labels gives the two factors
used in the tail bound. -/
theorem recordRoleChoice_product_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (a b : ℝ) :
    (∏ e, if e ∈ Y then b else a) =
      a ^ (Fintype.card ι - Y.card) * b ^ Y.card := by
  classical
  have hpoint (e : ι) :
      (if e ∈ Y then b else a) =
        (if e ∈ Y then b else 1) * (if e ∈ Yᶜ then a else 1) := by
    by_cases he : e ∈ Y <;> simp [he]
  calc
    _ = ∏ e, (if e ∈ Y then b else 1) * (if e ∈ Yᶜ then a else 1) := by
      apply Finset.prod_congr rfl
      intro e he
      exact hpoint e
    _ = (∏ e, if e ∈ Y then b else 1) * (∏ e, if e ∈ Yᶜ then a else 1) :=
      Finset.prod_mul_distrib
    _ = a ^ (Fintype.card ι - Y.card) * b ^ Y.card := by
      rw [Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
      simp [Finset.prod_const, Finset.card_compl, mul_comm]

/-- Closed form of the six-role generating function, separating tested and untested labels. -/
theorem recordSixRoleChoice_generating_function_closed {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w : ℝ) :
    (∑ f : ι → Fin 6, ∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      (1 + a₀ + 3 * a₁) ^ (Fintype.card ι - Y.card) *
        (1 + a₀ + 2 * a₁ / p + a₁ + w) ^ Y.card := by
  rw [recordSixRoleChoice_generating_function, recordRoleChoice_product_formula]
  congr 1 <;> ring

/-- Six-role generating-function tilt in the refined form used by the record: the untested
factor uses all three active subroles, while only two tested active subroles pay `1/p`. -/
theorem recordSixRoleChoice_tail_generating_function {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w u W : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hp : 0 < p) (hp1 : p ≤ 1)
    (hw : 0 ≤ w) (hW : w ≤ W) (hu : a₀ + 3 * a₁ ≤ u) :
    (∑ f : ι → Fin 6, ∏ e, recordSixRoleChoiceWeight Y a₀ a₁ p w e (f e)) ≤
      (1 + u) ^ (Fintype.card ι - Y.card) *
        (1 + u + (2 / 3 : ℝ) * u * (1 / p - 1) + W) ^ Y.card := by
  rw [recordSixRoleChoice_generating_function_closed]
  have hu0 : 0 ≤ u := by linarith
  have hW0 : 0 ≤ W := le_trans hw hW
  have hr : 0 ≤ 1 / p - 1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hp).2 (by nlinarith)
  have ha1 : a₁ ≤ u / 3 := by nlinarith
  have hactive : 2 * a₁ * (1 / p - 1) ≤ (2 / 3 : ℝ) * u * (1 / p - 1) := by
    apply mul_le_mul_of_nonneg_right
    · nlinarith
    · exact hr
  have hinside :
      1 + a₀ + 2 * a₁ / p + a₁ + w ≤
        1 + u + (2 / 3 : ℝ) * u * (1 / p - 1) + W := by
    have hid : a₀ + 2 * a₁ / p + a₁ =
        (a₀ + 3 * a₁) + 2 * a₁ * (1 / p - 1) := by
      field_simp
      ring
    calc
      _ = 1 + (a₀ + 2 * a₁ / p + a₁) + w := by ring
      _ = 1 + (a₀ + 3 * a₁ + 2 * a₁ * (1 / p - 1)) + w := by rw [hid]
      _ ≤ 1 + u + (2 / 3 : ℝ) * u * (1 / p - 1) + W := by linarith
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact pow_le_pow_left₀ (by positivity) hinside _
  · positivity
  · positivity

/-- Closed weighted count of the four disjoint generator/witness assignments. -/
theorem recordRoleChoice_generating_function_closed {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w : ℝ) :
    (∑ f : ι → Fin 4, ∏ e, recordRoleChoiceWeight Y a₀ a₁ p w e (f e)) =
      (1 + a₀ + a₁) ^ (Fintype.card ι - Y.card) *
        (1 + (a₀ + a₁) / p + w) ^ Y.card := by
  rw [recordRoleChoice_generating_function, recordRoleChoice_product_formula]
  congr 1
  ring

/-- The generating product is bounded by the manuscript's factors when the two generator
weights sum to at most `u` and the witness weight is at most `w`. -/
theorem recordRoleChoice_tail_generating_function {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) (a₀ a₁ p w u W : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hp : 0 < p) (hw : 0 ≤ w)
    (hW : w ≤ W) (hu : a₀ + a₁ ≤ u) :
    (∑ f : ι → Fin 4, ∏ e, recordRoleChoiceWeight Y a₀ a₁ p w e (f e)) ≤
      (1 + u) ^ (Fintype.card ι - Y.card) * (1 + u / p + W) ^ Y.card := by
  rw [recordRoleChoice_generating_function_closed]
  have hu0 : 0 ≤ u := by linarith
  have hW0 : 0 ≤ W := le_trans hw hW
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · have hinside : 1 + (a₀ + a₁) / p + w ≤ 1 + u / p + W := by
      have hdiv : (a₀ + a₁) / p ≤ u / p := div_le_div_of_nonneg_right hu hp.le
      linarith
    exact pow_le_pow_left₀ (by positivity) hinside _
  · positivity
  · positivity

/-- The tilted truncated binomial sum used to count residual sign patterns is bounded by
`(1+v)^m` whenever the tilt lies in `[0,1]`. -/
theorem weighted_binomial_partial_sum_le {m d : ℕ} {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v ^ d * (∑ i ∈ Finset.range (min d m + 1), (m.choose i : ℝ)) ≤ (1 + v) ^ m := by
  let q := min d m
  have hq : q ≤ d := Nat.min_le_left d m
  have hqm : q ≤ m := Nat.min_le_right d m
  have hsmall : v ^ d *
      (∑ i ∈ Finset.range (q + 1), (m.choose i : ℝ)) =
      ∑ i ∈ Finset.range (q + 1), v ^ d * (m.choose i : ℝ) := by
    rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.range (q + 1), v ^ d * (m.choose i : ℝ) := hsmall
    _ ≤ ∑ i ∈ Finset.range (q + 1), v ^ i * (m.choose i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hq
      have hp := pow_le_pow_of_le_one hv0 hv1 hid
      exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (m + 1), v ^ i * (m.choose i : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.succ_le_succ hqm)
      · intro i hi _
        exact mul_nonneg (pow_nonneg hv0 _) (Nat.cast_nonneg _)
    _ = (v + 1) ^ m := by
      symm
      simpa only [one_pow, mul_one] using (add_pow v (1 : ℝ) m)
    _ = (1 + v) ^ m := by rw [add_comm]

/-- Two coupled streams give two affine tests for each residual label.  If a label is
residual exactly when both streams have positive support-score, the possible residual
sets are bounded by the sign-pattern count for `2 * |ι|` affine functions.  Both
streams share the same point `x`; no independence between them is assumed. -/
theorem two_stream_affine_residual_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ t ∈ F, ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < v (s, i) x + c (s, i) else v (s, i) x + c (s, i) < 0) :
    F.card ≤
      ∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k := by
  let lift := pairedIndexLift (ι := ι)
  have hsub : F.image lift ⊆ affinePatterns v c := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x, hx⟩ := hF t ht
    apply mem_affinePatterns.mpr
    refine ⟨x, ?_⟩
    intro j
    rcases j with ⟨s, i⟩
    have hmem : (s, i) ∈ lift t ↔ i ∈ t := by simp [lift, pairedIndexLift]
    simpa only [hmem] using hx s i
  have hcard : (F.image lift).card = F.card := Finset.card_image_iff.mpr (by
    intro s hs t ht hst
    exact pairedIndexLift_injective hst)
  rw [← hcard]
  have hb := (Finset.card_le_card hsub).trans (card_affinePatterns_le v c)
  refine hb.trans_eq ?_
  congr 1
  simp [Fintype.card_prod]

/-- Residuals formed by intersecting the positive sets of two affine streams are bounded by
the sign-pattern count of all paired tests. Unlike `two_stream_affine_residual_bound`, labels
outside the intersection need not be negative in both streams: it is enough that at least one
stream is negative. -/
theorem two_stream_affine_intersection_residual_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ R ∈ F, ∃ x, (∀ s i, v (s, i) x + c (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔ (0 < v (0, i) x + c (0, i) ∧ 0 < v (1, i) x + c (1, i))) :
    F.card ≤ ∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k := by
  classical
  let project : Finset (Fin 2 × ι) → Finset ι := fun P =>
    Finset.univ.filter (fun i => ∀ s : Fin 2, (s, i) ∈ P)
  let Pset := affinePatterns v c
  have hsub : F ⊆ Pset.image project := by
    intro R hR
    obtain ⟨x, hstrict, hRiff⟩ := hF R hR
    let P : Finset (Fin 2 × ι) := Finset.univ.filter
      (fun j => 0 < v j x + c j)
    have hP : P ∈ Pset := by
      apply mem_affinePatterns.mpr
      refine ⟨x, ?_⟩
      intro j
      by_cases hp : 0 < v j x + c j
      · simp [RealizesSigns, P, hp]
      · have hn : v j x + c j < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hstrict j.1 j.2)
        simp [RealizesSigns, P, hp, hn]
    have hproject : project P = R := by
      ext i
      simp only [project, Finset.mem_filter, Finset.mem_univ, true_and]
      change (∀ s : Fin 2, (s, i) ∈ P) ↔ i ∈ R
      constructor
      · intro hs
        apply (hRiff i).2
        constructor
        · have h := hs 0
          simpa [P] using h
        · have h := hs 1
          simpa [P] using h
      · intro hi s
        have hp := (hRiff i).1 hi
        fin_cases s
        · simpa [P] using hp.1
        · simpa [P] using hp.2
    exact Finset.mem_image.mpr ⟨P, hP, hproject⟩
  calc
    F.card ≤ (Pset.image project).card := Finset.card_le_card hsub
    _ ≤ Pset.card := Finset.card_image_le
    _ ≤ ∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k := by
      simpa [Pset, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
        (card_affinePatterns_le v c)

/-- If the affine parameter space has dimension at most `d`, its two-stream strict sign
patterns are bounded by the binomial sum truncated at `min d (2 * |ι|)`. -/
theorem two_stream_affine_residual_bound_cutoff
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ t ∈ F, ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < v (s, i) x + c (s, i) else v (s, i) x + c (s, i) < 0) :
    F.card ≤
      ∑ k ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
        (2 * Fintype.card ι).choose k := by
  let m := 2 * Fintype.card ι
  let S : Finset ℕ := Finset.range (min d m + 1)
  have hbound := two_stream_affine_residual_bound v c F hF
  have hdimset : Finset.Iic (Module.finrank ℝ X) ⊆ Finset.Iic d :=
    Finset.Iic_subset_Iic.mpr hdim
  have hSsub : S ⊆ Finset.Iic d := by
    intro k hk
    simp only [S, Finset.mem_range] at hk
    simp only [Finset.mem_Iic]
    omega
  have hsum : (∑ k ∈ Finset.Iic d, m.choose k) =
      ∑ k ∈ S, m.choose k := by
    symm
    apply Finset.sum_subset hSsub
    intro k hk hnot
    have hk' : min d m + 1 ≤ k := by
      simpa only [S, Finset.mem_range, not_lt] using hnot
    have hm : m < k := by
      by_contra h
      have hkm : k ≤ m := Nat.le_of_not_gt h
      have hkd : k ≤ d := Finset.mem_Iic.mp hk
      have hkmin : k ≤ min d m := Nat.le_min.mpr ⟨hkd, hkm⟩
      omega
    simp [Nat.choose_eq_zero_of_lt hm]
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg hdimset
    (fun k hk hnot => Nat.zero_le (m.choose k))
  calc
    F.card ≤ ∑ k ∈ Finset.Iic (Module.finrank ℝ X), m.choose k := by
      simpa [m] using hbound
    _ ≤ ∑ k ∈ Finset.Iic d, m.choose k := hmono
    _ = ∑ k ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
        (2 * Fintype.card ι).choose k := by
      simpa [S, m] using hsum

/-- The dimension-cutoff count for residuals that are intersections of two affine-positive
sets, allowing mixed signs off the residual. -/
theorem two_stream_affine_intersection_residual_bound_cutoff
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hF : ∀ R ∈ F, ∃ x, (∀ s i, v (s, i) x + c (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔ (0 < v (0, i) x + c (0, i) ∧ 0 < v (1, i) x + c (1, i))) :
    F.card ≤ ∑ k ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
      (2 * Fintype.card ι).choose k := by
  let m := 2 * Fintype.card ι
  let S : Finset ℕ := Finset.range (min d m + 1)
  have hbound := two_stream_affine_intersection_residual_bound v c F hF
  have hdimset : Finset.Iic (Module.finrank ℝ X) ⊆ Finset.Iic d :=
    Finset.Iic_subset_Iic.mpr hdim
  have hSsub : S ⊆ Finset.Iic d := by
    intro k hk
    simp only [S, Finset.mem_range] at hk
    simp only [Finset.mem_Iic]
    omega
  have hsum : (∑ k ∈ Finset.Iic d, m.choose k) = ∑ k ∈ S, m.choose k := by
    symm
    apply Finset.sum_subset hSsub
    intro k hk hnot
    have hk' : min d m + 1 ≤ k := by
      simpa only [S, Finset.mem_range, not_lt] using hnot
    have hm : m < k := by
      by_contra h
      have hkm : k ≤ m := Nat.le_of_not_gt h
      have hkd : k ≤ d := Finset.mem_Iic.mp hk
      have hkmin : k ≤ min d m := Nat.le_min.mpr ⟨hkd, hkm⟩
      omega
    simp [Nat.choose_eq_zero_of_lt hm]
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg hdimset
    (fun k hk hnot => Nat.zero_le (m.choose k))
  calc
    F.card ≤ ∑ k ∈ Finset.Iic (Module.finrank ℝ X), m.choose k := by
      simpa [m] using hbound
    _ ≤ ∑ k ∈ Finset.Iic d, m.choose k := hmono
    _ = ∑ k ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
        (2 * Fintype.card ι).choose k := by
      simpa [S, m] using hsum

/-- If every residual is contained in a tested set `Y`, only the affine tests indexed by `Y`
are needed to distinguish residuals. This is the focal-set version of the two-stream sign
pattern bound used in the exact-record tail estimate. -/
theorem two_stream_affine_residual_bound_on
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Y : Finset ι) (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hRY : ∀ R ∈ F, ∀ i ∈ R, i ∈ Y)
    (hF : ∀ R ∈ F, ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ R then 0 < v (s, i) x + c (s, i) else v (s, i) x + c (s, i) < 0) :
    F.card ≤ ∑ k ∈ Finset.range (min d (2 * Y.card) + 1),
      (2 * Y.card).choose k := by
  classical
  let embed : Finset ι → Finset Y := fun R =>
    Y.attach.filter (fun i => i.1 ∈ R)
  have hmem (R : Finset ι) (i : ι) (hiY : i ∈ Y) :
      (⟨i, hiY⟩ : Y) ∈ embed R ↔ i ∈ R := by
    simp [embed]
  have hinj : Set.InjOn embed F := by
    intro R hR S hS heq
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hiY := hRY R hR i hi
      have hyR : (⟨i, hiY⟩ : Y) ∈ embed R := (hmem R i hiY).2 hi
      have hyS : (⟨i, hiY⟩ : Y) ∈ embed S := by
        rw [← heq]
        exact hyR
      exact (hmem S i hiY).1 hyS
    · intro hi
      have hiY := hRY S hS i hi
      have hyS : (⟨i, hiY⟩ : Y) ∈ embed S := (hmem S i hiY).2 hi
      have hyR : (⟨i, hiY⟩ : Y) ∈ embed R := by
        rw [heq]
        exact hyS
      exact (hmem R i hiY).1 hyR
  let F' : Finset (Finset Y) := F.image embed
  have hcard : F'.card = F.card := Finset.card_image_iff.mpr hinj
  have hF' : ∀ R' ∈ F', ∃ x, ∀ s : Fin 2, ∀ i : Y,
      if i ∈ R' then 0 < v (s, i.1) x + c (s, i.1)
      else v (s, i.1) x + c (s, i.1) < 0 := by
    intro R' hR'
    rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
    obtain ⟨x, hx⟩ := hF R hR
    refine ⟨x, ?_⟩
    intro s i
    have hmem' : i ∈ embed R ↔ i.1 ∈ R := hmem R i.1 i.2
    simpa only [hmem'] using hx s i.1
  have hb := two_stream_affine_residual_bound_cutoff (ι := Y) d hdim
    (fun si => v (si.1, si.2.1)) (fun si => c (si.1, si.2.1)) F' hF'
  rw [← hcard]
  simpa [Fintype.card_coe] using hb

/-- Focal-set count for intersection residuals. It restricts both streams' tests to `Y`,
while preserving the correct condition that membership means positive in both streams only. -/
theorem two_stream_affine_intersection_residual_bound_on
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Y : Finset ι) (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (v : Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : Fin 2 × ι → ℝ)
    (F : Finset (Finset ι))
    (hRY : ∀ R ∈ F, ∀ i ∈ R, i ∈ Y)
    (hF : ∀ R ∈ F, ∃ x, (∀ s i, v (s, i) x + c (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔ (0 < v (0, i) x + c (0, i) ∧ 0 < v (1, i) x + c (1, i))) :
    F.card ≤ ∑ k ∈ Finset.range (min d (2 * Y.card) + 1),
      (2 * Y.card).choose k := by
  classical
  let embed : Finset ι → Finset Y := fun R =>
    Y.attach.filter (fun i => i.1 ∈ R)
  have hmem (R : Finset ι) (i : ι) (hiY : i ∈ Y) :
      (⟨i, hiY⟩ : Y) ∈ embed R ↔ i ∈ R := by
    simp [embed]
  have hinj : Set.InjOn embed F := by
    intro R hR S hS heq
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hiY := hRY R hR i hi
      have hyR : (⟨i, hiY⟩ : Y) ∈ embed R := (hmem R i hiY).2 hi
      have hyS : (⟨i, hiY⟩ : Y) ∈ embed S := by rw [← heq]; exact hyR
      exact (hmem S i hiY).1 hyS
    · intro hi
      have hiY := hRY S hS i hi
      have hyS : (⟨i, hiY⟩ : Y) ∈ embed S := (hmem S i hiY).2 hi
      have hyR : (⟨i, hiY⟩ : Y) ∈ embed R := by rw [heq]; exact hyS
      exact (hmem R i hiY).1 hyR
  let F' : Finset (Finset Y) := F.image embed
  have hcard : F'.card = F.card := Finset.card_image_iff.mpr hinj
  have hF' : ∀ R' ∈ F', ∃ x, (∀ s (i : Y),
      v (s, i.1) x + c (s, i.1) ≠ 0) ∧
      ∀ i : Y, i ∈ R' ↔
        (0 < v (0, i.1) x + c (0, i.1) ∧ 0 < v (1, i.1) x + c (1, i.1)) := by
    intro R' hR'
    rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
    obtain ⟨x, hstrict, hRiff⟩ := hF R hR
    refine ⟨x, ?_, ?_⟩
    · intro s i
      exact hstrict s i.1
    · intro i
      have hmem' : i ∈ embed R ↔ i.1 ∈ R := hmem R i.1 i.2
      exact hmem'.trans (hRiff i.1)
  have hb := two_stream_affine_intersection_residual_bound_cutoff
    (ι := Y) d hdim (fun si => v (si.1, si.2.1))
    (fun si => c (si.1, si.2.1)) F' hF'
  rw [← hcard]
  simpa [Fintype.card_coe] using hb

/-- Weighted counting of residual sets over a family of role assignments. Each role assignment
may induce its own affine functionals, but its residual family is bounded by the same
sign-pattern count. This is the interface needed to combine the affine count with the role
probability generating function. -/
theorem affine_weighted_residual_family_bound
    {α ι X : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (v : α → Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : α → Fin 2 × ι → ℝ)
    (F : α → Finset (Finset ι))
    (hF : ∀ a t, t ∈ F a → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < v a (s, i) x + c a (s, i) else v a (s, i) x + c a (s, i) < 0)
    (W : α → ℝ) (hW : ∀ a, 0 ≤ W a) :
    (∑ a, ∑ t ∈ F a, W a) ≤
      (∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k) *
        (∑ a, W a) := by
  classical
  let N : ℕ := ∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k
  have hcard (a : α) : (F a).card ≤ N := by
    dsimp [N]
    exact two_stream_affine_residual_bound (v a) (c a) (F a) (hF a)
  have hinner (a : α) : (∑ t ∈ F a, W a) = ((F a).card : ℝ) * W a := by
    simp
  calc
    _ = ∑ a, ((F a).card : ℝ) * W a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hinner a
    _ ≤ ∑ a, (N : ℝ) * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard a)) (hW a)
    _ = (N : ℝ) * (∑ a, W a) := by rw [Finset.mul_sum]
    _ = _ := by rfl

/-- Weighted version with the parameter dimension capped by `d`; this keeps precisely the
truncated binomial sum required by the tilted tail estimate. -/
theorem affine_weighted_residual_family_bound_cutoff
    {α ι X : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (v : α → Fin 2 × ι → X →ₗ[ℝ] ℝ) (c : α → Fin 2 × ι → ℝ)
    (F : α → Finset (Finset ι))
    (hF : ∀ a t, t ∈ F a → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < v a (s, i) x + c a (s, i) else v a (s, i) x + c a (s, i) < 0)
    (W : α → ℝ) (hW : ∀ a, 0 ≤ W a) :
    (∑ a, ∑ t ∈ F a, W a) ≤
      (∑ k ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
        ((2 * Fintype.card ι).choose k : ℝ)) * (∑ a, W a) := by
  classical
  let N : ℕ := ∑ k ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
    (2 * Fintype.card ι).choose k
  have hcard (a : α) : (F a).card ≤ N := by
    dsimp [N]
    exact two_stream_affine_residual_bound_cutoff d hdim (v a) (c a) (F a) (hF a)
  have hinner (a : α) : (∑ t ∈ F a, W a) = ((F a).card : ℝ) * W a := by simp
  calc
    _ = ∑ a, ((F a).card : ℝ) * W a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hinner a
    _ ≤ ∑ a, (N : ℝ) * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard a)) (hW a)
    _ = (N : ℝ) * (∑ a, W a) := by rw [Finset.mul_sum]
    _ = _ := by
      congr 1
      norm_cast

/-- Assignment-dependent dimension version of the truncated affine tail estimate. Each family
may have its own affine dimension `d a`; the factor `v^(d a)` is retained per assignment, as
required when the dimension is the number of active generators plus witnesses. -/
theorem affine_weighted_residual_family_bound_varying_cutoff
    {α ι X : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (d : α → ℕ) (hdim : ∀ a, Module.finrank ℝ X ≤ d a)
    (vfun : α → Fin 2 × ι → X →ₗ[ℝ] ℝ) (cfun : α → Fin 2 × ι → ℝ)
    (F : α → Finset (Finset ι))
    (hF : ∀ a t, t ∈ F a → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < vfun a (s, i) x + cfun a (s, i)
      else vfun a (s, i) x + cfun a (s, i) < 0)
    (W : α → ℝ) (hW : ∀ a, 0 ≤ W a) (v : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ a, v ^ (d a) * (∑ t ∈ F a, W a)) ≤
      (1 + v) ^ (2 * Fintype.card ι) * (∑ a, W a) := by
  classical
  let m := 2 * Fintype.card ι
  let S : α → ℕ := fun a =>
    ∑ k ∈ Finset.range (min (d a) m + 1), m.choose k
  have hlocal (a : α) :
      v ^ (d a) * (∑ t ∈ F a, W a) ≤ (1 + v) ^ m * W a := by
    have hcard : (F a).card ≤ S a := by
      dsimp [S, m]
      exact two_stream_affine_residual_bound_cutoff (d a) (hdim a)
        (vfun a) (cfun a) (F a) (hF a)
    have hsum : (∑ t ∈ F a, W a) ≤ (S a : ℝ) * W a := by
      rw [show (∑ t ∈ F a, W a) = ((F a).card : ℝ) * W a by simp]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hW a)
    have hbin := weighted_binomial_partial_sum_le (m := m) (d := d a)
      (v := v) hv0 hv1
    calc
      _ ≤ v ^ (d a) * ((S a : ℝ) * W a) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hv0 _)
      _ = (v ^ (d a) * (S a : ℝ)) * W a := by ring
      _ ≤ (1 + v) ^ m * W a :=
        mul_le_mul_of_nonneg_right (by simpa [S, m] using hbin) (hW a)
  calc
    _ = ∑ a, v ^ (d a) * (∑ t ∈ F a, W a) := by rfl
    _ ≤ ∑ a, (1 + v) ^ m * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact hlocal a
    _ = (1 + v) ^ m * (∑ a, W a) := by rw [← Finset.mul_sum]
    _ = _ := by simp [m]

/-- Concrete varying-dimension form for assignment-specific affine variables. For assignment
`a`, the parameter space is exactly `Fin (d a) → ℝ`, so the sign-pattern dimension is `d a`;
no common ambient space or extra dimension-cap hypothesis is needed. -/
theorem affine_weighted_residual_family_bound_fin
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (d : α → ℕ)
    (vfun : ∀ a, Fin 2 × ι → (Fin (d a) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ a, Fin 2 × ι → ℝ)
    (F : α → Finset (Finset ι))
    (hF : ∀ a t, t ∈ F a → ∃ x : Fin (d a) → ℝ, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < vfun a (s, i) x + cfun a (s, i)
      else vfun a (s, i) x + cfun a (s, i) < 0)
    (W : α → ℝ) (hW : ∀ a, 0 ≤ W a) (v : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ a, v ^ (d a) * (∑ t ∈ F a, W a)) ≤
      (1 + v) ^ (2 * Fintype.card ι) * (∑ a, W a) := by
  classical
  let m := 2 * Fintype.card ι
  let S : α → ℕ := fun a =>
    ∑ k ∈ Finset.range (min (d a) m + 1), m.choose k
  have hlocal (a : α) :
      v ^ (d a) * (∑ t ∈ F a, W a) ≤ (1 + v) ^ m * W a := by
    have hdim : Module.finrank ℝ (Fin (d a) → ℝ) ≤ d a := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp
    have hcard : (F a).card ≤ S a := by
      dsimp [S, m]
      exact two_stream_affine_residual_bound_cutoff (d a) hdim
        (vfun a) (cfun a) (F a) (hF a)
    have hsum : (∑ t ∈ F a, W a) ≤ (S a : ℝ) * W a := by
      rw [show (∑ t ∈ F a, W a) = ((F a).card : ℝ) * W a by simp]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hW a)
    have hbin := weighted_binomial_partial_sum_le (m := m) (d := d a)
      (v := v) hv0 hv1
    calc
      _ ≤ v ^ (d a) * ((S a : ℝ) * W a) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hv0 _)
      _ = (v ^ (d a) * (S a : ℝ)) * W a := by ring
      _ ≤ (1 + v) ^ m * W a :=
        mul_le_mul_of_nonneg_right (by simpa [S, m] using hbin) (hW a)
  calc
    _ = ∑ a, v ^ (d a) * (∑ t ∈ F a, W a) := by rfl
    _ ≤ ∑ a, (1 + v) ^ m * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact hlocal a
    _ = (1 + v) ^ m * (∑ a, W a) := by rw [← Finset.mul_sum]
    _ = _ := by simp [m]

/-- Focal-set weighted counterpart of `affine_weighted_residual_family_bound_fin`.
Residuals are assumed contained in `Y`, so the binomial count and geometric factor use
exactly `2 * Y.card` tests rather than all ground-set labels. -/
theorem affine_weighted_residual_family_bound_fin_on
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (d : α → ℕ)
    (vfun : ∀ a, Fin 2 × ι → (Fin (d a) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ a, Fin 2 × ι → ℝ)
    (F : α → Finset (Finset ι))
    (hRY : ∀ a R, R ∈ F a → ∀ i ∈ R, i ∈ Y)
    (hF : ∀ a t, t ∈ F a → ∃ x : Fin (d a) → ℝ, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ t then 0 < vfun a (s, i) x + cfun a (s, i)
      else vfun a (s, i) x + cfun a (s, i) < 0)
    (W : α → ℝ) (hW : ∀ a, 0 ≤ W a) (v : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ a, v ^ (d a) * (∑ t ∈ F a, W a)) ≤
      (1 + v) ^ (2 * Y.card) * (∑ a, W a) := by
  classical
  let m := 2 * Y.card
  let S : α → ℕ := fun a =>
    ∑ k ∈ Finset.range (min (d a) m + 1), m.choose k
  have hlocal (a : α) :
      v ^ (d a) * (∑ t ∈ F a, W a) ≤ (1 + v) ^ m * W a := by
    have hdim : Module.finrank ℝ (Fin (d a) → ℝ) ≤ d a := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp
    have hcard : (F a).card ≤ S a := by
      dsimp [S, m]
      exact two_stream_affine_residual_bound_on Y (d a) hdim
        (vfun a) (cfun a) (F a) (hRY a) (hF a)
    have hsum : (∑ t ∈ F a, W a) ≤ (S a : ℝ) * W a := by
      rw [show (∑ t ∈ F a, W a) = ((F a).card : ℝ) * W a by simp]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hW a)
    have hbin := weighted_binomial_partial_sum_le (m := m) (d := d a)
      (v := v) hv0 hv1
    calc
      _ ≤ v ^ (d a) * ((S a : ℝ) * W a) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hv0 _)
      _ = (v ^ (d a) * (S a : ℝ)) * W a := by ring
      _ ≤ (1 + v) ^ m * W a :=
        mul_le_mul_of_nonneg_right (by simpa [S, m] using hbin) (hW a)
  calc
    _ = ∑ a, v ^ (d a) * (∑ t ∈ F a, W a) := by rfl
    _ ≤ ∑ a, (1 + v) ^ m * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact hlocal a
    _ = (1 + v) ^ m * (∑ a, W a) := by rw [← Finset.mul_sum]
    _ = _ := by simp [m]

/-- Focal-set weighted count when each residual is the intersection of the two streams'
positive affine sets, rather than requiring both streams to be negative outside it. -/
theorem affine_weighted_intersection_residual_family_bound_fin_on
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (d : α → ℕ)
    (vfun : ∀ a, Fin 2 × ι → (Fin (d a) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ a, Fin 2 × ι → ℝ)
    (F : α → Finset (Finset ι))
    (hRY : ∀ a R, R ∈ F a → ∀ i ∈ R, i ∈ Y)
    (hF : ∀ a R, R ∈ F a → ∃ x : Fin (d a) → ℝ,
      (∀ s i, vfun a (s, i) x + cfun a (s, i) ≠ 0) ∧
      ∀ i, i ∈ R ↔
        (0 < vfun a (0, i) x + cfun a (0, i) ∧
         0 < vfun a (1, i) x + cfun a (1, i)))
    (W : α → ℝ) (hW : ∀ a, 0 ≤ W a) (v : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ a, v ^ (d a) * (∑ R ∈ F a, W a)) ≤
      (1 + v) ^ (2 * Y.card) * (∑ a, W a) := by
  classical
  let m := 2 * Y.card
  let S : α → ℕ := fun a =>
    ∑ k ∈ Finset.range (min (d a) m + 1), m.choose k
  have hlocal (a : α) :
      v ^ (d a) * (∑ R ∈ F a, W a) ≤ (1 + v) ^ m * W a := by
    have hdim : Module.finrank ℝ (Fin (d a) → ℝ) ≤ d a := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp
    have hcard : (F a).card ≤ S a := by
      dsimp [S, m]
      exact two_stream_affine_intersection_residual_bound_on Y (d a) hdim
        (vfun a) (cfun a) (F a) (hRY a) (hF a)
    have hsum : (∑ R ∈ F a, W a) ≤ (S a : ℝ) * W a := by
      rw [show (∑ R ∈ F a, W a) = ((F a).card : ℝ) * W a by simp]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hW a)
    have hbin := weighted_binomial_partial_sum_le (m := m) (d := d a)
      (v := v) hv0 hv1
    calc
      _ ≤ v ^ (d a) * ((S a : ℝ) * W a) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hv0 _)
      _ = (v ^ (d a) * (S a : ℝ)) * W a := by ring
      _ ≤ (1 + v) ^ m * W a :=
        mul_le_mul_of_nonneg_right (by simpa [S, m] using hbin) (hW a)
  calc
    _ = ∑ a, v ^ (d a) * (∑ R ∈ F a, W a) := by rfl
    _ ≤ ∑ a, (1 + v) ^ m * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact hlocal a
    _ = (1 + v) ^ m * (∑ a, W a) := by rw [← Finset.mul_sum]
    _ = _ := by simp [m]

end TightCorner


