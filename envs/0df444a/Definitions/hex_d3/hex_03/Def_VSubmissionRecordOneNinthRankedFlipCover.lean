-- Prove2me | Definitions.hex_d3.hex_03.Def_VSubmissionRecordOneNinthRankedFlipCover
-- name    : VSubmissionRecordOneNinthRankedFlipCover
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:54:28.75834+00:00
-- url     : https://prove2.me/theorems/d3030e8a-70ed-51d5-988b-a93d03121b93
-- title:
--   Van der Waerden module Submission.Record.OneNinthRankedFlipCover
-- statement:
--   Module `Submission.Record.OneNinthRankedFlipCover` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_f4.hex_68.Def_VSubmissionRecordFlipCover
import Definitions.hex_a9.hex_f9.Def_VSubmissionRecordDigitRank
import Definitions.hex_c6.hex_66.Def_VSubmissionRecordOneNinthOuterChoice
import Definitions.hex_dd.hex_6e.Def_VSubmissionRecordOneNinthCarry
import Definitions.hex_17.hex_70.Def_VSubmissionRecordAffineFloorCounting
import Definitions.hex_c1.hex_79.Def_VSubmissionRecordGlobalKeySpace
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Rank-adaptive specialization of the finite rich-signature split.

This is the finite-probability endpoint of the one-ninth digit-rank argument:
a realized carry space supplies `V`, while the collision geometry must still
show that its collision positions meet the hypotheses below. -/
namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open DigitRank

/-- Residue-collision membership is invariant under equal keys when equal-key
positions have equal residues modulo the descriptor gap. -/
theorem oneNinth_residueCollisionPositions_stable
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k h : ℕ}
    (key : Fin k → Key) (hres : ∀ i j, key i = key j → i.val % h = j.val % h)
    {i j : Fin k} (hkey : key i = key j) :
    (i ∈ residueCollisionPositions (h := h) key ↔
      j ∈ residueCollisionPositions (h := h) key) := by
  unfold residueCollisionPositions
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hres i j hkey]

/-- A scalar constant on each residue class of a stable position set can be
encoded by one parameter per residue. Canonical positions below `h` provide
the values, while stability transfers them to any other selected position. -/
theorem oneNinth_exists_residue_parameter
    {k h : ℕ} (hpos : 0 < h) (hh : h ≤ k) (J : Finset (Fin k))
    (hstable : ∀ i j, i.val % h = j.val % h → (i ∈ J ↔ j ∈ J))
    (f : Fin k → ℝ)
    (hconstant : ∀ i j, i ∈ J → j ∈ J →
      i.val % h = j.val % h → f i = f j) :
    ∃ eta : Fin h → ℝ, ∀ j ∈ J,
      f j = eta ⟨j.val % h, Nat.mod_lt _ hpos⟩ := by
  classical
  let canonical (c : Fin h) : Fin k := ⟨c.val, lt_of_lt_of_le c.isLt hh⟩
  let eta : Fin h → ℝ := fun c =>
    if hc : canonical c ∈ J then f (canonical c) else 0
  refine ⟨eta, ?_⟩
  intro j hj
  have hmod : j.val % h = (canonical ⟨j.val % h, Nat.mod_lt _ hpos⟩).val % h := by
    simp [canonical]
  have hc : canonical ⟨j.val % h, Nat.mod_lt _ hpos⟩ ∈ J :=
    (hstable j _ hmod).mp hj
  simpa [eta, hc] using hconstant j _ hj hc hmod

/-- A finite-image certificate contained in the keys represented by `J` can
be represented by selected progression positions. If membership in `J` is
constant on equal-key fibers, all selected positions remain in `J`; this is
the key-to-position step for actual collision-class certificates. -/
theorem oneNinth_selected_finiteKeyImage_positions
    {Key : Type*} [DecidableEq Key] {k : ℕ}
    (key : Fin k → Key) (S : Finset (FiniteKeyImage key))
    (J : Finset (Fin k)) (hS : S ⊆ J.image (finiteKeyOf key))
    (hstable : ∀ i j, key i = key j → (i ∈ J ↔ j ∈ J)) :
    let T := Finset.univ.filter fun i : Fin k => finiteKeyOf key i ∈ S
    (∀ i ∈ T, i ∈ J) ∧ S.image Subtype.val = T.image key := by
  classical
  dsimp only
  constructor
  · intro i hi
    have hmem : finiteKeyOf key i ∈ S := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (hS hmem)
    have hji' : key j = key i := congrArg Subtype.val hji
    exact (hstable j i hji').mp hj
  · ext a
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨ξ, hξ, rfl⟩
      obtain ⟨j, -, hkey⟩ := Finset.mem_image.mp ξ.property
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hkey⟩
      have hξ' : finiteKeyOf key j = ξ := Subtype.ext hkey
      rw [hξ']
      exact hξ
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨i, hi, hka⟩
      apply Finset.mem_image.mpr
      refine ⟨finiteKeyOf key i, (Finset.mem_filter.mp hi).2, ?_⟩
      exact hka

/-- A rich-flip certificate supported on keys from residue-collision
positions is literally the image of selected positions in those same classes.
The descriptor's equal-key residue invariant is the only stability input. -/
theorem oneNinth_actualCertificate_collisionPositions
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k h : ℕ}
    (rawKey : Fin k → Key)
    (σ : SparsePerturbation.Signature (FiniteKeyImage rawKey) k)
    (hkey : ∀ i, (σ i).2 = finiteKeyOf rawKey i)
    (hres : ∀ i j, rawKey i = rawKey j → i.val % h = j.val % h)
    (b : Bool) (S : Finset (FiniteKeyImage rawKey))
    (hS : S ⊆ collisionOppositeKeys σ b
      (collisionPositionKeys σ
        (residueCollisionPositions (h := h) rawKey))) :
    let J := residueCollisionPositions (h := h) rawKey
    let T := Finset.univ.filter fun i : Fin k => finiteKeyOf rawKey i ∈ S
    (∀ i ∈ T, i ∈ J) ∧ S.image Subtype.val = T.image rawKey := by
  classical
  dsimp only
  have hsubset : S ⊆ (residueCollisionPositions (h := h) rawKey).image
      (finiteKeyOf rawKey) := by
    intro ξ hξ
    have hξ' := hS hξ
    have hpos : ξ ∈ collisionPositionKeys σ
        (residueCollisionPositions (h := h) rawKey) :=
      (Finset.mem_filter.mp hξ').2
    rcases Finset.mem_image.mp hpos with ⟨j, hj, hji⟩
    apply Finset.mem_image.mpr
    refine ⟨j, hj, ?_⟩
    calc
      finiteKeyOf rawKey j = (σ j).2 := (hkey j).symm
      _ = ξ := hji
  have hstable : ∀ i j, rawKey i = rawKey j →
      (i ∈ residueCollisionPositions (h := h) rawKey ↔
       j ∈ residueCollisionPositions (h := h) rawKey) := by
    intro i j hij
    exact oneNinth_residueCollisionPositions_stable rawKey hres hij
  exact oneNinth_selected_finiteKeyImage_positions rawKey S
    (residueCollisionPositions (h := h) rawKey) hsubset hstable

/-- Any rational vector in the span of finitely indexed integer forms is a
rational linear combination of those forms. -/
theorem exists_coefficients_for_span_integer_forms
    {D m : ℕ} {V : Submodule ℚ (Fin D → ℚ)}
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {v : Fin D → ℚ} (hv : v ∈ V) :
    ∃ c : Fin m → ℚ, ∀ i, v i = ∑ r, c r * (forms r i : ℚ) := by
  have hmem : v ∈ Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) := by
    rw [hspan]
    exact hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  intro i
  have hi := congrFun hc i
  simpa [smul_eq_mul] using hi.symm

/-- A weighted evaluation by any vector in the coefficient span factors
through the finite vector of projection codes of the spanning forms. -/
theorem dotProduct_factors_through_span_projection_code
    {D m : ℕ} {V : Submodule ℚ (Fin D → ℚ)}
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {v x : Fin D → ℚ} (hv : v ∈ V) :
    ∃ c : Fin m → ℚ,
      (∑ i, v i * x i) = ∑ r, c r * ∑ i, (forms r i : ℚ) * x i := by
  obtain ⟨c, hc⟩ := exists_coefficients_for_span_integer_forms forms hspan hv
  refine ⟨c, ?_⟩
  calc
    ∑ i, v i * x i = ∑ i, (∑ r, c r * (forms r i : ℚ)) * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hc i]
    _ = ∑ i, ∑ r, c r * ((forms r i : ℚ) * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = ∑ r, ∑ i, c r * ((forms r i : ℚ) * x i) := Finset.sum_comm
    _ = ∑ r, c r * ∑ i, (forms r i : ℚ) * x i := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]

/-- The same span factorization holds when the evaluated vector is real-valued.
This lets digit-tail terms, which are real functions of a balanced digit word,
be encoded by the integer projection forms spanning the carry space. -/
theorem real_dotProduct_factors_through_span_projection_code
    {D m : ℕ} {V : Submodule ℚ (Fin D → ℚ)}
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {v : Fin D → ℚ} (hv : v ∈ V) (x : Fin D → ℝ) :
    ∃ c : Fin m → ℝ,
      (∑ i, (v i : ℝ) * x i) =
        ∑ r, c r * ∑ i, (forms r i : ℝ) * x i := by
  obtain ⟨c, hc⟩ := exists_coefficients_for_span_integer_forms forms hspan hv
  refine ⟨fun r => (c r : ℝ), ?_⟩
  calc
    ∑ i, (v i : ℝ) * x i =
        ∑ i, (∑ r, (c r : ℝ) * (forms r i : ℝ)) * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hcoeff := hc i
      have hcoeffR : (v i : ℝ) =
          ∑ r, (c r : ℝ) * (forms r i : ℝ) := by exact_mod_cast hcoeff
      rw [hcoeffR]
    _ = ∑ i, ∑ r, (c r : ℝ) * ((forms r i : ℝ) * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = ∑ r, ∑ i, (c r : ℝ) * ((forms r i : ℝ) * x i) := Finset.sum_comm
    _ = ∑ r, (c r : ℝ) * ∑ i, (forms r i : ℝ) * x i := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]

/-- The actual source-indexed two-digit tail is a weighted evaluation by the
carry vector. Consequently it factors through any integer projection code
spanning that carry space. This is the tail channel needed alongside the
shifted-carry digit channel in a ranked certificate. -/
theorem source_coord_tail_factors_through_projection_code
    {D m : ℕ} {V : Submodule ℚ (Fin D → ℚ)}
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {v : Fin D → ℚ} (hv : v ∈ V) (q : ℕ) (digits : ℕ → ℤ) :
    ∃ c : Fin m → ℝ,
      (∑ i : Fin D, (v i : ℝ) *
        (if i.val < 2 then 0 else
          DigitRank.coord (q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2))) =
      ∑ r, c r * ∑ i : Fin D, (forms r i : ℝ) *
        (if i.val < 2 then 0 else
          DigitRank.coord (q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2)) := by
  exact real_dotProduct_factors_through_span_projection_code forms hspan hv _

/-- For the span generated by actual integer carry differences, each return's
source-indexed digit tail factors through any spanning projection code. -/
theorem carry_generator_source_tail_factors_through_projection_code
    {D m h : ℕ} (delta : Fin h → Fin D → ℤ)
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) =
      Submodule.span ℚ
        (Set.range fun n : Fin h => fun i => (delta n i : ℚ)))
    (q : ℕ) (digits : ℕ → ℤ) :
    ∀ n : Fin h, ∃ c : Fin m → ℝ,
      (∑ i : Fin D, ((delta n i : ℚ) : ℝ) *
        (if i.val < 2 then 0 else
          DigitRank.coord (q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2))) =
      ∑ r, c r * ∑ i : Fin D, (forms r i : ℝ) *
        (if i.val < 2 then 0 else
          DigitRank.coord (q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2)) := by
  intro n
  apply source_coord_tail_factors_through_projection_code forms hspan
  exact Submodule.subset_span ⟨n, rfl⟩

/-- A family of bounded integer coefficient forms whose rational span is `V`
separates integer vectors lying in `V`: equality of every integer projection
forces equality of the vectors. -/
theorem integer_projection_code_injective_of_span
    {D m : ℕ} (V : Submodule ℚ (Fin D → ℚ))
    (forms : Fin m → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) = V)
    {x y : Fin D → ℤ}
    (hx : (fun i => (x i : ℚ)) ∈ V)
    (hy : (fun i => (y i : ℚ)) ∈ V)
    (hproj : ∀ r, (∑ i, forms r i * x i) = ∑ i, forms r i * y i) :
    x = y := by
  have hx' : (fun i => (x i : ℚ)) ∈ Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) := by
    rw [← hspan] at hx
    exact hx
  have hy' : (fun i => (y i : ℚ)) ∈ Submodule.span ℚ
      (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) := by
    rw [← hspan] at hy
    exact hy
  have hproj' : ∀ v ∈ Set.range (fun r : Fin m =>
      fun i => (forms r i : ℚ)),
      (∑ i, v i * (x i : ℚ)) = ∑ i, v i * (y i : ℚ) := by
    rintro v ⟨r, rfl⟩
    have hq := congrArg (fun z : ℤ => (z : ℚ)) (hproj r)
    push_cast at hq
    exact hq
  have hxy := DigitRank.innerProducts_determine_span
    (Set.range fun r : Fin m => fun i => (forms r i : ℚ)) hx' hy' hproj'
  funext i
  exact_mod_cast congrFun hxy i

/-- Given a rational carry space of digit rank `R`, a rich signature splits
into a certificate of the rank-adaptive size or the complementary number of
distinct flips. The theorem is conditional on the geometric collision-class
hypotheses; it does not assert that an arbitrary progression realizes `V`. -/
theorem oneNinth_ranked_rich_flip_split
    {D k : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ))
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionPositions : Finset (Fin k))
    (hmult : ∀ a, (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 2)
    (houtside : ∀ a, a ∉ collisionPositionKeys σ collisionPositions →
      (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 1)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (digitRank V : ℚ) / (D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ collisionPositions) ∧
      S.card = Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ))) ∨
    Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  dsimp
  have hR : digitRank V ≤ D := digitRank_upper_bounds V |>.2
  have hm := fixed_rich_rank_margin hD hR
  dsimp at hm
  rcases hm with ⟨_, hθ0, hθγ, _, _, _⟩
  let θq : ℚ := ((digitRank V : ℚ) / (D : ℚ) * (fcCq : ℚ) +
      (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - (digitRank V : ℚ) / (D : ℚ)) * (fcCq : ℚ)) /
      (2 * (fcBq : ℚ))
  have hθ0q : 0 ≤ θq := by simpa [θq] using le_of_lt hθ0
  have hθγq : θq ≤ (fcGq : ℚ) := by simpa [θq] using le_of_lt hθγ
  have hθ0r : 0 ≤ (θq : ℝ) := by exact_mod_cast hθ0q
  have hθγr : (θq : ℝ) ≤ ((fcGq : ℚ) : ℝ) := by exact_mod_cast hθγq
  have hθγr' : (θq : ℝ) ≤ (fcG : ℝ) := hθγr
  have hsplit := rich_flip_certificate_or_collision_class_keys_of_richness
    p hp hp1 σ b collisionPositions hmult houtside (fcG : ℝ)
    (θq : ℝ) hθ0r hθγr' hrich
  simpa [θq] using hsplit

/-- Every rich signature covered by the digit-rank split has a uniform
probability estimate: either the repeated-key certificate controls the event,
or the complementary distinct-flip set does. The weaker of the two exponents
is explicit and depends only on the carry-space digit rank. -/
theorem oneNinth_ranked_rich_flip_probability_le_min
    {D k : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ))
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionPositions : Finset (Fin k))
    (hmult : ∀ a, (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 2)
    (houtside : ∀ a, a ∉ collisionPositionKeys σ collisionPositions →
      (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 1)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (digitRank V : ℚ) / (D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤
      p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
        (Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ))) := by
  dsimp only
  let κ : ℚ := (digitRank V : ℚ) / (D : ℚ)
  let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
    (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
  have hsplit := oneNinth_ranked_rich_flip_split hD V p hp hp1 σ b
    collisionPositions hmult houtside hrich
  dsimp only [κ, θ] at hsplit ⊢
  rcases hsplit with ⟨S, hS, hcard, hprob⟩ | hflip
  · exact hprob.trans (pow_le_pow_of_le_one hp hp1 (Nat.min_le_left _ _))
  · calc
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (SparsePerturbation.targetEvent σ b) ≤
          p ^ (SparsePerturbation.oppositeKeys σ b).card :=
        SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b
      _ ≤ p ^ Nat.ceil (((fcG : ℝ) - (θ : ℚ)) * (k : ℝ)) :=
        pow_le_pow_of_le_one hp hp1 hflip
      _ ≤ p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
          (Nat.ceil (((fcG : ℝ) - (θ : ℚ)) * (k : ℝ))) :=
        pow_le_pow_of_le_one hp hp1 (Nat.min_le_right _ _)

/-- Apply the one-ninth digit-rank split when collision classes are not
provided in advance: equal encoded signature keys first give equal literal
(box, band) keys, and the gcd of equal-box return gaps supplies the residue
classes automatically. The missing input for actual rich progressions is now
isolated to constructing `V` and proving the two pointwise key hypotheses. -/
theorem oneNinth_ranked_rich_flip_split_of_box_return_gcd
    {D k : ℕ} (hD : 0 < D)
    (V : Submodule ℚ (Fin D → ℚ))
    {Key Box Band : Type*} [Fintype Key] [DecidableEq Key] [DecidableEq Box]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (rawKey : Fin k → Box × Band)
    (hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j)
    (hmult : ∀ a, (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 2)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (digitRank V : ℚ) / (D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b
        (collisionPositionKeys σ (residueCollisionPositions
          (h := Finset.univ.gcd (fun q : Fin k × Fin k =>
            if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
            then q.2.val - q.1.val else 0)) (fun j => (σ j).2))) ∧
      S.card = Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ))) ∨
    Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  let h := Finset.univ.gcd (fun q : Fin k × Fin k =>
    if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
    then q.2.val - q.1.val else 0)
  let collisionPositions := residueCollisionPositions (h := h) (fun j => (σ j).2)
  have hres : ∀ i j, (σ i).2 = (σ j).2 → i.val % h = j.val % h := by
    intro i j heq
    exact pair_key_gcd_residue rawKey i j (hraw i j heq)
  have hcomplete := residueCollisionPositions_complete h (fun j => (σ j).2) hres
  have houtside : ∀ a, a ∉ collisionPositionKeys σ collisionPositions →
      (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 1 := by
    intro a ha
    exact collisionPositionKeys_fiber_le_one_of_complete σ collisionPositions
      hcomplete ha
  simpa [collisionPositions, h] using
    oneNinth_ranked_rich_flip_split hD V p hp hp1 σ b collisionPositions
      hmult houtside hrich

/-- Probability endpoint of the generic box-return split. This keeps the
signature key type abstract, so it also applies directly to signatures over
the shared ambient key space used by the joint coloring argument. -/
theorem oneNinth_ranked_rich_flip_probability_le_min_of_box_return_gcd
    {D k : ℕ} (hD : 0 < D) (V : Submodule ℚ (Fin D → ℚ))
    {Key Box Band : Type*} [Fintype Key] [DecidableEq Key] [DecidableEq Box]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (rawKey : Fin k → Box × Band)
    (hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j)
    (hmult : ∀ a, (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 2)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (DigitRank.digitRank V : ℚ) / (D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤
      p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
        (Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ))) := by
  dsimp only
  let κ : ℚ := (DigitRank.digitRank V : ℚ) / (D : ℚ)
  let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
    (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
  have hsplit := oneNinth_ranked_rich_flip_split_of_box_return_gcd
    hD V p hp hp1 σ b rawKey hraw hmult hrich
  dsimp only [κ, θ] at hsplit ⊢
  rcases hsplit with ⟨S, hS, hcard, hprob⟩ | hflip
  · exact hprob.trans (pow_le_pow_of_le_one hp hp1 (Nat.min_le_left _ _))
  · calc
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (SparsePerturbation.targetEvent σ b) ≤
          p ^ (SparsePerturbation.oppositeKeys σ b).card :=
        SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b
      _ ≤ p ^ Nat.ceil (((fcG : ℝ) - (θ : ℚ)) * (k : ℝ)) :=
        pow_le_pow_of_le_one hp hp1 hflip
      _ ≤ p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
          (Nat.ceil (((fcG : ℝ) - (θ : ℚ)) * (k : ℝ))) :=
        pow_le_pow_of_le_one hp hp1 (Nat.min_le_right _ _)

/-- The rank-adaptive probability estimate applies to the literal global
signature of a progression, not only to its local finite-key encoding. This
preserves the Bernoulli space shared by all progressions. -/
theorem oneNinth_global_actual_ranked_rich_flip_probability_le_min
    {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (V : Submodule ℚ (Fin s.D → ℚ))
    (σ : SparsePerturbation.Signature
      (GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)) k)
    (hkey : ∀ i, (σ i).2 = globalKeyOf
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)
      (a + (i.val : CyclicGroup s.q s.D) * d))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (DigitRank.digitRank V : ℚ) / (s.D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤
      p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
        (Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ))) := by
  let g : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun i => a + (i.val : CyclicGroup s.q s.D) * d
  let rawKey : Fin k → (Fin s.D → s.mesh.Label) × ℤ := fun i => g (point i)
  have hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j := by
    intro i j heq
    have hglobal : globalKeyOf g (point i) = globalKeyOf g (point j) := by
      calc
        globalKeyOf g (point i) = (σ i).2 := (hkey i).symm
        _ = (σ j).2 := heq
        _ = globalKeyOf g (point j) := hkey j
    exact congrArg Subtype.val hglobal
  have hmult : ∀ key : GlobalKeySpace g,
      (Finset.univ.filter fun i : Fin k => (σ i).2 = key).card ≤ 2 := by
    intro key
    have hfilter : (Finset.univ.filter fun i : Fin k => (σ i).2 = key) =
        (Finset.univ.filter fun i : Fin k => globalKeyOf g (point i) = key) := by
      ext i
      simp [hkey, g, point]
    rw [hfilter, globalKeyWord_fiber_card_eq]
    exact s.runCode_dilation_key_fiber_card_le_two hscale a d hd key.val
  have hDpos : 0 < s.D := by
    rw [s.hD]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _)
  simpa [DigitRank.digitRank] using
    oneNinth_ranked_rich_flip_probability_le_min_of_box_return_gcd
      hDpos V p hp hp1 σ b rawKey hraw hmult hrich

/-- Present the global rich-flip tail as a function only of the integer rank
index. This is the interface needed by a rank-bucket union bound: once a
realized carry witness identifies `DigitRank.digitRank V` with the bucket
index, no V-dependent expression remains in the event budget. -/
theorem oneNinth_global_actual_ranked_rich_flip_probability_le_rank
    {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (V : Submodule ℚ (Fin s.D → ℚ)) (rho : ℕ)
    (hV : DigitRank.digitRank V = rho)
    (σ : SparsePerturbation.Signature
      (GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)) k)
    (hkey : ∀ i, (σ i).2 = globalKeyOf
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)
      (a + (i.val : CyclicGroup s.q s.D) * d))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (rho : ℚ) / (s.D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤
      p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
        (Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ))) := by
  let κ : ℚ := (rho : ℚ) / (s.D : ℚ)
  let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
    (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
  simpa [κ, θ, hV] using
    oneNinth_global_actual_ranked_rich_flip_probability_le_min
      s hscale a d hd V σ hkey p hp hp1 b hrich

/-- For an actual one-ninth source-dilation progression, its encoded
perturbation keys have the required multiplicity-two bound, and equality of
encoded keys reflects equality of the underlying geometric keys. Thus the
ranked rich-signature split is available once the carry subspace and richness
hypothesis are supplied. -/
theorem oneNinth_actual_ranked_rich_flip_split_of_box_return_gcd
    {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (σ : SparsePerturbation.Signature
      (FiniteKeyImage (fun i : Fin k => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) (a + (i.val : CyclicGroup s.q s.D) * d))) k)
    (hkey : ∀ i, (σ i).2 = finiteKeyOf (fun i : Fin k =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (a + (i.val : CyclicGroup s.q s.D) * d)) i)
    (V : Submodule ℚ (Fin s.D → ℚ))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let rawKey : Fin k → (Fin s.D → s.mesh.Label) × ℤ := fun i =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (a + (i.val : CyclicGroup s.q s.D) * d)
    let κ : ℚ := (DigitRank.digitRank V : ℚ) / (s.D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    (∃ S : Finset (FiniteKeyImage rawKey),
      S ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ
        (residueCollisionPositions (h := Finset.univ.gcd (fun q : Fin k × Fin k =>
          if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
          then q.2.val - q.1.val else 0)) (fun j => (σ j).2))) ∧
      S.card = Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ))) ∨
    Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  let rawKey : Fin k → (Fin s.D → s.mesh.Label) × ℤ := fun i =>
    perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      (a + (i.val : CyclicGroup s.q s.D) * d)
  have hmult : ∀ key : FiniteKeyImage rawKey,
      (Finset.univ.filter fun i : Fin k => (σ i).2 = key).card ≤ 2 := by
    intro key
    have hfilter : (Finset.univ.filter fun i : Fin k => (σ i).2 = key) =
        (Finset.univ.filter fun i : Fin k => finiteKeyOf rawKey i = key) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hkey i]
    rw [hfilter, finiteKeyOf_fiber_card_eq]
    exact s.runCode_dilation_key_fiber_card_le_two hscale a d hd key.val
  have hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j := by
    intro i j heq
    calc
      rawKey i = (finiteKeyOf rawKey i).val := rfl
      _ = ((σ i).2).val := congrArg Subtype.val (hkey i).symm
      _ = ((σ j).2).val := congrArg Subtype.val heq
      _ = rawKey j := congrArg Subtype.val (hkey j)
  have hDpos : 0 < s.D := by
    rw [s.hD]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _)
  exact oneNinth_ranked_rich_flip_split_of_box_return_gcd
    hDpos V p hp hp1 σ b rawKey hraw hmult hrich

/-- The actual geometric progression split yields a rank-dependent probability
bound without retaining the certificate-versus-fallback disjunction. -/
theorem oneNinth_actual_ranked_rich_flip_probability_le_min_of_box_return_gcd
    {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (σ : SparsePerturbation.Signature
      (FiniteKeyImage (fun i : Fin k => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) (a + (i.val : CyclicGroup s.q s.D) * d))) k)
    (hkey : ∀ i, (σ i).2 = finiteKeyOf (fun i : Fin k =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (a + (i.val : CyclicGroup s.q s.D) * d)) i)
    (V : Submodule ℚ (Fin s.D → ℚ))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    let κ : ℚ := (DigitRank.digitRank V : ℚ) / (s.D : ℚ)
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤
      p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
        (Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ))) := by
  dsimp only
  let κ : ℚ := (DigitRank.digitRank V : ℚ) / (s.D : ℚ)
  let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
    (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
  have hsplit := oneNinth_actual_ranked_rich_flip_split_of_box_return_gcd
    s hscale a d hd σ hkey V p hp hp1 b hrich
  dsimp only [κ, θ] at hsplit ⊢
  rcases hsplit with ⟨S, hS, hcard, hprob⟩ | hflip
  · exact hprob.trans (pow_le_pow_of_le_one hp hp1 (Nat.min_le_left _ _))
  · calc
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (SparsePerturbation.targetEvent σ b) ≤
          p ^ (SparsePerturbation.oppositeKeys σ b).card :=
        SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b
      _ ≤ p ^ Nat.ceil (((fcG : ℝ) - (θ : ℚ)) * (k : ℝ)) :=
        pow_le_pow_of_le_one hp hp1 hflip
      _ ≤ p ^ min (Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)))
          (Nat.ceil (((fcG : ℝ) - (θ : ℚ)) * (k : ℝ))) :=
        pow_le_pow_of_le_one hp hp1 (Nat.min_le_right _ _)

/-- A heavy-return witness supplies a bounded integer lift of every vector
in a basis selected from its shifted carry-difference span. This isolates the
bounded-basis input needed before applying the projection-code count. -/
theorem oneNinth_actual_heavyReturn_has_bounded_digit_basis
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      ∃ T : Finset (Fin s.D → ℚ),
        T.card = DigitRank.digitRank (Submodule.span ℚ
          (Set.range fun n : Fin h => fun i : Fin s.D =>
            (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)))) ∧
        Submodule.span ℚ (T : Set (Fin s.D → ℚ)) =
          DigitRank.shiftedCarrySpace (Submodule.span ℚ
            (Set.range fun n : Fin h => fun i : Fin s.D =>
              (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)))) ∧
        ∀ u ∈ T, ∃ z : Fin s.D → ℤ,
          (∀ i, (z i : ℚ) = u i) ∧ ∀ i, |z i| ≤ (h : ℤ) := by
  obtain ⟨m, hbound, _⟩ :=
    OneNinthOuterChoice.actual_return_carry_difference_digitRank_count s
      (by omega : 2 * (k / 2) ≤ k)
      (by have hk := s.k_lower; omega : 3 ≤ k) R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  have hdelta : ∀ n i, |delta n i| ≤ (h : ℤ) := by
    intro n i
    rw [abs_le]
    exact hbound n i
  obtain ⟨T, hcard, hspan, hbasis⟩ :=
    DigitRank.exists_bounded_shifted_collision_basis delta hdelta
  refine ⟨m, hbound, T, ?_, ?_, ?_⟩
  · simpa [DigitRank.digitRank, delta] using hcard
  · simpa [delta] using hspan
  · simpa [delta] using hbasis

/-- The bounded basis supplied by an actual heavy return also gives the
source's start-digit certificate count: the joint projection codes of all
balanced base-q digit words have exponent exactly the actual digit rank. -/
theorem oneNinth_actual_heavyReturn_bounded_digit_basis_code
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ T : Finset (Fin s.D → ℚ),
        T.card = DigitRank.digitRank V ∧
        Submodule.span ℚ (T : Set (Fin s.D → ℚ)) =
          DigitRank.shiftedCarrySpace V ∧
        ∃ forms : Fin (Fintype.card {u : Fin s.D → ℚ // u ∈ T}) →
            Fin s.D → ℤ,
          (∀ r i, |forms r i| ≤ (h : ℤ)) ∧
          Set.ncard (Set.range (fun y : {y : Fin s.D → ℤ //
            ∀ i, |y i| ≤ (s.q / 2 : ℤ)} => fun r =>
              ∑ i, forms r i * y.1 i)) ≤
            (2 * s.D * h * (s.q / 2) + 1) ^ DigitRank.digitRank V := by
  obtain ⟨m, hbound, T, hcard, hspan, hbasis⟩ :=
    oneNinth_actual_heavyReturn_has_bounded_digit_basis s R
  refine ⟨m, hbound, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  refine ⟨T, ?_, ?_, ?_⟩
  · simpa [V, delta] using hcard
  · simpa [V, delta] using hspan
  · let I : Type := {u : Fin s.D → ℚ // u ∈ T}
    let formsI : I → Fin s.D → ℤ := fun u => Classical.choose (hbasis u.1 u.2)
    have hformsI : ∀ u i, |formsI u i| ≤ (h : ℤ) := by
      intro u i
      exact (Classical.choose_spec (hbasis u.1 u.2)).2 i
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let forms : Fin (Fintype.card I) → Fin s.D → ℤ := fun r => formsI (e.symm r)
    have hforms : ∀ r i, |forms r i| ≤ (h : ℤ) := by
      intro r i
      exact hformsI (e.symm r) i
    refine ⟨forms, hforms, ?_⟩
    have hcode := DigitRank.digit_projection_code_ncard_le
      (D := s.D) (h := h) (q := s.q / 2) (m := Fintype.card I) forms hforms
    simpa [forms, I, hcard] using hcode

/-- A local range-product cardinality lemma keeps this source-only check
independent of refreshed compiled dependencies. -/
theorem joint_range_ncard_le_mul_local {α β γ δ : Type*}
    [Finite α] [Finite β] (f : α → γ) (g : β → δ) :
    Set.ncard (Set.range fun p : α × β => (f p.1, g p.2)) ≤
      Set.ncard (Set.range f) * Set.ncard (Set.range g) := by
  have htarget : (Set.range f ×ˢ Set.range g).Finite :=
    (Set.finite_range f).prod (Set.finite_range g)
  calc
    _ ≤ (Set.range f ×ˢ Set.range g).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun z => z)
      · rintro ⟨u, v⟩ ⟨⟨a, b⟩, h⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · intro z hz z' hz' heq
        exact heq
    _ = _ := Set.ncard_prod

/-- Separate bounded integer output channels have a product box bound. -/
theorem joint_bounded_integer_range_ncard_le_local
    {α β : Type*} {m n A B : ℕ} [Finite α] [Finite β]
    (f : α → Fin m → ℤ) (g : β → Fin n → ℤ)
    (hf : ∀ a i, -(A : ℤ) ≤ f a i ∧ f a i ≤ A)
    (hg : ∀ b i, -(B : ℤ) ≤ g b i ∧ g b i ≤ B) :
    Set.ncard (Set.range fun p : α × β => (f p.1, g p.2)) ≤
      (2 * A + 1) ^ m * (2 * B + 1) ^ n := by
  have hF : Set.ncard (Set.range f) ≤ (2 * A + 1) ^ m := by
    apply ncard_le_boundedIntegerCode_of_injOn m A (Set.range f) id
    · intro x hx y hy heq
      exact heq
    · rintro _ ⟨a, rfl⟩ i
      exact hf a i
  have hG : Set.ncard (Set.range g) ≤ (2 * B + 1) ^ n := by
    apply ncard_le_boundedIntegerCode_of_injOn n B (Set.range g) id
    · intro x hx y hy heq
      exact heq
    · rintro _ ⟨b, rfl⟩ i
      exact hg b i
  calc
    _ ≤ Set.ncard (Set.range f) * Set.ncard (Set.range g) :=
      joint_range_ncard_le_mul_local f g
    _ ≤ (2 * A + 1) ^ m * (2 * B + 1) ^ n := Nat.mul_le_mul hF hG

/-- A local copy of the separate-basis product-code bound keeps this module
source-checkable without refreshing compiled `.olean` dependencies. -/
theorem joint_two_basis_projection_code_ncard_le
    {D h₁ h₂ q₁ q₂ m₁ m₂ : ℕ} {α β : Type*} [Finite α] [Finite β]
    (forms₁ : Fin m₁ → Fin D → ℤ)
    (hforms₁ : ∀ r i, |forms₁ r i| ≤ (h₁ : ℤ))
    (digits : α → Fin D → ℤ)
    (hdigits : ∀ a i, |digits a i| ≤ (q₁ : ℤ))
    (forms₂ : Fin m₂ → Fin D → ℤ)
    (hforms₂ : ∀ r i, |forms₂ r i| ≤ (h₂ : ℤ))
    (delta : β → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (q₂ : ℤ)) :
    Set.ncard (Set.range fun p : α × β =>
      ((fun r => ∑ i, forms₁ r i * digits p.1 i),
       fun r => ∑ i, forms₂ r i * delta p.2 i)) ≤
      (2 * D * h₁ * q₁ + 1) ^ m₁ * (2 * D * h₂ * q₂ + 1) ^ m₂ := by
  have hdigits' : ∀ a r,
      -(D * h₁ * q₁ : ℕ) ≤ (∑ i, forms₁ r i * digits a i) ∧
      (∑ i, forms₁ r i * digits a i) ≤ (D * h₁ * q₁ : ℕ) := by
    intro a r
    have hd := DigitRank.integer_dot_product_abs_le (forms₁ r) (digits a)
      (fun i => hforms₁ r i) (hdigits a)
    have hc : ((D * h₁ * q₁ : ℕ) : ℤ) = (D : ℤ) * h₁ * q₁ := by push_cast; ring
    have hd' : |∑ i, forms₁ r i * digits a i| ≤ ((D * h₁ * q₁ : ℕ) : ℤ) := by
      rw [hc]
      exact hd
    exact abs_le.mp hd'
  have hdelta' : ∀ a r,
      -(D * h₂ * q₂ : ℕ) ≤ (∑ i, forms₂ r i * delta a i) ∧
      (∑ i, forms₂ r i * delta a i) ≤ (D * h₂ * q₂ : ℕ) := by
    intro a r
    have hd := DigitRank.integer_dot_product_abs_le (forms₂ r) (delta a)
      (fun i => hforms₂ r i) (hdelta a)
    have hc : ((D * h₂ * q₂ : ℕ) : ℤ) = (D : ℤ) * h₂ * q₂ := by push_cast; ring
    have hd' : |∑ i, forms₂ r i * delta a i| ≤ ((D * h₂ * q₂ : ℕ) : ℤ) := by
      rw [hc]
      exact hd
    exact abs_le.mp hd'
  have hmain := joint_bounded_integer_range_ncard_le_local
    (fun a r => ∑ i, forms₁ r i * digits a i)
    (fun a r => ∑ i, forms₂ r i * delta a i) hdigits' hdelta'
  calc
    _ ≤ (2 * (D * h₁ * q₁) + 1) ^ m₁ * (2 * (D * h₂ * q₂) + 1) ^ m₂ := hmain
    _ = _ := by congr 1 <;> ring

/-- Choose a bounded generating basis from a finite integer-vector family. -/
theorem bounded_integer_span_basis_for_return {D n h : ℕ}
    (delta : Fin n → Fin D → ℤ)
    (hdelta : ∀ a i, |delta a i| ≤ (h : ℤ)) :
    ∃ T : Finset (Fin D → ℚ),
      T.card = Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun a : Fin n => fun i : Fin D => (delta a i : ℚ))) ∧
      Submodule.span ℚ (T : Set (Fin D → ℚ)) = Submodule.span ℚ
        (Set.range fun a : Fin n => fun i : Fin D => (delta a i : ℚ)) ∧
      ∀ u ∈ T, ∃ z : Fin D → ℤ,
        (∀ i, (z i : ℚ) = u i) ∧ ∀ i, |z i| ≤ (h : ℤ) := by
  let S : Set (Fin D → ℚ) := Set.range fun a : Fin n =>
    fun i : Fin D => (delta a i : ℚ)
  obtain ⟨T, hsub, hcard, hspan, _hli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ S
  refine ⟨T, ?_, ?_, ?_⟩
  · simpa [S] using hcard
  · simpa [S] using hspan
  · intro u hu
    have hmem : u ∈ S := hsub hu
    rcases hmem with ⟨a, ha⟩
    refine ⟨delta a, ?_, hdelta a⟩
    exact congrFun ha

/-- For an actual heavy return, independently selected bases of the shifted
carry space and the unshifted carry span jointly encode bounded start-digit
vectors and anchored carry differences. The two output exponents are exactly
the digit rank and the carry-space dimension, respectively. This is the
finite two-channel code before the affine-floor cells are counted. -/
theorem oneNinth_actual_heavyReturn_joint_two_basis_projection_code
    {k q₁ : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    {α : Type*} [Finite α]
    (digits : α → Fin s.D → ℤ)
    (hdigits : ∀ x i, |digits x i| ≤ (q₁ : ℤ)) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ m₁ m₂ : ℕ, ∃ forms₁ : Fin m₁ → Fin s.D → ℤ,
        ∃ forms₂ : Fin m₂ → Fin s.D → ℤ,
          m₁ = DigitRank.digitRank V ∧
          m₂ = Module.finrank ℚ V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₁ =>
            fun i => (forms₁ r i : ℚ)) = DigitRank.shiftedCarrySpace V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₂ =>
            fun i => (forms₂ r i : ℚ)) = V ∧
          (∀ r i, |forms₁ r i| ≤ (h : ℤ)) ∧
          (∀ r i, |forms₂ r i| ≤ (h : ℤ)) ∧
          Set.ncard (Set.range fun p : α × Fin h =>
            ((fun r => ∑ i, forms₁ r i * digits p.1 i),
             fun r => ∑ i, forms₂ r i * delta p.2 i)) ≤
            (2 * s.D * h * q₁ + 1) ^ m₁ *
              (2 * s.D * h * h + 1) ^ m₂ := by
  classical
  obtain ⟨m, hbound, T, hTcard, hTspan, hbasis₁⟩ :=
    oneNinth_actual_heavyReturn_has_bounded_digit_basis s R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  have hdelta : ∀ n i, |delta n i| ≤ (h : ℤ) := by
    intro n i
    rw [abs_le]
    exact hbound n i
  obtain ⟨T₂, hT₂card, hT₂span, hbasis₂⟩ :=
    bounded_integer_span_basis_for_return delta hdelta
  refine ⟨m, hbound, ?_⟩
  dsimp [delta, V]
  let I₁ : Type := {u : Fin s.D → ℚ // u ∈ T}
  let I₂ : Type := {u : Fin s.D → ℚ // u ∈ T₂}
  let basis₁ : I₁ → Fin s.D → ℤ := fun u => Classical.choose (hbasis₁ u.1 u.2)
  let basis₂ : I₂ → Fin s.D → ℤ := fun u => Classical.choose (hbasis₂ u.1 u.2)
  have hbound₁ : ∀ u i, |basis₁ u i| ≤ (h : ℤ) := by
    intro u i
    exact (Classical.choose_spec (hbasis₁ u.1 u.2)).2 i
  have hbound₂ : ∀ u i, |basis₂ u i| ≤ (h : ℤ) := by
    intro u i
    exact (Classical.choose_spec (hbasis₂ u.1 u.2)).2 i
  let e₁ : I₁ ≃ Fin (Fintype.card I₁) := Fintype.equivFin I₁
  let e₂ : I₂ ≃ Fin (Fintype.card I₂) := Fintype.equivFin I₂
  let forms₁ : Fin (Fintype.card I₁) → Fin s.D → ℤ := fun r => basis₁ (e₁.symm r)
  let forms₂ : Fin (Fintype.card I₂) → Fin s.D → ℤ := fun r => basis₂ (e₂.symm r)
  have hforms₁ : ∀ r i, |forms₁ r i| ≤ (h : ℤ) := by
    intro r i
    exact hbound₁ (e₁.symm r) i
  have hforms₂ : ∀ r i, |forms₂ r i| ≤ (h : ℤ) := by
    intro r i
    exact hbound₂ (e₂.symm r) i
  have hspan₁ : Submodule.span ℚ
      (Set.range fun r : Fin (Fintype.card I₁) =>
        fun i => (forms₁ r i : ℚ)) = DigitRank.shiftedCarrySpace V := by
    have hrange : Set.range (fun r : Fin (Fintype.card I₁) =>
        fun i => (forms₁ r i : ℚ)) = (T : Set (Fin s.D → ℚ)) := by
      ext u
      constructor
      · rintro ⟨r, rfl⟩
        let z := e₁.symm r
        have hz := Classical.choose_spec (hbasis₁ z.1 z.2)
        have heq : (fun i => (basis₁ z i : ℚ)) = z.1 := by
          funext i
          exact hz.1 i
        change (fun i => (basis₁ (e₁.symm r) i : ℚ)) ∈
          (T : Set (Fin s.D → ℚ))
        rw [heq]
        exact z.2
      · intro hu
        let z : I₁ := ⟨u, hu⟩
        refine ⟨e₁ z, ?_⟩
        funext i
        change (basis₁ (e₁.symm (e₁ z)) i : ℚ) = u i
        rw [e₁.symm_apply_apply]
        exact (Classical.choose_spec (hbasis₁ z.1 z.2)).1 i
    rw [hrange]
    simpa [V, delta] using hTspan
  have hspan₂ : Submodule.span ℚ
      (Set.range fun r : Fin (Fintype.card I₂) =>
        fun i => (forms₂ r i : ℚ)) = V := by
    have hrange : Set.range (fun r : Fin (Fintype.card I₂) =>
        fun i => (forms₂ r i : ℚ)) = (T₂ : Set (Fin s.D → ℚ)) := by
      ext u
      constructor
      · rintro ⟨r, rfl⟩
        let z := e₂.symm r
        have hz := Classical.choose_spec (hbasis₂ z.1 z.2)
        have heq : (fun i => (basis₂ z i : ℚ)) = z.1 := by
          funext i
          exact hz.1 i
        change (fun i => (basis₂ (e₂.symm r) i : ℚ)) ∈
          (T₂ : Set (Fin s.D → ℚ))
        rw [heq]
        exact z.2
      · intro hu
        let z : I₂ := ⟨u, hu⟩
        refine ⟨e₂ z, ?_⟩
        funext i
        change (basis₂ (e₂.symm (e₂ z)) i : ℚ) = u i
        rw [e₂.symm_apply_apply]
        exact (Classical.choose_spec (hbasis₂ z.1 z.2)).1 i
    rw [hrange]
    simpa [V, delta] using hT₂span
  have hcode := joint_two_basis_projection_code_ncard_le
    (D := s.D) (h₁ := h) (h₂ := h) (q₁ := q₁) (q₂ := h)
    forms₁ hforms₁ digits hdigits forms₂ hforms₂ delta hdelta
  refine ⟨Fintype.card I₁, Fintype.card I₂, forms₁, forms₂, ?_, ?_,
    hspan₁, hspan₂, hforms₁, hforms₂, ?_⟩
  · simp [I₁, hTcard]
  · simpa [I₂, V] using hT₂card
  · exact hcode

/-- Separate the base-q entropy from the polynomial coefficient range in
any joint projection-code bound. -/
theorem joint_projection_code_bound_split
    {D h q m₁ m₂ : ℕ} (hq : 1 ≤ q) :
    (2 * D * h * q + 1) ^ m₁ * (2 * D * h * h + 1) ^ m₂ ≤
      q ^ m₁ * (2 * D * h + 1) ^ m₁ * (2 * D * h * h + 1) ^ m₂ := by
  have hbase : 2 * D * h * q + 1 ≤ q * (2 * D * h + 1) := by
    nlinarith
  calc
    _ ≤ (q * (2 * D * h + 1)) ^ m₁ *
        (2 * D * h * h + 1) ^ m₂ := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase m₁)
    _ = q ^ m₁ * (2 * D * h + 1) ^ m₁ *
        (2 * D * h * h + 1) ^ m₂ := by
      rw [Nat.mul_pow]

/-- Under the natural scale bounds `D,h ≤ k`, the polynomial part of a
joint projection-code count is bounded by an explicit `k`-polynomial, while
the `q`-entropy remains confined to the first rank exponent. -/
theorem joint_projection_code_bound_le_scale_polynomial
    {D h q m₁ m₂ k : ℕ}
    (hD : D ≤ k) (hh : h ≤ k) (hk : 1 ≤ k) :
    q ^ m₁ * (2 * D * h + 1) ^ m₁ * (2 * D * h * h + 1) ^ m₂ ≤
      q ^ m₁ * (3 * k ^ 2) ^ m₁ * (3 * k ^ 3) ^ m₂ := by
  have hDh : D * h ≤ k * k :=
    Nat.mul_le_mul (n₁ := D) (m₁ := h) (n₂ := k) (m₂ := k) hD hh
  have hhh : h * h ≤ k * k :=
    Nat.mul_le_mul (n₁ := h) (m₁ := h) (n₂ := k) (m₂ := k) hh hh
  have hDhh : D * h * h ≤ k * k * k :=
    Nat.mul_le_mul (n₁ := D * h) (m₁ := h) (n₂ := k * k) (m₂ := k)
      hDh hh
  have hbase₁ : 2 * D * h + 1 ≤ 3 * k ^ 2 := by nlinarith
  have hbase₂ : 2 * D * h * h + 1 ≤ 3 * k ^ 3 := by nlinarith
  calc
    _ = q ^ m₁ * ((2 * D * h + 1) ^ m₁ *
        (2 * D * h * h + 1) ^ m₂) := by ring
    _ ≤ q ^ m₁ * ((3 * k ^ 2) ^ m₁ * (3 * k ^ 3) ^ m₂) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left hbase₁ m₁)
        (Nat.pow_le_pow_left hbase₂ m₂))
    _ = q ^ m₁ * (3 * k ^ 2) ^ m₁ * (3 * k ^ 3) ^ m₂ := by ring

/-- If both code dimensions are at most the ambient digit dimension, the
polynomial part of the projection budget is bounded uniformly by a single
ambient-dimensional factor. -/
theorem joint_projection_code_bound_le_ambient_polynomial
    {D k q m₁ m₂ : ℕ} (hm₁ : m₁ ≤ D) (hm₂ : m₂ ≤ D)
    (hk : 1 ≤ k) :
    q ^ m₁ * (3 * k ^ 2) ^ m₁ * (3 * k ^ 3) ^ m₂ ≤
      q ^ m₁ * (3 * k ^ 2) ^ D * (3 * k ^ 3) ^ D := by
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
  have hb₂ : 0 < 3 * k ^ 2 := by omega
  have hb₃ : 0 < 3 * k ^ 3 := by omega
  have hpow₁ := Nat.pow_le_pow_right hb₂ hm₁
  have hpow₂ := Nat.pow_le_pow_right hb₃ hm₂
  calc
    _ = q ^ m₁ * ((3 * k ^ 2) ^ m₁ * (3 * k ^ 3) ^ m₂) := by ring
    _ ≤ q ^ m₁ * ((3 * k ^ 2) ^ D * (3 * k ^ 3) ^ D) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow₁ hpow₂)
    _ = q ^ m₁ * (3 * k ^ 2) ^ D * (3 * k ^ 3) ^ D := by ring

/-- Specialize the joint two-basis code to the actual starting points of the
cyclic group. Their balanced base-q representative digits form the first
finite channel; this removes the arbitrary digit-family parameter from the
heavy-return projection count. -/
theorem oneNinth_actual_heavyReturn_group_projection_code
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ m₁ m₂ : ℕ, ∃ forms₁ : Fin m₁ → Fin s.D → ℤ,
        ∃ forms₂ : Fin m₂ → Fin s.D → ℤ,
          m₁ = DigitRank.digitRank V ∧ m₂ = Module.finrank ℚ V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₁ =>
            fun i => (forms₁ r i : ℚ)) = DigitRank.shiftedCarrySpace V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₂ =>
            fun i => (forms₂ r i : ℚ)) = V ∧
          (∀ r i, |forms₁ r i| ≤ (h : ℤ)) ∧
          (∀ r i, |forms₂ r i| ≤ (h : ℤ)) ∧
          Set.ncard (Set.range fun p : CyclicGroup s.q s.D × Fin h =>
            ((fun r => ∑ i, forms₁ r i *
                (Classical.choose (yRep_has_coord_expansion
                  (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
                  (by have hs := s.two_le; omega) s.q_odd p.1)) i.val),
             fun r => ∑ i, forms₂ r i * delta p.2 i)) ≤
            (2 * s.D * h * (s.q / 2) + 1) ^ m₁ *
              (2 * s.D * h * h + 1) ^ m₂ := by
  let digits : CyclicGroup s.q s.D → Fin s.D → ℤ := fun n i =>
    (Classical.choose (yRep_has_coord_expansion
      (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
      (by have hs := s.two_le; omega) s.q_odd n)) i.val
  have hdigits : ∀ n i, |digits n i| ≤ (s.q / 2 : ℤ) := by
    intro n i
    have hbound := (Classical.choose_spec (yRep_has_coord_expansion
      (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
      (by have hs := s.two_le; omega) s.q_odd n)).1 i.val
    exact abs_le.mpr hbound
  have hcode := oneNinth_actual_heavyReturn_joint_two_basis_projection_code
    (q₁ := s.q / 2) s R digits hdigits
  rcases hcode with ⟨m, hm⟩
  refine ⟨m, hm.1, ?_⟩
  simpa [digits] using hm.2

/-- Count the digit-form projections of differences between any two actual
cyclic representatives jointly with the anchored carry-correction channel.
The difference digits have coordinate bound `q`, while the carry correction
has bound `h`; the exponent of the start/endpoint channel is the digit rank. -/
theorem oneNinth_actual_heavyReturn_group_pair_projection_code
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ m₁ m₂ : ℕ, ∃ forms₁ : Fin m₁ → Fin s.D → ℤ,
        ∃ forms₂ : Fin m₂ → Fin s.D → ℤ,
          m₁ = DigitRank.digitRank V ∧ m₂ = Module.finrank ℚ V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₁ =>
            fun i => (forms₁ r i : ℚ)) = DigitRank.shiftedCarrySpace V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₂ =>
            fun i => (forms₂ r i : ℚ)) = V ∧
          LinearIndependent ℚ (fun r i => (forms₁ r i : ℚ)) ∧
          LinearIndependent ℚ (fun r i => (forms₂ r i : ℚ)) ∧
          (∃ J₁ : Finset (Fin s.D), J₁.card = m₁ ∧
            ∀ x y : Fin m₁ → ℚ,
              (∀ i ∈ J₁, ∑ r, x r * (forms₁ r i : ℚ) =
                ∑ r, y r * (forms₁ r i : ℚ)) → x = y) ∧
          (∃ J₂ : Finset (Fin s.D), J₂.card = m₂ ∧
            ∀ x y : Fin m₂ → ℚ,
              (∀ i ∈ J₂, ∑ r, x r * (forms₂ r i : ℚ) =
                ∑ r, y r * (forms₂ r i : ℚ)) → x = y) ∧
          (∀ r i, |forms₁ r i| ≤ (h : ℤ)) ∧
          (∀ r i, |forms₂ r i| ≤ (h : ℤ)) ∧
          Set.ncard (Set.range (fun p :
            (CyclicGroup s.q s.D × CyclicGroup s.q s.D) × Fin h =>
            ((fun r => ∑ i, forms₁ r i *
                ((Classical.choose (yRep_has_coord_expansion
                  (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
                  (by have hs := s.two_le; omega) s.q_odd p.1.1)) i.val -
                 (Classical.choose (yRep_has_coord_expansion
                  (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
                  (by have hs := s.two_le; omega) s.q_odd p.1.2)) i.val)),
             (fun r => ∑ i, forms₂ r i * delta p.2 i)))) ≤
            (s.q : ℕ) ^ m₁ * (2 * s.D * h + 1) ^ m₁ *
              (2 * s.D * h * h + 1) ^ m₂ := by
  let digits : CyclicGroup s.q s.D → Fin s.D → ℤ := fun n i =>
    (Classical.choose (yRep_has_coord_expansion
      (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
      (by have hs := s.two_le; omega) s.q_odd n)) i.val
  have hdigits : ∀ p : CyclicGroup s.q s.D × CyclicGroup s.q s.D, ∀ i,
      |digits p.1 i - digits p.2 i| ≤ (s.q : ℤ) := by
    intro p i
    have hleft := (Classical.choose_spec (yRep_has_coord_expansion
      (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
      (by have hs := s.two_le; omega) s.q_odd p.1)).1 i.val
    have hright := (Classical.choose_spec (yRep_has_coord_expansion
      (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
      (by have hs := s.two_le; omega) s.q_odd p.2)).1 i.val
    have hhalf : (2 * (s.q / 2 : ℕ) : ℤ) ≤ (s.q : ℤ) := by
      exact_mod_cast (Nat.mul_div_le s.q 2)
    rw [abs_le]
    constructor
    · calc
        -(s.q : ℤ) ≤ -(2 * (s.q / 2 : ℕ) : ℤ) := by omega
        _ ≤ digits p.1 i - digits p.2 i := by
          have hL := hleft.1
          have hR := hright.2
          change -(s.q / 2 : ℤ) ≤ digits p.1 i at hL
          change digits p.2 i ≤ (s.q / 2 : ℤ) at hR
          omega
    · calc
        digits p.1 i - digits p.2 i ≤ (2 * (s.q / 2 : ℕ) : ℤ) := by
          have hL := hleft.2
          have hR := hright.1
          change digits p.1 i ≤ (s.q / 2 : ℤ) at hL
          change -(s.q / 2 : ℤ) ≤ digits p.2 i at hR
          omega
        _ ≤ (s.q : ℤ) := hhalf
  let digitDifference : (CyclicGroup s.q s.D × CyclicGroup s.q s.D) →
      Fin s.D → ℤ := fun p i => digits p.1 i - digits p.2 i
  have hcode := oneNinth_actual_heavyReturn_joint_two_basis_projection_code
    (q₁ := s.q) s R digitDifference hdigits
  rcases hcode with ⟨m, hm⟩
  refine ⟨m, hm.1, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  rcases hm.2 with ⟨m₁, m₂, forms₁, forms₂, hm₁, hm₂,
    hspan₁, hspan₂, hforms₁, hforms₂, hcount⟩
  have hLI₁ : LinearIndependent ℚ (fun r i => (forms₁ r i : ℚ)) := by
    apply (linearIndependent_iff_card_eq_finrank_span).2
    simp only [Set.finrank]
    rw [hspan₁, hm₁]
    change Fintype.card (Fin (DigitRank.digitRank V)) = DigitRank.digitRank V
    exact Fintype.card_fin _
  have hLI₂ : LinearIndependent ℚ (fun r i => (forms₂ r i : ℚ)) := by
    apply (linearIndependent_iff_card_eq_finrank_span).2
    simp only [Set.finrank]
    rw [hspan₂, hm₂]
    exact Fintype.card_fin _
  have hpivot₁ := DigitRank.coordinate_pivot_injective
    (fun r i => (forms₁ r i : ℚ)) hLI₁
  have hpivot₂ := DigitRank.coordinate_pivot_injective
    (fun r i => (forms₂ r i : ℚ)) hLI₂
  refine ⟨m₁, m₂, forms₁, forms₂, hm₁, hm₂, hspan₁, hspan₂,
    hLI₁, hLI₂, hpivot₁, hpivot₂, hforms₁, hforms₂, ?_⟩
  have hcount' : Set.ncard (Set.range (fun p :
      (CyclicGroup s.q s.D × CyclicGroup s.q s.D) × Fin h =>
      ((fun r => ∑ i, forms₁ r i * digitDifference p.1 i),
       (fun r => ∑ i, forms₂ r i * delta p.2 i)))) ≤
      (2 * s.D * h * s.q + 1) ^ m₁ *
        (2 * s.D * h * h + 1) ^ m₂ := by
    simpa [digitDifference, digits] using hcount
  exact hcount'.trans (joint_projection_code_bound_split
    (D := s.D) (h := h) (q := s.q) (m₁ := m₁) (m₂ := m₂)
    (by have hs := s.two_le; omega))

/-- Every anchored carry vector on an actual heavy return is explicitly a
rational combination of the bounded integer forms used by the paired
projection code. This extracts the coefficients needed to substitute the
actual carry geometry into the generic rank-parameterized class-norm identity. -/
theorem oneNinth_actual_heavyReturn_carry_basis_coefficients
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ forms : Fin (Module.finrank ℚ V) → Fin s.D → ℤ,
        Submodule.span ℚ (Set.range fun r => fun i => (forms r i : ℚ)) = V ∧
        ∀ n, ∃ c : Fin (Module.finrank ℚ V) → ℚ, ∀ i,
          (delta n i : ℚ) = ∑ r, c r * (forms r i : ℚ) := by
  obtain ⟨m, hbound, m₁, m₂, forms₁, forms₂, _hm₁, hm₂,
      _hspan₁, hspan₂, _hLI₁, _hLI₂, _hpiv₁, _hpiv₂,
      _hforms₁, _hforms₂, _hcode⟩ :=
    oneNinth_actual_heavyReturn_group_pair_projection_code s R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  have hspan : Submodule.span ℚ (Set.range fun r : Fin m₂ =>
      fun i => (forms₂ r i : ℚ)) = V := by
    simpa [delta, V] using hspan₂
  subst m₂
  refine ⟨m, hbound, ?_⟩
  dsimp [delta, V]
  refine ⟨forms₂, hspan, ?_⟩
  intro n
  have hmem : (fun i => (delta n i : ℚ)) ∈ V :=
    Submodule.subset_span ⟨n, rfl⟩
  exact exists_coefficients_for_span_integer_forms forms₂ hspan hmem

/-- The actual progression-start cross term against every anchored carry
vector factors through the same bounded basis projections. This is the
base-point channel required by the rank-parameterized collision-class norm
formula, now specialized to the source representative at the return start. -/
theorem oneNinth_actual_heavyReturn_start_cross_term_projection
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ forms : Fin (Module.finrank ℚ V) → Fin s.D → ℤ,
        Submodule.span ℚ (Set.range fun r => fun i => (forms r i : ℚ)) = V ∧
        ∀ n, ∃ c : Fin (Module.finrank ℚ V) → ℝ,
          (∑ i, ((delta n i : ℤ) : ℝ) *
            yRep s.q s.D (oneNinthSourceDilation k) a i) =
          ∑ r, c r * ∑ i, (forms r i : ℝ) *
            yRep s.q s.D (oneNinthSourceDilation k) a i := by
  obtain ⟨m, hbound, forms, hspan, _hcoeff⟩ :=
    oneNinth_actual_heavyReturn_carry_basis_coefficients s R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  refine ⟨m, hbound, ?_⟩
  dsimp [delta, V]
  refine ⟨forms, hspan, ?_⟩
  intro n
  have hmem : (fun i => (delta n i : ℚ)) ∈ V :=
    Submodule.subset_span ⟨n, rfl⟩
  exact real_dotProduct_factors_through_span_projection_code forms hspan hmem
    (fun i => yRep s.q s.D (oneNinthSourceDilation k) a i)

/-- The actual start-point cross term is not merely somewhere in the span of
projection values: the same coefficient vector that expands an anchored
carry in the integer basis gives the corresponding dot-product expansion.
This packages the two channels needed by the rank-parameterized class norm. -/
theorem oneNinth_actual_heavyReturn_carry_expansion_with_start_projection
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ forms : Fin (Module.finrank ℚ V) → Fin s.D → ℤ,
        Submodule.span ℚ (Set.range fun r => fun i => (forms r i : ℚ)) = V ∧
        ∀ n, ∃ c : Fin (Module.finrank ℚ V) → ℝ,
          (∀ i, ((delta n i : ℤ) : ℝ) =
            ∑ r, c r * (forms r i : ℝ)) ∧
          (∑ i, ((delta n i : ℤ) : ℝ) *
            yRep s.q s.D (oneNinthSourceDilation k) a i) =
          ∑ r, c r * ∑ i, (forms r i : ℝ) *
            yRep s.q s.D (oneNinthSourceDilation k) a i := by
  obtain ⟨m, hbound, forms, hspan, hcoeff⟩ :=
    oneNinth_actual_heavyReturn_carry_basis_coefficients s R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  refine ⟨m, hbound, ?_⟩
  dsimp [delta, V]
  refine ⟨forms, hspan, ?_⟩
  intro n
  obtain ⟨c, hc⟩ := hcoeff n
  refine ⟨fun r => (c r : ℝ), ?_, ?_⟩
  · intro i
    have hi := hc i
    push_cast at hi ⊢
    exact_mod_cast hi
  · have hdelta : ∀ i,
        ((delta n i : ℤ) : ℝ) =
          ∑ r, (c r : ℝ) * (forms r i : ℝ) := by
      intro i
      have hi := hc i
      push_cast at hi ⊢
      exact_mod_cast hi
    calc
      _ = ∑ i, (∑ r, (c r : ℝ) * (forms r i : ℝ)) *
          yRep s.q s.D (oneNinthSourceDilation k) a i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hdelta i]
      _ = ∑ r, (c r : ℝ) * ∑ i, (forms r i : ℝ) *
          yRep s.q s.D (oneNinthSourceDilation k) a i := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring

/-- On the actual heavy return, the paired projection code has only the
rank-sized base-q entropy and an explicit polynomial-in-k remainder. -/
theorem oneNinth_actual_heavyReturn_group_pair_scale_count
    {k : ℕ} (s : OneNinthPrimeScale k) (hDk : s.D ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ m₁ m₂ : ℕ, ∃ forms₁ : Fin m₁ → Fin s.D → ℤ,
        ∃ forms₂ : Fin m₂ → Fin s.D → ℤ,
          m₁ = DigitRank.digitRank V ∧ m₂ = Module.finrank ℚ V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₁ =>
            fun i => (forms₁ r i : ℚ)) = DigitRank.shiftedCarrySpace V ∧
          Submodule.span ℚ (Set.range fun r : Fin m₂ =>
            fun i => (forms₂ r i : ℚ)) = V ∧
          Set.ncard (Set.range (fun p :
            (CyclicGroup s.q s.D × CyclicGroup s.q s.D) × Fin h =>
            ((fun r => ∑ i, forms₁ r i *
                ((Classical.choose (yRep_has_coord_expansion
                  (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
                  (by have hs := s.two_le; omega) s.q_odd p.1.1)) i.val -
                 (Classical.choose (yRep_has_coord_expansion
                  (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
                  (by have hs := s.two_le; omega) s.q_odd p.1.2)) i.val)),
             (fun r => ∑ i, forms₂ r i * delta p.2 i)))) ≤
            (s.q : ℕ) ^ min (2 * Module.finrank ℚ V) s.D *
              (3 * k ^ 2) ^ s.D * (3 * k ^ 3) ^ s.D := by
  obtain ⟨m, hbound, m₁, m₂, forms₁, forms₂, hm₁, hm₂,
      hspan₁, hspan₂, _hLI₁, _hLI₂, _hpiv₁, _hpiv₂,
      _hforms₁, _hforms₂, hcount⟩ :=
    oneNinth_actual_heavyReturn_group_pair_projection_code s R
  have hh : h ≤ k := by
    have hgap := R.gap_le
    omega
  refine ⟨m, hbound, ?_⟩
  dsimp
  refine ⟨m₁, m₂, forms₁, forms₂, hm₁, hm₂, hspan₁, hspan₂, ?_⟩
  have hscaled := hcount.trans (joint_projection_code_bound_le_scale_polynomial
    hDk hh (by have hs := s.k_lower; omega))
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D =>
      (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)))
  have hm₁D : m₁ ≤ s.D := by
    rw [hm₁]
    exact (DigitRank.digitRank_upper_bounds _).2
  have hm₂D : m₂ ≤ s.D := by
    rw [hm₂]
    calc
      Module.finrank ℚ V ≤ Module.finrank ℚ (Fin s.D → ℚ) := Submodule.finrank_le _
      _ = s.D := by simp
  have hpoly := joint_projection_code_bound_le_ambient_polynomial
    (D := s.D) (k := k) (q := s.q) hm₁D hm₂D
    (by have hs := s.k_lower; omega : 1 ≤ k)
  have hrank : m₁ ≤ min (2 * Module.finrank ℚ V) s.D := by
    rw [hm₁]
    exact (Nat.le_min).2 ⟨
      (DigitRank.digitRank_upper_bounds V).1,
      (DigitRank.digitRank_upper_bounds V).2⟩
  have hqpow : (s.q : ℕ) ^ m₁ ≤
      (s.q : ℕ) ^ min (2 * Module.finrank ℚ V) s.D :=
    Nat.pow_le_pow_right (by have hs := s.two_le; omega) hrank
  calc
    _ ≤ (s.q : ℕ) ^ m₁ * (3 * k ^ 2) ^ s.D * (3 * k ^ 3) ^ s.D :=
      hscaled.trans hpoly
    _ = (s.q : ℕ) ^ m₁ *
        ((3 * k ^ 2) ^ s.D * (3 * k ^ 3) ^ s.D) := by ring
    _ ≤ (s.q : ℕ) ^ min (2 * Module.finrank ℚ V) s.D *
        ((3 * k ^ 2) ^ s.D * (3 * k ^ 3) ^ s.D) :=
      Nat.mul_le_mul_right _ hqpow
    _ = (s.q : ℕ) ^ min (2 * Module.finrank ℚ V) s.D *
        (3 * k ^ 2) ^ s.D * (3 * k ^ 3) ^ s.D := by ring

/-- The exponent in the paired heavy-return projection code is at most
both twice the carry-space dimension and the ambient digit dimension. Thus
its base-`q` entropy is bounded by the `min (2ρ,D)` term in the rank-split
rich-event count; the remaining factors are polynomial in `k`. -/
theorem oneNinth_actual_heavyReturn_group_pair_rank_entropy
    {k : ℕ} (s : OneNinthPrimeScale k) (hDk : s.D ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ m₁ m₂ : ℕ, m₁ = DigitRank.digitRank V ∧
        m₂ = Module.finrank ℚ V ∧
        m₁ ≤ min (2 * Module.finrank ℚ V) s.D ∧
        (s.q : ℕ) ^ m₁ ≤ (s.q : ℕ) ^ min
          (2 * Module.finrank ℚ V) s.D := by
  obtain ⟨m, hbound, m₁, m₂, _forms₁, _forms₂, hm₁, hm₂,
      _hspan₁, _hspan₂, _hcount⟩ :=
    oneNinth_actual_heavyReturn_group_pair_scale_count s hDk R
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D =>
      (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)))
  have hrank : m₁ ≤ min (2 * Module.finrank ℚ V) s.D := by
    rw [hm₁]
    exact (Nat.le_min).2 ⟨
      (DigitRank.digitRank_upper_bounds V).1,
      (DigitRank.digitRank_upper_bounds V).2⟩
  refine ⟨m, hbound, ?_⟩
  dsimp [V]
  exact ⟨m₁, m₂, hm₁, hm₂, hrank,
    Nat.pow_le_pow_right (by have hs := s.two_le; omega) hrank⟩

/-- The actual first shifted carry differences admit an injective bounded
projection code of size controlled by their digit rank. This instantiates the
finite projection bound on the heavy-return basis rather than assuming an
abstract separating family. -/
theorem oneNinth_actual_heavyReturn_shifted_carry_projection_count
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      Set.ncard (Set.range (fun n => DigitRank.shiftOneInt s.D (delta n))) ≤
        (2 * s.D * h * h + 1) ^ DigitRank.digitRank V := by
  obtain ⟨m, hbound, T, hcard, hspan, hbasis⟩ :=
    oneNinth_actual_heavyReturn_has_bounded_digit_basis s R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  let I : Type := {u : Fin s.D → ℚ // u ∈ T}
  let forms : I → Fin s.D → ℤ := fun u => Classical.choose (hbasis u.1 u.2)
  have hforms : ∀ u i, |forms u i| ≤ (h : ℤ) := by
    intro u i
    exact (Classical.choose_spec (hbasis u.1 u.2)).2 i
  have hforms_span : ∀ v ∈ (T : Set (Fin s.D → ℚ)),
      ∃ u : I, (fun i => (forms u i : ℚ)) = v := by
    intro v hv
    let u : I := ⟨v, hv⟩
    refine ⟨u, ?_⟩
    funext i
    exact (Classical.choose_spec (hbasis v hv)).1 i
  have hdelta : ∀ n i,
      |DigitRank.shiftOneInt s.D (delta n) i| ≤ (h : ℤ) := by
    intro n i
    have hbase : ∀ j, |delta n j| ≤ (h : ℤ) := by
      intro j
      rw [abs_le]
      exact hbound n j
    exact DigitRank.shiftOneInt_abs_le (delta n) hbase i
  have hdelta_span : ∀ n,
      (fun i => (DigitRank.shiftOneInt s.D (delta n) i : ℚ)) ∈
        Submodule.span ℚ (T : Set (Fin s.D → ℚ)) := by
    intro n
    rw [hspan]
    have hmem : (fun i => (delta n i : ℚ)) ∈ V :=
      Submodule.subset_span ⟨n, rfl⟩
    have hshift : DigitRank.shiftOne s.D (fun i => (delta n i : ℚ)) ∈
        DigitRank.shiftedCarrySpace V := by
      apply Submodule.mem_sup_left
      exact ⟨fun i => (delta n i : ℚ), hmem, rfl⟩
    rw [DigitRank.shiftOne_cast_int] at hshift
    exact hshift
  have hcount := DigitRank.bounded_span_projection_code_ncard_le_of_fintype
    (T : Set (Fin s.D → ℚ)) forms hforms hforms_span
    (fun n => DigitRank.shiftOneInt s.D (delta n)) hdelta hdelta_span
  refine ⟨m, hbound, ?_⟩
  change Set.ncard (Set.range (fun n => DigitRank.shiftOneInt s.D (delta n))) ≤
    (2 * s.D * h * h + 1) ^ DigitRank.digitRank V
  simpa [I, V, DigitRank.digitRank, hcard] using hcount

/-- Restoring the initial carry coordinate costs a factor of at most `2h+1`.
Thus the full anchored carry-difference range inherits the rank-sensitive
projection estimate, up to the one lost shift coordinate. -/
theorem oneNinth_actual_heavyReturn_carry_difference_projection_count
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      Set.ncard (Set.range delta) ≤ (2 * h + 1) *
        (2 * s.D * h * h + 1) ^ DigitRank.digitRank V := by
  obtain ⟨m, hbound, hshift⟩ :=
    oneNinth_actual_heavyReturn_shifted_carry_projection_count s R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  have hD : 0 < s.D := by
    rw [s.hD]
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      have hk : 0 < k := by have := s.k_lower; omega
      exact_mod_cast hk
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _)
  have hdelta : ∀ n i, |delta n i| ≤ (h : ℤ) := by
    intro n i
    rw [abs_le]
    exact hbound n i
  have hendpoint := DigitRank.ncard_range_le_endpoint_mul_shift_range
    hD delta hdelta
  have hshift' : Set.ncard
      (Set.range fun n => DigitRank.shiftOneInt s.D (delta n)) ≤
      (2 * s.D * h * h + 1) ^ DigitRank.digitRank V := by
    simpa [delta, V] using hshift
  refine ⟨m, hbound, ?_⟩
  change Set.ncard (Set.range delta) ≤
    (2 * h + 1) * (2 * s.D * h * h + 1) ^ DigitRank.digitRank V
  calc
    Set.ncard (Set.range delta) ≤ (2 * h + 1) *
        Set.ncard (Set.range fun n => DigitRank.shiftOneInt s.D (delta n)) := hendpoint
    _ ≤ (2 * h + 1) * (2 * s.D * h * h + 1) ^ DigitRank.digitRank V :=
      Nat.mul_le_mul_left _ hshift'

/-- Both shifted digit-form coefficient vectors of an actual return carry
are jointly counted by the same digit rank. This is the paired integer
projection outcome bound needed for source-style start and step certificates. -/
theorem oneNinth_actual_heavyReturn_paired_shift_projection_count
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      Set.ncard (Set.range (fun n =>
        (DigitRank.shiftOneInt s.D (delta n), DigitRank.shiftTwoInt s.D (delta n)))) ≤
        (2 * h + 1) ^ (DigitRank.digitRank V + 1) := by
  obtain ⟨m, hbound, hcount⟩ :=
    OneNinthOuterChoice.actual_return_carry_difference_digitRank_count s
      (hMscale := by omega) (hk3 := by have hs := s.k_lower; omega) R
  refine ⟨m, hbound, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  let pair : (Fin s.D → ℤ) → (Fin s.D → ℤ) × (Fin s.D → ℤ) := fun z =>
    (DigitRank.shiftOneInt s.D z, DigitRank.shiftTwoInt s.D z)
  have himage : Set.range (fun n => pair (delta n)) =
      pair '' Set.range delta := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨delta n, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  change Set.ncard (Set.range (fun n => pair (delta n))) ≤
    (2 * h + 1) ^ (DigitRank.digitRank V + 1)
  rw [himage]
  calc
    _ ≤ Set.ncard (Set.range delta) :=
      Set.ncard_image_le (f := pair) (s := Set.range delta)
    _ ≤ (2 * h + 1) ^ (DigitRank.digitRank V + 1) := by
      simpa [delta, V] using hcount

/-- A concrete heavy-return witness supplies the digit-rank subspace used
by the rich split. The bounded anchored-carry difference count is retained
alongside the split so later certificate counting can pay for this rank. -/
theorem oneNinth_actual_ranked_rich_flip_split_of_heavyReturn
    {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0)
    (σ : SparsePerturbation.Signature
      (FiniteKeyImage (fun i : Fin k => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) (a + (i.val : CyclicGroup s.q s.D) * d))) k)
    (hkey : ∀ i, (σ i).2 = finiteKeyOf (fun i : Fin k =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (a + (i.val : CyclicGroup s.q s.D) * d)) i)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card)
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D =>
          ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ))
      Set.ncard (Set.range (fun n : Fin h => fun i : Fin s.D =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)) ≤
        (2 * h + 1) ^ (DigitRank.digitRank V + 1) ∧
      (let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D =>
          ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ))
       let κ : ℚ := (DigitRank.digitRank V : ℚ) / (s.D : ℚ)
       let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
         (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
       (∃ S : Finset (FiniteKeyImage (fun i : Fin k => perturbationKey s.mesh s.q s.D
          (oneNinthSourceDilation k) (a + (i.val : CyclicGroup s.q s.D) * d))),
         S ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ
           (residueCollisionPositions (h := Finset.univ.gcd (fun q : Fin k × Fin k =>
             if q.1.val ≤ q.2.val ∧
                (perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
                  (a + (q.1.val : CyclicGroup s.q s.D) * d)).1 =
                (perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
                  (a + (q.2.val : CyclicGroup s.q s.D) * d)).1
             then q.2.val - q.1.val else 0)) (fun z => (σ z).2))) ∧
         S.card = Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)) ∧
         FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
           (SparsePerturbation.targetEvent σ b) ≤
             p ^ Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ))) ∨
       Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ)) ≤
         (SparsePerturbation.oppositeKeys σ b).card) := by
  obtain ⟨m, hbound, hcount⟩ :=
    OneNinthOuterChoice.actual_return_carry_difference_digitRank_count s
      (by omega : 2 * (k / 2) ≤ k)
      (by have hk := s.k_lower; omega : 3 ≤ k) R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) :=
    Submodule.span ℚ (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  refine ⟨m, hbound, ?_, ?_⟩
  · simpa [V, delta] using hcount
  · simpa [V, delta] using
      oneNinth_actual_ranked_rich_flip_split_of_box_return_gcd s hscale a d hd σ hkey V
        p hp hp1 b hrich

/-- For an actual heavy-return divisor, the source collision classes are
residue classes modulo its gap. Their occupancy is bounded directly by the
finite residue-class argument, so the independent fourth-stage choices cost
at most `256^k`. This supplies the arithmetic class-budget component on an
actual return (the affine floor thresholds still need their own encoding). -/
theorem oneNinth_actual_heavyReturn_residue_choice_bound
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (S : Finset (Fin h)) :
    (∏ c ∈ S,
      (2 * (Finset.univ.filter fun i : Fin k => i.val % h = c.val).card *
        (2 * (k / h + 1) + 5) + 1)) ≤ 256 ^ k := by
  have hhk : h ≤ k := by
    have hh := R.gap_le
    omega
  exact product_residue_occupancy_choice_factors_le hhk S

/-- The coarse affine-band signature count applies to actual heavy-return
subprogressions. This packages the geometric affine lift into the existing
finite quadratic-floor count, so every actual key word in the finite family
is covered by an explicitly bounded family. It is a non-rank-sensitive
count; the stronger shared-certificate estimate remains open. -/
theorem oneNinth_actual_heavyReturn_keyWords_count
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    (hU : 0 < oneNinthSourceUniformCount s)
    (P : Finset (CyclicGroup s.q s.D × CyclicGroup s.q s.D))
    (hreturn : ∀ ad ∈ P, ∃ (a d : CyclicGroup s.q s.D)
      (beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label)
      (j h : ℕ),
      (ad.1 = a + j • d) ∧ (ad.2 = h • d) ∧
      IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    (P.image (fun ad (m : Fin k) =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (ad.1 + (m.val : CyclicGroup s.q s.D) * ad.2))).card ≤
      (16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) ^ s.D *
        (5 * (k * (s.D * s.q ^ 2) + 1) ^ 4) := by
  have hq : 0 < s.q := by have hs := s.two_le; omega
  have haff : ∀ ad ∈ P, ∃ A C : Vec s.D, ∀ m : Fin k,
      scaledYRep s.q s.D (oneNinthSourceDilation k)
        (ad.1 + (m.val : CyclicGroup s.q s.D) * ad.2) =
      fun i => A i + (m.val : ℝ) * C i := by
    intro ad had
    obtain ⟨a, d, beta, j, h, hstart, hstep, R⟩ := hreturn ad had
    obtain ⟨w, hw⟩ := OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
    refine ⟨(fun i => (s.q : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
        (a + j • d) i), (fun i => (s.q : ℝ) * w i), ?_⟩
    intro m
    have hpos : ad.1 + (m.val : CyclicGroup s.q s.D) * ad.2 =
        (a + j • d) + m.val • (h • d) := by
      rw [hstart, hstep]
      simp [nsmul_eq_mul]
    funext i
    rw [hpos]
    simp only [scaledYRep]
    rw [congrFun (hw m.val m.isLt) i]
    ring
  exact card_actualPerturbationKeyWords_le_sharp s.mesh hq P haff

/-- The carry-rank exponent used by the joint projection code has an explicit
uniform sandwich on every realized heavy return. The lower inequality allows
the one coordinate potentially lost by the first truncated shift; the upper
inequalities are the two-shift/ambient-dimension bounds. -/
theorem oneNinth_actual_heavyReturn_rank_sandwich
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D} {beta : FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      Module.finrank ℚ V ≤ DigitRank.digitRank V + 1 ∧
      DigitRank.digitRank V ≤ 2 * Module.finrank ℚ V ∧
      DigitRank.digitRank V ≤ s.D := by
  obtain ⟨m, hbound, _⟩ :=
    OneNinthOuterChoice.actual_return_carry_difference_digitRank_count s
      (by omega : 2 * (k / 2) ≤ k)
      (by have hs := s.k_lower; omega : 3 ≤ k) R
  refine ⟨m, hbound, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have hs := s.k_lower; omega)
  have hD : 0 < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkR _))
  have hlower := DigitRank.finrank_le_digitRank_add_one hD V
  have hupper := DigitRank.digitRank_upper_bounds V
  exact ⟨by simpa [V, delta] using hlower,
    by simpa [V, delta] using hupper.1,
    by simpa [V, delta] using hupper.2⟩

/-- The second half of the actual heavy-return pair code separates all
anchored carry differences: equality of its projections forces equality of
the underlying integer carry vectors. -/
theorem oneNinth_actual_heavyReturn_carry_projection_injective
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ, ∃ forms : Fin (Module.finrank ℚ
        (Submodule.span ℚ (Set.range fun n : Fin h => fun i : Fin s.D =>
          (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ))))) →
        Fin s.D → ℤ,
      (∀ n n', (∀ r, ∑ i, forms r i *
        (m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i) =
        ∑ i, forms r i *
        (m n' i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)) →
        ∀ i, m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i =
          m n' i - m ⟨0, by have hh := R.gap_pos; omega⟩ i) := by
  obtain ⟨m, _hbound, m₁, m₂, _forms₁, forms₂, _hm₁, hm₂,
      _hspan₁, hspan₂, _hLI₁, _hLI₂, _hpiv₁, _hpiv₂,
      _hforms₁, _hforms₂, _hcount⟩ :=
    oneNinth_actual_heavyReturn_group_pair_projection_code s R
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D =>
      (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)))
  refine ⟨m, ?_⟩
  rw [← hm₂]
  refine ⟨forms₂, ?_⟩
  intro n n' hproj i
  have hmem (z : Fin h) :
      (fun i => ((m z i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)) ∈ V :=
    Submodule.subset_span ⟨z, rfl⟩
  have hinj := integer_projection_code_injective_of_span V forms₂ hspan₂
    (x := fun i => m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)
    (y := fun i => m n' i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)
    (hmem n) (hmem n') (by intro r; exact hproj r)
  exact congrFun hinj i

/-- The actual heavy-return pair code controls both digit channels: its
second family spans the anchored carry-difference space, so the source-indexed
two-digit tail is also determined by this same finite projection code. -/
theorem oneNinth_actual_heavyReturn_source_tail_projection_code
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ forms : Fin (Module.finrank ℚ V) → Fin s.D → ℤ,
        Submodule.span ℚ (Set.range fun r => fun i => (forms r i : ℚ)) = V ∧
        ∀ digits : ℕ → ℤ, ∀ n : Fin h, ∃ c : Fin (Module.finrank ℚ V) → ℝ,
          (∑ i : Fin s.D, ((delta n i : ℚ) : ℝ) *
            (if i.val < 2 then 0 else
              DigitRank.coord (s.q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2))) =
          ∑ r, c r * ∑ i : Fin s.D, (forms r i : ℝ) *
            (if i.val < 2 then 0 else
              DigitRank.coord (s.q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2)) := by
  obtain ⟨m, _hbound, m₁, m₂, forms₁, forms₂, _hm₁, hm₂,
      _hspan₁, hspan₂, _hLI₁, _hLI₂, _hpiv₁, _hpiv₂, _hb₁, _hb₂, _hcode⟩ :=
    oneNinth_actual_heavyReturn_group_pair_projection_code s R
  refine ⟨m, ?_⟩
  dsimp
  subst m₂
  refine ⟨forms₂, hspan₂, ?_⟩
  intro digits n
  exact carry_generator_source_tail_factors_through_projection_code
    (delta := fun n i => m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)
    forms₂ hspan₂ s.q digits n


end OAI.QuantitativeVanDerWaerden


