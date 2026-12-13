-- Prove2me | Definitions.hex_82.hex_67.Def_VSubmissionRecordOneNinthNoRepeat
-- name    : VSubmissionRecordOneNinthNoRepeat
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:56:15.313854+00:00
-- url     : https://prove2.me/theorems/82675043-2b5b-5388-92c0-8184e0319bf5
-- title:
--   Van der Waerden module Submission.Record.OneNinthNoRepeat
-- statement:
--   Module `Submission.Record.OneNinthNoRepeat` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_d3.hex_03.Def_VSubmissionRecordOneNinthRankedFlipCover
import Definitions.hex_72.hex_7b.Def_VSubmissionRecordOneNinthWordFamily
import Definitions.hex_c1.hex_79.Def_VSubmissionRecordGlobalKeySpace
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open FiniteProbability

/-- The literal signature of a one-ninth cyclic progression after fixing its
outer coloring. The key bit is shared across all progressions through the
ambient `GlobalKeySpace`. -/
noncomputable def oneNinthProgressionSignature {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (a d : CyclicGroup s.q s.D) :
    SparsePerturbation.Signature (GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)) k :=
  fun i =>
    (o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU a d i),
      globalKeyOf (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)
        (a + (i.val : CyclicGroup s.q s.D) * d))


/-- The same actual progression represented in its progression-local key
image. This is the key type expected by the geometric carry/rank certificate. -/
noncomputable def oneNinthProgressionLocalSignature {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (a d : CyclicGroup s.q s.D) :
    SparsePerturbation.Signature (FiniteKeyImage (fun i : Fin k =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (a + (i.val : CyclicGroup s.q s.D) * d))) k :=
  fun i =>
    (o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU a d i),
      finiteKeyOf (fun i : Fin k => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) (a + (i.val : CyclicGroup s.q s.D) * d)) i)

/-- Equality of actual signature keys is unchanged by moving between the
shared ambient and progression-local key representations. -/
theorem oneNinthProgressionSignature_key_eq_iff_local {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (a d : CyclicGroup s.q s.D) (i j : Fin k) :
    (oneNinthProgressionSignature s o hU a d i).2 =
      (oneNinthProgressionSignature s o hU a d j).2 ↔
    (oneNinthProgressionLocalSignature s o hU a d i).2 =
      (oneNinthProgressionLocalSignature s o hU a d j).2 := by
  let g : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
  let point : Fin k → CyclicGroup s.q s.D :=
    fun z => a + (z.val : CyclicGroup s.q s.D) * d
  exact globalKeyOf_eq_iff_finiteKeyOf_eq g point i j

/-- A global ambient flip assignment is monochromatic on the actual
progression exactly when its restriction is a bad local assignment. This is
the event-level bridge needed to apply progression-local rank estimates to a
single shared perturbation. -/
theorem oneNinthProgression_targetEvent_restrictGlobal {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (a d : CyclicGroup s.q s.D) (b : Bool)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x) → Bool) :
    ξ ∈ SparsePerturbation.targetEvent (oneNinthProgressionSignature s o hU a d) b ↔
      restrictGlobalKeyAssignment
        (fun x : CyclicGroup s.q s.D =>
          perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)
        (fun i : Fin k => a + (i.val : CyclicGroup s.q s.D) * d) ξ ∈
        SparsePerturbation.targetEvent (oneNinthProgressionLocalSignature s o hU a d) b := by
  rw [SparsePerturbation.mem_targetEvent, SparsePerturbation.mem_targetEvent]
  constructor <;> intro h i
  · simpa [oneNinthProgressionSignature, oneNinthProgressionLocalSignature,
      restrictGlobalKeyAssignment_finiteKeyOf] using h i
  · simpa [oneNinthProgressionSignature, oneNinthProgressionLocalSignature,
      restrictGlobalKeyAssignment_finiteKeyOf] using h i

/-- The finite set of all actual progression signatures, including degenerate
steps so its cardinality has a simple square bound. -/
noncomputable def oneNinthProgressionSignatures {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) :
    Finset (SparsePerturbation.Signature (GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)) k) := by
  classical
  exact Finset.univ.image (fun ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
    oneNinthProgressionSignature s o hU ad.1 ad.2)

/-- All actual progressions have at most the square of the ambient group size
many literal signatures. -/
theorem oneNinth_progressionSignature_card_le_group_sq {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) :
    (oneNinthProgressionSignatures s o hU).card ≤
      Fintype.card (CyclicGroup s.q s.D) ^ 2 := by
  classical
  change (Finset.univ.image (fun ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
    oneNinthProgressionSignature s o hU ad.1 ad.2)).card ≤ _
  calc
    _ ≤ Fintype.card (CyclicGroup s.q s.D × CyclicGroup s.q s.D) := by
      exact Finset.card_image_le
    _ = Fintype.card (CyclicGroup s.q s.D) ^ 2 := by
      simp [Fintype.card_prod, pow_two]

/-- The actual progression-signature count is bounded by the explicit
prime-power volume squared, rather than by an abstract group cardinality. -/
theorem oneNinth_progressionSignature_card_le_q_pow_twoD {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) :
    (oneNinthProgressionSignatures s o hU).card ≤ s.q ^ (2 * s.D) := by
  calc
    (oneNinthProgressionSignatures s o hU).card ≤
        Fintype.card (CyclicGroup s.q s.D) ^ 2 :=
      oneNinth_progressionSignature_card_le_group_sq s o hU
    _ = s.q ^ (2 * s.D) := by
      rw [oneNinth_cyclicGroup_card]
      rw [← pow_mul]
      congr 1
      omega

/-- The no-repeated-key part of the rich progression family. -/
noncomputable def oneNinthNoRepeatRichSignatures {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (γ : ℝ) (b : Bool) :
    Finset (SparsePerturbation.Signature (GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)) k) := by
  classical
  exact (oneNinthProgressionSignatures s o hU).filter (fun σ =>
    (∀ a, (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card ≤ 1) ∧
    γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card)

/-- For the no-repeated-key part of the rich progression family, the union
bound pays only the number of actual cyclic progression signatures. The
remaining asymptotic task is to show this explicit group-square budget is
beaten by the Bernoulli tail at the one-ninth scale. -/
theorem oneNinth_noRepeat_rich_signature_probability
    {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (p γ : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((oneNinthNoRepeatRichSignatures s o hU γ b).biUnion
        fun σ => SparsePerturbation.targetEvent σ b) ≤
      ((Fintype.card (CyclicGroup s.q s.D) ^ 2 : ℕ) : ℝ) *
        p ^ Nat.ceil (γ * (k : ℝ)) := by
  classical
  let signatures := oneNinthNoRepeatRichSignatures s o hU γ b
  have hmult : ∀ σ ∈ signatures, ∀ a,
      (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card ≤ 1 := by
    intro σ hσ a
    exact (Finset.mem_filter.mp hσ).2.1 a
  have hrich : ∀ σ ∈ signatures,
      γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card := by
    intro σ hσ
    exact (Finset.mem_filter.mp hσ).2.2
  have hcard : signatures.card ≤ Fintype.card (CyclicGroup s.q s.D) ^ 2 := by
    have hfilter : signatures.card ≤ (oneNinthProgressionSignatures s o hU).card := by
      exact Finset.card_filter_le _ _
    exact hfilter.trans (oneNinth_progressionSignature_card_le_group_sq s o hU)
  have hbase := no_repeated_rich_signature_union_bound p γ hp hp1
    signatures b hmult hrich
  have hcardR : (signatures.card : ℝ) ≤
      ((Fintype.card (CyclicGroup s.q s.D) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ (signatures.card : ℝ) * p ^ Nat.ceil (γ * (k : ℝ)) := hbase
    _ ≤ ((Fintype.card (CyclicGroup s.q s.D) ^ 2 : ℕ) : ℝ) *
        p ^ Nat.ceil (γ * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardR (pow_nonneg hp _)

/-- An actual progression signature belongs to the no-repeat rich family
once its key fibers have size at most one and it has enough opposite-color
positions. -/
theorem oneNinthProgressionSignature_mem_noRepeatRichSignatures
    {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (a d : CyclicGroup s.q s.D) (γ : ℝ) (b : Bool)
    (hmult : ∀ key, (Finset.univ.filter fun j : Fin k =>
      (oneNinthProgressionSignature s o hU a d j).2 = key).card ≤ 1)
    (hrich : γ * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions
        (oneNinthProgressionSignature s o hU a d) b).card) :
    oneNinthProgressionSignature s o hU a d ∈
      oneNinthNoRepeatRichSignatures s o hU γ b := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(a, d), Finset.mem_univ _, rfl⟩, ?_⟩
  exact ⟨hmult, hrich⟩

/-- Avoiding the shared union of no-repeat rich signatures gives a concrete
mismatching position on every signature in that family. -/
theorem oneNinth_avoids_noRepeat_rich_signature_union
    {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (γ : ℝ) (b : Bool)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x) → Bool)
    (hξ : ξ ∉ (oneNinthNoRepeatRichSignatures s o hU γ b).biUnion
      fun σ => SparsePerturbation.targetEvent σ b) :
    ∀ σ ∈ oneNinthNoRepeatRichSignatures s o hU γ b,
      ∃ j, Bool.xor (σ j).1 (ξ ((σ j).2)) ≠ b := by
  intro σ hσ
  have hnot : ξ ∉ SparsePerturbation.targetEvent σ b := by
    intro h
    exact hξ (Finset.mem_biUnion.mpr ⟨σ, hσ, h⟩)
  rw [SparsePerturbation.mem_targetEvent] at hnot
  push Not at hnot
  exact hnot

/-- If the shared assignment avoids the no-repeat rich union, an actual
progression satisfying the no-repeat and richness hypotheses cannot become
monochromatic in the target bit. -/
theorem oneNinth_noRepeat_actual_progression_has_mismatch
    {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x) → Bool)
    (b : Bool)
    (hξ : ξ ∉ (oneNinthNoRepeatRichSignatures s o hU (fcG) b).biUnion
      fun σ => SparsePerturbation.targetEvent σ b)
    (a d : CyclicGroup s.q s.D)
    (hmult : ∀ key, (Finset.univ.filter fun j : Fin k =>
      (oneNinthProgressionSignature s o hU a d j).2 = key).card ≤ 1)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions
        (oneNinthProgressionSignature s o hU a d) b).card) :
    ∃ j, Bool.xor
      (oneNinthProgressionSignature s o hU a d j).1
      (ξ ((oneNinthProgressionSignature s o hU a d j).2)) ≠ b := by
  apply oneNinth_avoids_noRepeat_rich_signature_union s o hU (fcG) b ξ hξ
  · exact oneNinthProgressionSignature_mem_noRepeatRichSignatures
      s o hU a d (fcG) b hmult hrich

/-- The no-repeat rich-event union bound with its cyclic group volume made
explicit. This form is convenient for comparing the entropy exponent to the
Bernoulli tail exponent. -/
theorem oneNinth_noRepeat_rich_signature_probability_le_q_pow_twoD
    {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (p γ : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((oneNinthNoRepeatRichSignatures s o hU γ b).biUnion
        fun σ => SparsePerturbation.targetEvent σ b) ≤
      (s.q ^ (2 * s.D) : ℕ) * p ^ Nat.ceil (γ * (k : ℝ)) := by
  calc
    _ ≤ ((Fintype.card (CyclicGroup s.q s.D) ^ 2 : ℕ) : ℝ) *
        p ^ Nat.ceil (γ * (k : ℝ)) :=
      oneNinth_noRepeat_rich_signature_probability s o hU p γ hp hp1 b
    _ = ((s.q ^ (2 * s.D) : ℕ) : ℝ) * p ^ Nat.ceil (γ * (k : ℝ)) := by
      congr 1
      rw [oneNinth_cyclicGroup_card]
      rw [← pow_mul]
      exact_mod_cast congrArg (fun n : ℕ => s.q ^ n) (Nat.mul_comm s.D 2)

end OAI.QuantitativeVanDerWaerden


