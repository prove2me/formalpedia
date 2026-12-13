-- Prove2me | Definitions.hex_4e.hex_ac.Def_VSubmissionRecordOneNinthCyclicClosure
-- name    : VSubmissionRecordOneNinthCyclicClosure
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:14:13.026497+00:00
-- url     : https://prove2.me/theorems/4eac22b9-fb2e-500d-943f-852cd4bef26d
-- title:
--   Van der Waerden module Submission.Record.OneNinthCyclicClosure
-- statement:
--   Module `Submission.Record.OneNinthCyclicClosure` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_ca.hex_35.Def_VSubmissionRecordOneNinthJointChoice
import Definitions.hex_7b.hex_1d.Def_VSubmissionRecordOneNinthAssembly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter FiniteProbability

noncomputable section

/-- The coloring obtained by applying one shared flip to each literal key. -/
def oneNinthPerturbedColor {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (ξ : OneNinthAmbientAssignment s) (x : CyclicGroup s.q s.D) : Bool :=
  Bool.xor (o.color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) (oneNinthSourceUniformCount_pos s) x))
    (ξ (globalKeyOf (fun y : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) y) x))

abbrev signature {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (a d : CyclicGroup s.q s.D) :=
  oneNinthProgressionSignature s o (oneNinthSourceUniformCount_pos s) a d

/-- Density is target-specific: a monochromatic outcome in `b` must flip
positions of outer color `!b`. The rank and no-repeat estimates both use this
threshold, not the one-percent notion in the affine dichotomy. -/
def OneNinthTargetRich {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (a d : CyclicGroup s.q s.D) (b : Bool) : Prop :=
  (fcG : ℝ) * (k : ℝ) ≤ (SparsePerturbation.oppositePositions (signature s o a d) b).card

/-- Fiber multiplicity one for the actual ambient key, not for full labels. -/
def OneNinthDistinctKeys {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (a d : CyclicGroup s.q s.D) : Prop :=
  ∀ key, (Finset.univ.filter fun j : Fin k => (signature s o a d j).2 = key).card ≤ 1

/-- An actual non-dividing heavy-label return in the source system. The
checked `nondividing_coordinate_denominator` theorem applies to its witness. -/
def OneNinthHasNondividingReturn {k : ℕ} (s : OneNinthPrimeScale k)
    (a d : CyclicGroup s.q s.D) : Prop :=
  ∃ beta j h,
    IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) (oneNinthSourceUniformCount_pos s)
      a d beta j h ∧ ¬ h ∣ oneNinthSourceDilation k

def nonAffineTargetEvents {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (P : CyclicGroup s.q s.D → CyclicGroup s.q s.D → Bool → Prop) :
    Finset (OneNinthAmbientAssignment s) := by
  classical
  exact (((SparsePerturbation.nonzeroProgressions (s.q ^ s.D)).product
    (Finset.univ : Finset Bool)).filter fun ab =>
      ab.1 ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k ∧
        P ab.1.1 ab.1.2 ab.2).biUnion fun ab =>
          SparsePerturbation.targetEvent (signature s o ab.1.1 ab.1.2) ab.2

theorem mem_nonAffineTargetEvents {k : ℕ} {s : OneNinthPrimeScale k}
    {o : OneNinthOuterChoice s} {P : CyclicGroup s.q s.D → CyclicGroup s.q s.D → Bool → Prop}
    {ξ : OneNinthAmbientAssignment s} :
    ξ ∈ nonAffineTargetEvents s o P ↔
      ∃ a d, d ≠ 0 ∧
        (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k ∧
        ∃ b, P a d b ∧ ξ ∈ SparsePerturbation.targetEvent (signature s o a d) b := by
  classical
  unfold nonAffineTargetEvents
  constructor
  · intro h
    obtain ⟨⟨⟨a, d⟩, b⟩, hab, he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨had, haff, hP⟩ := Finset.mem_filter.mp hab
    exact ⟨a, d, (SparsePerturbation.mem_nonzeroProgressions (a, d)).mp
      (Finset.mem_product.mp had).1, haff, b, hP, he⟩
  · rintro ⟨a, d, hd, haff, b, hP, he⟩
    exact Finset.mem_biUnion.mpr ⟨((a, d), b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(SparsePerturbation.mem_nonzeroProgressions (a, d)).mpr hd,
        Finset.mem_univ b⟩, haff, hP⟩, he⟩

/-- The only new rich events: a non-affine, nonzero-step signature of
sufficient opposite density and with a repeated literal key. -/
def oneNinthRepeatedRichEvents {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) : Finset (OneNinthAmbientAssignment s) :=
  nonAffineTargetEvents s o fun a d b =>
    OneNinthTargetRich s o a d b ∧ ¬ OneNinthDistinctKeys s o a d

/-- The non-dividing branch need only control targets not already covered by
the rich event bounds. This is an event for the *perturbed* coloring. -/
def oneNinthUnderdenseNondivEvents {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) : Finset (OneNinthAmbientAssignment s) :=
  nonAffineTargetEvents s o fun a d b =>
    ¬ OneNinthTargetRich s o a d b ∧ OneNinthHasNondividingReturn s a d

theorem mem_oneNinthRepeatedRichEvents {k : ℕ} {s : OneNinthPrimeScale k}
    {o : OneNinthOuterChoice s} {ξ : OneNinthAmbientAssignment s} :
    ξ ∈ oneNinthRepeatedRichEvents s o ↔
      ∃ a d, d ≠ 0 ∧
        (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k ∧
        ∃ b, (OneNinthTargetRich s o a d b ∧ ¬ OneNinthDistinctKeys s o a d) ∧
          ξ ∈ SparsePerturbation.targetEvent
            (oneNinthProgressionSignature s o (oneNinthSourceUniformCount_pos s) a d) b :=
  mem_nonAffineTargetEvents

theorem mem_oneNinthUnderdenseNondivEvents {k : ℕ} {s : OneNinthPrimeScale k}
    {o : OneNinthOuterChoice s} {ξ : OneNinthAmbientAssignment s} :
    ξ ∈ oneNinthUnderdenseNondivEvents s o ↔
      ∃ a d, d ≠ 0 ∧
        (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k ∧
        ∃ b, (¬ OneNinthTargetRich s o a d b ∧ OneNinthHasNondividingReturn s a d) ∧
          ξ ∈ SparsePerturbation.targetEvent
            (oneNinthProgressionSignature s o (oneNinthSourceUniformCount_pos s) a d) b :=
  mem_nonAffineTargetEvents

/-- The precise outer classification needed of the same outer coloring:
an underdense target outside the affine family must have a non-dividing
heavy return. The existing one-percent dichotomy does not prove this. -/
def OneNinthUnderdenseHasReturn {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) : Prop :=
  ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
    (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k →
    ∀ b : Bool, ¬ OneNinthTargetRich s o a d b → OneNinthHasNondividingReturn s a d

/-- To establish the return classification, it suffices to show that any
underdense non-affine progression has a heavy full label. Geometry then
provides the actual return and forces its gap not to divide the dilation. -/
theorem oneNinth_underdenseHasReturn_of_heavyLabel {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hk : 5 ≤ k)
    (hheavy : ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
      (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k →
      ∀ b : Bool, ¬ OneNinthTargetRich s o a d b →
        ∃ beta, k < (k / 2) * (oneNinthLabelFiber s a d beta).card) :
    OneNinthUnderdenseHasReturn s o := by
  intro a d hd haff b hweak
  obtain ⟨beta, hbeta⟩ := hheavy a d hd haff b hweak
  obtain ⟨j, h, R⟩ := OneNinthOuterChoice.heavyLabel_has_return s a d beta hbeta
  refine ⟨beta, j, h, R, fun hdiv => haff ?_⟩
  exact (CyclicColoring.mem_affineProgressions (a, d)).mpr
    ⟨hd, OneNinthOuterChoice.heavyReturn_affine s R (by omega) hk hdiv⟩

/-- At fixed scale the two extra exclusions, once routed by the outer
classification, fit the existing affine and no-repeat exclusions. The
conclusion uses exactly one assignment, for every nonzero cyclic step. -/
theorem oneNinth_cyclicAvoids_of_joint_avoidance {k : ℕ} (s : OneNinthPrimeScale k)
    (hk : 64 ≤ k) (o : OneNinthOuterChoice s) (ξ : OneNinthAmbientAssignment s)
    (hjoint : OneNinthJointAvoids s o ξ) (hclass : OneNinthUnderdenseHasReturn s o)
    (hrank : ξ ∉ oneNinthRepeatedRichEvents s o)
    (hlong : ξ ∉ oneNinthUnderdenseNondivEvents s o) :
    CyclicAvoids (oneNinthPerturbedColor s o ξ) k := by
  classical
  intro a d hd hmono
  let b := oneNinthPerturbedColor s o ξ a
  have he : ξ ∈ SparsePerturbation.targetEvent (signature s o a d) b := by
    apply (SparsePerturbation.mem_targetEvent _ _ _).mpr
    intro j
    simpa only [oneNinthProgressionSignature, oneNinthFullLabelWord,
      oneNinthPerturbedColor, b] using hmono j.val j.isLt
  by_cases haff : (a, d) ∈ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k
  · apply oneNinth_joint_choice_excludes_mono s hk o haff ξ
      hjoint.low hjoint.high hjoint.affineRich b
    apply (SparsePerturbation.mem_targetEvent _ _ _).mpr
    intro j
    have hj := (SparsePerturbation.mem_targetEvent _ _ _).mp he j
    simpa only [signature, oneNinthProgressionSignature, oneNinthFullLabelWord,
      oneNinthSourceDilation, nsmul_eq_mul] using hj
  · by_cases hrich : OneNinthTargetRich s o a d b
    · by_cases hkeys : OneNinthDistinctKeys s o a d
      · obtain ⟨j, hj⟩ := oneNinth_noRepeat_actual_progression_has_mismatch
          s o (oneNinthSourceUniformCount_pos s) ξ b (hjoint.noRepeat b) a d hkeys hrich
        exact hj ((SparsePerturbation.mem_targetEvent _ _ _).mp he j)
      · exact hrank (mem_oneNinthRepeatedRichEvents.mpr ⟨a, d, hd, haff, b, ⟨hrich, hkeys⟩, he⟩)
    · exact hlong (mem_oneNinthUnderdenseNondivEvents.mpr
        ⟨a, d, hd, haff, b, ⟨hrich, hclass a d hd haff b hrich⟩, he⟩)

/-- Uniform probability budget for the new repeated-key rich event family. -/
def OneNinthRepeatedRichBudget : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s),
    OneNinthShortAvoids s o →
    prob (bernoulliWeight (2 * (k : ℝ) ^ (-fcB : ℝ)))
      (oneNinthRepeatedRichEvents s o) ≤ 1 / 8

/-- Conditional all-step closure at exponent `4194303967198445607/100663296000000000000`. The rank input is a
probability budget only for non-affine rich repeated-key events. The outer
input chooses a short-word-avoiding coloring and must supply both the sharp
classification and a budget for underdense non-dividing return events. -/
theorem uniformTarget_fortySevenOverFourHundred_of_rank_and_nondividing_return
    (hrank : OneNinthRepeatedRichBudget)
    (houter : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s, OneNinthShortAvoids s o ∧
        OneNinthUnderdenseHasReturn s o ∧
        prob (bernoulliWeight (2 * (k : ℝ) ^ (-fcB : ℝ)))
          (oneNinthUnderdenseNondivEvents s o) ≤ 1 / 8) :
    UniformTarget (fcC : ℝ) := by
  apply uniformTarget_fortySevenOverFourHundred_of_finite_blocks
  unfold OneNinthRepeatedRichBudget at hrank
  filter_upwards [eventually_oneNinth_joint_ambient_choice_with_extra, hrank, houter,
    eventually_oneNinth_globalRunCode_period_margin, eventually_ge_atTop (64 : ℕ)]
    with k hjoint hrank houter hmargin hk
  classical
  intro s
  obtain ⟨o, hshort, hclass, hlong⟩ := houter s
  let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
  let rankEvents := oneNinthRepeatedRichEvents s o
  let longEvents := oneNinthUnderdenseNondivEvents s o
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hpHalf : p ≤ 1 / 2 := (hmargin s).2.1
  have hp1 : p ≤ 1 := hpHalf.trans (by norm_num)
  have hextra : prob (bernoulliWeight p) (rankEvents ∪ longEvents) ≤ 1 / 4 := by
    refine (prob_union_le (fun ξ => bernoulliWeight_nonneg hp0 hp1 ξ)
      rankEvents longEvents).trans ?_
    have hr := hrank s o hshort
    change prob (bernoulliWeight p) rankEvents ≤ 1 / 8 at hr
    change prob (bernoulliWeight p) longEvents ≤ 1 / 8 at hlong
    linarith
  obtain ⟨ξ, hξ, hExtra⟩ := hjoint s o hshort (rankEvents ∪ longEvents) hextra
  have hC := oneNinth_cyclicAvoids_of_joint_avoidance s hk o ξ hξ hclass
    (fun h => hExtra (Finset.mem_union.mpr (Or.inl h)))
    (fun h => hExtra (Finset.mem_union.mpr (Or.inr h)))
  refine ⟨oneNinthPerturbedColor s o ξ, fun a d hd hmono => hC a d hd ?_⟩
  intro j hj
  exact hmono ⟨j, hj⟩

/-- The archived sharp outer route can instead handle the non-dividing
returns before perturbation, by proving `97/200` density for both targets
on every non-affine progression. The underdense event family is then empty,
so no stability of outer balance under the flips is required. -/
theorem uniformTarget_fortySevenOverFourHundred_of_rank_and_sharp_outer
    (hrank : OneNinthRepeatedRichBudget)
    (houter : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s, OneNinthShortAvoids s o ∧
        ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
          (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k →
          ∀ b : Bool, OneNinthTargetRich s o a d b) :
    UniformTarget (fcC : ℝ) := by
  apply uniformTarget_fortySevenOverFourHundred_of_rank_and_nondividing_return hrank
  filter_upwards [houter] with k houter
  intro s
  obtain ⟨o, hshort, hrich⟩ := houter s
  have hEmpty : oneNinthUnderdenseNondivEvents s o = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ξ hξ
    obtain ⟨a, d, hd, haff, b, ⟨hweak, _⟩, _⟩ := mem_oneNinthUnderdenseNondivEvents.mp hξ
    exact hweak (hrich a d hd haff b)
  refine ⟨o, hshort, ?_, by simp [hEmpty, prob]⟩
  intro a d hd haff b hweak
  exact (hweak (hrich a d hd haff b)).elim

end

end OAI.QuantitativeVanDerWaerden


