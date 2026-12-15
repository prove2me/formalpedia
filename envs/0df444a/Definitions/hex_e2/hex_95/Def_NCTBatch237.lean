-- Prove2me | Definitions.hex_e2.hex_95.Def_NCTBatch237
-- name    : NCTBatch237
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:54:16.965223+00:00
-- url     : https://prove2.me/theorems/e295b491-a262-5f1a-8bcd-a7b36d48429c
-- title:
--   Induction for the decoded adaptive strategy
-- statement:
--   The measured prefix and decoded answers satisfy an invariant that controls the replacement errors. The induction carries it through successive questions of the source game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AdaptiveInductionIteration.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AdaptiveXTest, MIPRE.Foundations.Introspection.AdaptiveDecodedInvariant, MIPRE.Foundations.Introspection.AdaptiveMarginalGame, MIPRE.Foundations.Introspection.StrategyReplacementErrors, MIPRE.Foundations.Introspection.AuxiliaryDecisionCompleteness.

import Definitions.hex_d5.hex_17.Def_NCTBatch231
import Definitions.hex_89.hex_e5.Def_NCTBatch218
import Definitions.hex_e3.hex_aa.Def_NCTBatch226
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_a0.hex_b5.Def_NCTBatch225
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_17.hex_60.Def_NCTBatch032
import Definitions.hex_72.hex_80.Def_NCTBatch163

/- MIPRE.Foundations.Introspection.AdaptiveXTest -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Actual Read tests bound the conditional adaptive dual-X error

The current product-form equality identifies the full Introspect measurement.
The honest dual marginal factors into the prefix projector and the current
selected-register dual readout. Its local labels inject into the tested global
alphabet, so discarding the remaining nonnegative commutator terms introduces
no cardinality factor. No same-party distance is coarse-grained.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the product form is one of
matrices over the remaining registers with entries in its first algebra, and the honest dual
readout enters as `smulKron 1 _`.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Weyl Classical
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The local dual outcome is embedded in the actual option-valued readout
alphabet, retaining the prefix which selected its register. -/
def adaptiveDualLabel (P : CL.CLFun F ι ℓ) (k : ℕ)
    (p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F)) :
    Option ((ι → F) × (ι → F)) :=
  some (p.1, coordinateInsert (P.factorOfPrefix k p.1) p.2)

theorem adaptiveDualLabel_injective (P : CL.CLFun F ι ℓ) (k : ℕ) :
    Function.Injective (adaptiveDualLabel P k) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ h
  have hp := Option.some.inj h
  have hy : y = y' := congrArg Prod.fst hp
  cases hy
  have hz : z = z' := by
    simpa only [coordinateRestrict_insert] using
      congrArg (coordinateRestrict (P.factorOfPrefix k y)) (congrArg Prod.snd hp)
  cases hz
  rfl

theorem adaptiveDualLabel_sum_le (P : CL.CLFun F ι ℓ) (k : ℕ)
    (f : Option ((ι → F) × (ι → F)) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ p, f (adaptiveDualLabel P k p)) ≤ ∑ z, f z := by
  have he : (∑ z ∈ univ.image (adaptiveDualLabel P k), f z) =
      ∑ p, f (adaptiveDualLabel P k p) := by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => adaptiveDualLabel_injective P k h
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun z _ _ => hf z)

/-- The actual global coarse dual commutator controls the concrete adaptive
weighted dual-X commutator, with coefficient one. -/
theorem adaptiveX_reassembled_commutator_le [StarModule ℂ 𝒜] (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    {A : Type*} [Fintype A]
    (M : (y : ι → F) → A → Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜) :
    (∑ y, prefixWeight P k y * ∑ a, ∑ z,
      (Ξ.reg (stageRemaining P k y → F)).stateSqNorm
        (M y a * registerReadout (stageSplit P hP k y)
            wX (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) z -
          registerReadout (stageSplit P hP k y)
            wX (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) z * M y a)) ≤
      ∑ a, ∑ z, (Ξ.reg (ι → F)).stateSqNorm
        ((∑ y, prefixResidualOp P k y (M y a)) * smulKron 1 (Honest.readDualOp P k hP z) -
          smulKron 1 (Honest.readDualOp P k hP z) * (∑ y, prefixResidualOp P k y (M y a))) := by
  rw [← prefixResidual_reassembled_commutator_sum P hP k Ξ M
    (fun y z => registerReadout (𝒜 := 𝒜) (stageSplit P hP k y)
      wX (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) z)]
  apply Finset.sum_le_sum
  intro a _
  have hs := adaptiveDualLabel_sum_le P k
    (fun z => (Ξ.reg (ι → F)).stateSqNorm
      ((∑ y, prefixResidualOp P k y (M y a)) * smulKron 1 (Honest.readDualOp P k hP z) -
        smulKron 1 (Honest.readDualOp P k hP z) * (∑ y, prefixResidualOp P k y (M y a))))
    (fun _ => (Ξ.reg (ι → F)).stateSqNorm_nonneg _)
  simpa only [adaptiveDualLabel, readDualOp_stage_factor] using hs

namespace TypedEstimates

variable {PauliType PauliAnswer κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Fintype PauliAnswer]
  [Fintype κ] [DecidableEq κ] [Fintype A]

set_option maxHeartbeats 800000 in
/-- Actual parsed-game success and hiding rigidity supply the conditional
dual-X commutator estimate for the current adaptive product form. -/
theorem introspect_adaptiveX_commutator [StarModule ℂ 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
    [StarProper ℬ]
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    {ε δ : ℝ}
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (hL : (L w).SupportedOn univ) (j : Fin ℓ)
    (hMA : IsPVMIn (MA (QuestionType.hide w j, 0)).op)
    (hMB : IsPVMIn (MB (QuestionType.read w, 0)).op)
    (hfine : ∑ i, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
      (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i)) ≤ δ)
    (M : (y : ι → F) → Option ((ι → F) × A) →
      Matrix (stageRemaining (L w) j.val y → F) (stageRemaining (L w) j.val y → F) 𝒜)
    (hform : ∀ a, ((MA (QuestionType.introspect w, 0)).map introFullPair).op a =
      ∑ y, prefixResidualOp (L w) j.val y (M y a)) :
    (∑ y, prefixWeight (L w) j.val y * ∑ a, ∑ z,
      (Ξ.reg (stageRemaining (L w) j.val y → F)).stateSqNorm
        (M y a * registerReadout (stageSplit (L w) hL j.val y)
            wX (CL.lperp (coordinateLinear (CLChecks.stageLinear (L w) j.val y))) z -
          registerReadout (stageSplit (L w) hL j.val y)
            wX (CL.lperp (coordinateLinear (CLChecks.stageLinear (L w) j.val y))) z * M y a)) ≤
      16 * ((32 * ((ℓ - j.val : ℕ) : ℝ) ^ 2 + 6) *
        (TypeGraph.edges E X Z ℓ).card * ε + 4 * δ) := by
  have ht := introspect_dual_commutator E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail w hL j hMA hMB hfine
  apply (adaptiveX_reassembled_commutator_le (L w) hL j.val Ξ M).trans
  simpa only [hform] using ht

end TypedEstimates
end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AdaptiveDecodedInvariant -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The decoded next-prefix invariant

The actual next residual measurement reports a full option-valued answer.
Its decoder overwrites the visited coordinates and retains the remaining
tail. Attainable prefixes give the required valid-answer support, while
unattainable prefixes use the constant malformed residual measurement.
The selected raw replacement has exactly this decoded product form.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the decoded next residual
PVMs are measurements of block matrices over the remaining coordinates of the next prefix whose
entries are block matrices over the ancilla `T` with entries in any algebra `𝒜`, and the selected
full-answer measurement is the registered replacement, a POVM in
`Matrix (ι → F) (ι → F) (Matrix T T 𝒜)`, the first player's algebra of the register model
`(Ξ.expandA t₀).reg (ι → F)` of the returned strategy. The decoder is unchanged. At an
unattainable prefix the malformed residual is the register readout of the constant answer
`none`, entering as `smulKron 1 _`, so its valid-answer operators vanish; projectivity is
`IsPVMIn`, and the product-form identity (`registeredReplacement_nextOption_mats`) is an identity
of operators `.op`.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}

/-- Decode a retained answer using only its new prefix and its unvisited tail. -/
def nextOptionDecoder (P : CL.CLFun F ι ℓ) (k : ℕ) :
    ((ι → F) × Option ((ι → F) × A)) → Option ((ι → F) × A) :=
  fun p => p.2.map (fun a =>
    (p.1 + CL.proj (stageRemaining P (k + 1) p.1) a.1, a.2))

theorem nextOptionDecoder_none (P : CL.CLFun F ι ℓ) (k : ℕ) (v : ι → F) :
    nextOptionDecoder (A := A) P k (v, none) = none := rfl

theorem stageAnswerDecode_nextOptionDecoder {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F)
    (a : Option ((ι → F) × A)) :
    stageAnswerDecode P k y z a = nextOptionDecoder P k (advancePrefix P k y z, a) :=
  stageAnswerDecode_next hP k y z a

theorem nextOptionDecoder_advanceStageAnswer {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ)
    (p : AdaptiveStageAnswer P k (Option ((ι → F) × A))) :
    nextOptionDecoder P k (advanceStageAnswer P k p) =
      stageAnswerDecode P k p.1 p.2.1 p.2.2 :=
  (stageAnswerDecode_nextOptionDecoder hP k p.1 p.2.1 p.2.2).symm

/-- Decoded coordinates have the claimed next prefix on every attainable
branch. No corresponding assertion is made for arbitrary invalid prefixes. -/
theorem nextOptionDecoder_prefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (v : ι → F)
    (hv : v ∈ prefixOutcomes P (k + 1)) (x : ι → F) :
    P.outputPrefix (k + 1) (v + CL.proj (stageRemaining P (k + 1) v) x) = v := by
  calc
    _ = P.outputPrefix (k + 1) v := by
      apply CLChecks.outputPrefix_eq_of_agree
      intro i hi
      simp [stageRemaining, CL.proj_apply, hi]
    _ = v := outputPrefix_of_mem_prefixOutcomes hP (k + 1) v hv

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The full option-valued next residual measurement is projective. -/
theorem nextPrefixDecodedPOVM_option_isPVM (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (D : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hD : ∀ y z, IsPVMIn (D y z)) (v : ι → F) :
    IsPVMIn (nextPrefixDecodedPOVM P hP k none D hD (nextOptionDecoder P k) v).op :=
  nextPrefixDecodedPOVM_isPVM P hP k none D hD (nextOptionDecoder P k) v

/-- Every valid decoded answer has the correct next prefix, for every
branch. Off-image branches use the constant `none` residual, rather than a
coordinate claim about an unattainable prefix. -/
theorem nextPrefixDecodedPOVM_some_support (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (D : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hD : ∀ y z, IsPVMIn (D y z)) (v x : ι → F) (a : A)
    (hx : P.outputPrefix (k + 1) x ≠ v) :
    (nextPrefixDecodedPOVM P hP k none D hD (nextOptionDecoder P k) v).op (some (x, a)) = 0 := by
  unfold nextPrefixDecodedPOVM
  rw [POVMIn.map_op]
  apply Finset.sum_eq_zero
  intro b hb
  have he : nextOptionDecoder P k (v, b) = some (x, a) := (mem_filter.mp hb).2
  cases b with
  | none => simp only [nextOptionDecoder_none, reduceCtorEq] at he
  | some b =>
    by_cases hv : v ∈ prefixOutcomes P (k + 1)
    · have hxv : v + CL.proj (stageRemaining P (k + 1) v) b.1 = x :=
        congrArg Prod.fst (Option.some.inj he)
      have hp := nextOptionDecoder_prefix hP k v hv b.1
      rw [hxv] at hp
      exact False.elim (hx hp)
    · change nextPrefixResidual P hP k none D v (some b) = 0
      rw [nextPrefixResidual, dif_neg hv]
      ext i j
      simp [readout, smulKron_apply]

variable {X PauliAnswer : Type*} [Fintype X] [DecidableEq X] [Fintype PauliAnswer]

/-- Projecting the actual raw selected replacement recovers exactly the
canonical option-valued next joint measurement. -/
theorem registeredReplacement_nextOption_at (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (D : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hD : ∀ y z, IsPVMIn (D y z))
    (MA : X → POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (q : X) :
    (registeredReplacement MA q ((adaptiveReplacementPOVM P hP k D hD).map
      (fun p => restoreIntroAnswer (nextOptionDecoder P k (advanceStageAnswer P k p)))) q).map
        TypedEstimates.introspectPair =
      (nextPrefixJointPOVM P hP k none D hD).map (nextOptionDecoder P k) := by
  rw [registeredReplacement_next_at P hP k none D hD MA q
    (fun p => restoreIntroAnswer (nextOptionDecoder P k p)), POVMIn.map_map]
  simp only [introspectPair_restoreIntroAnswer]

/-- The actual selected full-answer measurement satisfies the next
product-form invariant with the concrete decoded residual PVMs. -/
theorem registeredReplacement_nextOption_mats (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (D : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hD : ∀ y z, IsPVMIn (D y z))
    (MA : X → POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (q : X) (a : Option ((ι → F) × A)) :
    ((registeredReplacement MA q ((adaptiveReplacementPOVM P hP k D hD).map
      (fun p => restoreIntroAnswer (nextOptionDecoder P k (advanceStageAnswer P k p)))) q).map
        TypedEstimates.introspectPair).op a =
      ∑ v, prefixResidualOp P (k + 1) v
        ((nextPrefixDecodedPOVM P hP k none D hD (nextOptionDecoder P k) v).op a) := by
  rw [registeredReplacement_nextOption_at P hP k D hD MA q]
  exact nextPrefixJointPOVM_map_mats P hP k none D hD (nextOptionDecoder P k) a

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveMarginalGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual game supplies the refined stage marginal bound

The actual full Introspect measurement is refined deterministically. Its
malformed mass is retained and charged to the actual reported-prefix error,
which comes from the Sample tests and primitive Bob-Z extraction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, and the measurements are
POVMs in its algebras (the postprocessing identity in any ordered `⋆`-ring).
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

theorem fullAnswerPrefix_introspectPair (P : CL.CLFun F ι ℓ) (k : ℕ)
    (a : ParsedAnswer (ι → F) A PauliAnswer) :
    fullAnswerPrefix P k (introspectPair a) = reportedPrefix P k .introspect a := by
  cases a <;> rfl

/-- Actual POVM postprocessing gives precisely the tested prefix map,
including all malformed constructors. -/
theorem fullAnswerPrefix_introspect_marginal {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (P : CL.CLFun F ι ℓ) (k : ℕ)
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (v : Option (ι → F)) :
    fibSumIn (M.map introspectPair).op (fullAnswerPrefix P k) v =
      (M.map (reportedPrefix P k .introspect)).op v := by
  rw [fibSumIn, ← POVMIn.map_op, POVMIn.map_map]
  simp only [fullAnswerPrefix_introspectPair]

/-- The real refined stage marginal is at most `16η + 56|E|ε`.
The product form and old-prefix support are the current induction
invariant; the marginal estimate itself follows from actual game tests. -/
theorem introspect_adaptive_marginal [StarModule ℂ 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
    [StarProper ℬ]
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    {ε η : ℝ}
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
    (w : Bool) (hL : (L w).SupportedOn univ)
    (hS : IsPVMIn (MA (QuestionType.sample w, 0)).op)
    (hZ : ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2 ≤ η)
    (j : ℕ)
    (M : (y : ι → F) → Option ((ι → F) × A) →
      Matrix (stageRemaining (L w) j y → F) (stageRemaining (L w) j y → F) 𝒜)
    (hform : ∀ a, ((MA (QuestionType.introspect w, 0)).map introspectPair).op a =
      ∑ y, prefixResidualOp (L w) j y (M y a))
    (hsupport : ∀ y x a, (L w).outputPrefix j x ≠ y → M y (some (x, a)) = 0) :
    prefixStageMarginalError (L w) hL j Ξ
      (fun y => stageAnswerRefinement (L w) j y (M y)) ≤
      16 * η + 56 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hm := stageAnswerRefinement_marginal_le_reported (L w) hL j Ξ M
    (fun a => ((MA (QuestionType.introspect w, 0)).map introspectPair).op a)
    hform hsupport
  simp only [fullAnswerPrefix_introspect_marginal] at hm
  have hg := introspect_prefix_register_rigidity_alice E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail q hq w hL hS hZ (j + 1)
  calc
    _ ≤ _ := hm
    _ ≤ 2 * (8 * η + 28 * (TypeGraph.edges E X Z ℓ).card * ε) :=
      mul_le_mul_of_nonneg_left hg (by norm_num)
    _ = _ := by ring

end MIPRE.Introspection.TypedEstimates
end

end

/- MIPRE.Foundations.Introspection.StrategyReplacementErrors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The errors at unchanged questions survive adaptive replacement exactly

The replacement at the selected question is arbitrary. Every other question
is the concrete identity extension in the original register ordering.
Consequently the primitive Pauli estimates and the hiding and Read estimates
can be reused at the next induction stage without an additional error.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the old register state is the
register model `Ξ.reg I`, the new one the register model `(Ξ.expandA t₀).reg I` of the auxiliary
model extended by a first-player ancilla in the fixed state `t₀`. At an unchanged question the
registered replacement is the old measurement carried along the registered extension
`registeredExtend Ξ t₀` (`registeredExtendPOVM`), a local isometry taking the state to the state,
so every error is transported exactly. An honest register operator enters as `smulKron 1 J` and
is fixed by the extension (`registeredExtendOp_aOp`); the second player's operators are unchanged.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

section Generic
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]
variable {X I T A B : Type*}
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Fintype A] [Fintype B] [DecidableEq B]

theorem registeredReplacement_other_eq (MA : X → POVMIn A (Matrix I I 𝒜)) (q x : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) (hx : x ≠ q) :
    registeredReplacement MA q R x = registeredExtendPOVM (MA x) :=
  registeredReplacement_other MA q x R hx

/-- Outcome maps, including their malformed outcome, are transported exactly. -/
theorem registeredReplacement_other_map (MA : X → POVMIn A (Matrix I I 𝒜)) (q x : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) (hx : x ≠ q) (f : A → B) :
    (registeredReplacement MA q R x).map f = registeredExtendPOVM ((MA x).map f) := by
  rw [registeredReplacement_other_eq MA q x R hx, registeredExtendPOVM_map]

theorem registeredReplacement_samePartyError_other
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) (MA : X → POVMIn A (Matrix I I 𝒜)) (q x : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) (hx : x ≠ q) (f : A → B)
    (J : B → Matrix I I ℂ) :
    (∑ b, ((Ξ.expandA t₀).reg I).stateSqNorm
      (((registeredReplacement MA q R x).map f).op b - smulKron 1 (J b))) =
      ∑ b, (Ξ.reg I).stateSqNorm (((MA x).map f).op b - smulKron 1 (J b)) := by
  rw [registeredReplacement_other_map MA q x R hx f]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [registeredExtendPOVM_mats, ← registeredExtendOp_aOp, ← registeredExtendOp_sub,
    stateSqNorm_registeredExtendOp]

theorem registeredReplacement_crossError_other
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) (MA : X → POVMIn A (Matrix I I 𝒜)) (q x : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) (hx : x ≠ q) (f : A → B)
    (N : B → Matrix I I ℬ) :
    (∑ b, ((Ξ.expandA t₀).reg I).xSqNorm
      (((registeredReplacement MA q R x).map f).op b) (N b)) =
      ∑ b, (Ξ.reg I).xSqNorm (((MA x).map f).op b) (N b) := by
  rw [registeredReplacement_other_map MA q x R hx f]
  simp only [registeredExtendPOVM_mats, xSqNorm_registeredExtendOp]

omit [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] in
theorem registeredExtension_bobCrossError
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) (J : B → Matrix I I ℂ)
    (N : B → Matrix I I ℬ) :
    (∑ b, ((Ξ.expandA t₀).reg I).xSqNorm (smulKron 1 (J b)) (N b)) =
      ∑ b, (Ξ.reg I).xSqNorm (smulKron 1 (J b)) (N b) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← registeredExtendOp_aOp, xSqNorm_registeredExtendOp]

omit [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] in
theorem registeredExtension_bobSamePartyError
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) (N : B → Matrix I I ℬ) :
    (∑ b, ((Ξ.expandA t₀).reg I).snorm (((Ξ.expandA t₀).reg I).πB (N b)) ^ 2) =
      ∑ b, (Ξ.reg I).snorm ((Ξ.reg I).πB (N b)) ^ 2 := by
  simp only [snorm_bOp_registered_extVecA]

end Generic

namespace TypedEstimates
variable {PauliType PauliAnswer F ι κ A T : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A]
  [Fintype T] [DecidableEq T] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-! ### The first player's errors at the unchanged questions -/

section Alice
variable [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

theorem hidingAliceError_registeredReplacement
    (L : Bool → CL.CLFun F ι ℓ) (w v : Bool) (hL : (L w).SupportedOn univ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (R : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix T T (Matrix (ι → F) (ι → F) 𝒜)))
    (j : Fin ℓ) :
    hidingAliceError L w hL (Ξ.expandA t₀)
      (registeredReplacement MA (QuestionType.introspect v, 0) R) j =
      hidingAliceError L w hL Ξ MA j := by
  exact registeredReplacement_crossError_other Ξ t₀ MA _ _ R (by simp)
    (hidingCoarse (L w) j.val) (fun i => smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i))

theorem readAliceError_registeredReplacement
    (L : Bool → CL.CLFun F ι ℓ) (w v : Bool) (hL : (L w).SupportedOn univ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (R : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix T T (Matrix (ι → F) (ι → F) 𝒜)))
    (j : Fin ℓ) :
    readAliceError L w hL (Ξ.expandA t₀)
      (registeredReplacement MA (QuestionType.introspect v, 0) R) j =
      readAliceError L w hL Ξ MA j := by
  exact registeredReplacement_crossError_other Ξ t₀ MA _ _ R (by simp)
    (reportedDual (L w) j.val .read) (fun i => smulKron 1 (Honest.readDualOp (L w) j.val hL i))

/-- The primitive Alice Pauli estimate, for any fixed register ideal, is
unchanged when an Introspect question is replaced. -/
theorem pauliAliceError_registeredReplacement
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) (projectPauli : PauliAnswer → ι → F)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (R : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix T T (Matrix (ι → F) (ι → F) 𝒜)))
    (v : Bool) (p : PauliType) (q : κ → ZMod 2)
    (J : Option (ι → F) → Matrix (ι → F) (ι → F) ℂ) :
    (∑ z, ((Ξ.expandA t₀).reg (ι → F)).stateSqNorm
      (((registeredReplacement MA (QuestionType.introspect v, 0) R
        (QuestionType.pauli p, q)).map (pauliProjection projectPauli)).op z - smulKron 1 (J z))) =
    ∑ z, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.pauli p, q)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (J z)) := by
  exact registeredReplacement_samePartyError_other Ξ t₀ MA _ _ R (by simp)
    (pauliProjection projectPauli) J

end Alice

/-! ### The second player's errors on the extended state -/

section Bob
variable [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]

theorem hidingBobError_registeredExtension
    (L : Bool → CL.CLFun F ι ℓ) (w : Bool) (hL : (L w).SupportedOn univ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) :
    hidingBobError L w hL (Ξ.expandA t₀) MB j = hidingBobError L w hL Ξ MB j :=
  registeredExtension_bobCrossError Ξ t₀ (Honest.hideCoarseOp (L w) j.val hL)
    (fun i => ((MB (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)

theorem readBobError_registeredExtension
    (L : Bool → CL.CLFun F ι ℓ) (w : Bool) (hL : (L w).SupportedOn univ)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) :
    readBobError L w hL (Ξ.expandA t₀) MB j = readBobError L w hL Ξ MB j :=
  registeredExtension_bobCrossError Ξ t₀ (Honest.readDualOp (L w) j.val hL)
    (fun i => ((MB (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)).op i)

/-- The primitive Bob Pauli estimate is unchanged on the newly extended
state; Bob's actual family is literally retained. -/
theorem pauliBobError_registeredExtension
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) (projectPauli : PauliAnswer → ι → F)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (p : PauliType) (q : κ → ZMod 2)
    (J : Option (ι → F) → Matrix (ι → F) (ι → F) ℂ) :
    (∑ z, ((Ξ.expandA t₀).reg (ι → F)).snorm (((Ξ.expandA t₀).reg (ι → F)).πB
      (((MB (QuestionType.pauli p, q)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (J z))) ^ 2) =
    ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.pauli p, q)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (J z))) ^ 2 :=
  registeredExtension_bobSamePartyError Ξ t₀ _

end Bob

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryDecisionCompleteness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Completeness of the executable auxiliary predicate

The semantic acceptance relation implies executable acceptance on the
attained prefixes and original-answer cutoffs of the honest strategy.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryAnswer AuxiliaryProgram SourcePadding SourcePadding.Program
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]
variable {parameters : Parameters}

/-- The original answer component is bounded independently of register data. -/
def answerBound {Q : ℕ} (R : ℕ) : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr → Prop
  | .pair _ a | .read _ _ a => a.length ≤ R
  | _ => True

/-- Only Introspect endpoints claim a full source output. -/
def sourceOutput {Q : ℕ} (s : ℕ) : QuestionType P 7 →
    ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr → Prop
  | .inr (.introspect,_), .pair y _ => SourceCompiler.InSource s (CL.toBits y)
  | _, _ => True

theorem valid_bits {Q R : ℕ} (t : QuestionType P 7)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (hf : TypedPredicate.fits t a = true) (hb : answerBound R a) : Valid Q R t (bits a) := by
  rcases t with p | ⟨t,w⟩
  · cases a <;> simp_all [TypedPredicate.fits, Valid]
  · cases t <;> cases a <;> simp_all [TypedPredicate.fits, Valid, bits, answerBound,
      AnswerParser.pairValid, AnswerParser.tripleValid,
      AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _),
      AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _),
      CL.length_toBits]

/-- Every attained padded output has the required zero suffix. -/
theorem sourceOutput_of_attained {n Q : ℕ} (V : Verifier 7)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (y : Fin Q → CL.𝔽₂)
    (hy : ∃ x, (padded V hs w).eval x = y) :
    SourceCompiler.InSource (V.sampler.dim (2 ^ n)) (CL.toBits y) := by
  obtain ⟨x,rfl⟩ := hy
  rw [padded, depthFamily_eval (firstEmbedding hs) (sourceFamily V n) (by decide)
    (fun w => (V.sampler.cl_exactlyOn (2 ^ n) (Player.ofBool w)).supportedOn) w x]
  rw [family, CL.CLFun.eval_embed]
  exact ((source_bits_iff hs _ _).mpr rfl).1

theorem directed_cross_complete (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (x y : Fin Q → CL.𝔽₂) (a b : BitStr) (ha : a.length ≤ (2 ^ n)^lam)
    (hb : b.length ≤ (2 ^ n)^lam)
    (hx : SourceCompiler.InSource (V.sampler.dim (2 ^ n)) (CL.toBits x))
    (hy : SourceCompiler.InSource (V.sampler.dim (2 ^ n)) (CL.toBits y))
    (h : sourcePredicate V hs x y a b = true) :
    directed U X Z project (canonical V lam n Q ((2 ^ n)^lam) parameters
      (.inr (.introspect,false)) (.inr (.introspect,true))
      (bits (.pair x a)) (bits (.pair y b))) = true := by
  apply (directed_cross U X Z project V hV hn _ _).mpr
  constructor
  · simp only [SourceCompiler.GuardReady, SourceCompiler.inputDim, SourceCompiler.inputQ,
      SourceCompiler.inputR, SourceCompiler.inputIndex, SourceCompiler.inputLeft,
      SourceCompiler.inputRight, SourceCompiler.leftParts, SourceCompiler.rightParts,
      comp_apply, pair_apply, fst_apply, snd_apply, DynamicParser.pairParts_apply, bits,
      AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _)]
    exact ⟨hs,(hV.1 _ ((two_le_exp_index_iff n).mpr hn)).1,
      valid_bits (.inr (.introspect,false) : QuestionType P 7) (.pair x a) rfl ha,
      valid_bits (.inr (.introspect,true) : QuestionType P 7) (.pair y b) rfl hb,
      hx,hy,AnswerParser.pairBits_lt_outer _ _ hQ hR _ _ (CL.length_toBits _) ha,
      AnswerParser.pairBits_lt_outer _ _ hQ hR _ _ (CL.length_toBits _) hb⟩
  · simp only [SourceCompiler.leftParts, SourceCompiler.rightParts, comp_apply, pair_apply,
      SourceCompiler.inputQ, SourceCompiler.inputLeft, SourceCompiler.inputRight, fst_apply,
      snd_apply, DynamicParser.pairParts_apply, bits,
      AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _)]
    simpa only [sourcePredicate, decide_eq_true_eq, toBits_pull_first] using h

/-- Semantic auxiliary comparisons are executable on correctly tagged,
bounded answers whose queried prefixes are attained. -/
theorem directed_complete (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (π : BitStr → Fin Q → CL.𝔽₂) (t u : QuestionType P 7)
    (a b : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (hfa : TypedPredicate.fits t a = true) (hfb : TypedPredicate.fits u b = true)
    (ha : answerBound ((2 ^ n)^lam) a) (hb : answerBound ((2 ^ n)^lam) b)
    (hga : PrefixGuard.holds (padded V hs) t a) (hgb : PrefixGuard.holds (padded V hs) u b)
    (hsa : sourceOutput (V.sampler.dim (2 ^ n)) t a)
    (hsb : sourceOutput (V.sampler.dim (2 ^ n)) u b)
    (hp : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) =
        CL.toBits (π c))
    (h : AuxiliaryQuotient.directed (padded V hs) X Z π (sourcePredicate V hs) t u a b = true) :
    directed U X Z project
      (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) = true := by
  rw [directed_canonical]
  generalize htu : (t,u) = tu
  fun_cases route X Z tu
  case case2 => rfl
  case case4 => rfl
  case case6 => rfl
  case case8 => rfl
  case case10 => rfl
  case case12 => rfl
  case case14 => rfl
  all_goals rcases Prod.mk.inj htu with ⟨rfl,rfl⟩
  all_goals cases a <;> cases b <;> simp_all only [TypedPredicate.fits, Bool.false_eq_true]
  case case1.pauli.pair w a z b =>
    simp only [AuxiliaryQuotient.directed, ↓reduceIte, decide_eq_true_eq] at h
    have hp' := hp Z a (Or.inr rfl) rfl rfl
    simp only [bits] at hp'
    rw [h] at hp'
    have he := (directed_z_sample U X Z project V lam n Q ((2 ^ n)^lam) w a z b).mpr hp'
    simpa only [directed_canonical, route, bits, ↓reduceIte] using he
  case case3.pair.pair w y a z b =>
    simp only [AuxiliaryQuotient.directed, ↓reduceIte, decide_eq_true_eq] at h
    have he := (directed_sampling (parameters := parameters) U X Z project V hV hn hs hQ hR w y z a b).mpr ⟨ha,hb,h⟩
    simpa only [directed_canonical, route, bits, ↓reduceIte] using he
  case case5.pair.read w y a z zp b =>
    simp only [AuxiliaryQuotient.directed, ↓reduceIte, decide_eq_true_eq] at h
    have he := (directed_reading (parameters := parameters) U X Z project V lam n hQ hR w y z zp a b).mpr ⟨ha,hb,h⟩
    simpa only [directed_canonical, route, bits, ↓reduceIte] using he
  case case7.hide.read k w v hkv y yp x z zp a =>
    have hk : k.val = 6 := by omega
    simp only [AuxiliaryQuotient.directed, hkv.2, and_self, ↓reduceIte,
      decide_eq_true_eq] at h
    have hkFin : k = 6 := Fin.ext hk
    subst k
    have he := (directed_last (parameters := parameters) (R := (2 ^ n)^lam) U X Z project V hV hn hs v 6 hkv.2 y yp x z zp a).mpr
      ⟨hga,hgb,h⟩
    simpa only [directed_canonical, route, bits, hkv.2, and_self, ↓reduceIte] using he
  case case9.hide.hide k w j v hkv y yp x z zp r =>
    simp only [AuxiliaryQuotient.directed, hkv.2, and_self, ↓reduceIte,
      decide_eq_true_eq] at h
    have hgb' : ∃ a, ((padded V hs v).truncate (k.val+1)).eval a =
        (padded V hs v).outputPrefix (k.val+1) z := by
      rw [hkv.2]
      exact hgb
    have he := (directed_next (parameters := parameters) (R := (2 ^ n)^lam) U X Z project V hV hn hs v k j hkv.2 y yp x z zp r).mpr
      ⟨hga,hgb',h⟩
    simpa only [directed_canonical, route, bits, hkv.2, and_self, ↓reduceIte] using he
  case case11.pauli.hide p k w hpk a y yp x =>
    have hk : k = 0 := Fin.ext hpk.2
    subst k
    simp only [AuxiliaryQuotient.directed, Fin.val_zero, and_self, ↓reduceIte,
      decide_eq_true_eq] at h
    have he := (directed_first U X Z project V hV hn hs w (π a) y yp x a
      (hp X a (Or.inl rfl) rfl rfl)).mpr h
    simpa only [directed_canonical, route, bits, Fin.val_zero, and_self, ↓reduceIte] using he
  case case13.pair.pair x a y b =>
    have he := directed_cross_complete (parameters := parameters) U X Z project V hV hn hs hQ hR x y a b
      ha hb hsa hsb h
    simpa only [directed_canonical, route] using he

/-- The executable local scan is exactly the semantic prefix guard. -/
theorem prefixGuard_canonical (U : ClockedUniversalMachine) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (R : ℕ) (t u : QuestionType P 7)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr) (b : BitStr)
    (hf : TypedPredicate.fits t a = true) :
    prefixGuard U (canonical V lam n Q R parameters t u (bits a) b) = true ↔
      PrefixGuard.holds (padded V hs) t a := by
  change AuxiliaryPrefixGuard.program U
    (queryContext V lam n false 0 (0 : Fin Q → CL.𝔽₂),Q,t,bits a) = true ↔ _
  rcases t with p | ⟨t,w⟩
  · cases a <;> simp_all only [TypedPredicate.fits, Bool.false_eq_true]
    exact ⟨fun _ => trivial, fun _ => AuxiliaryPrefixGuard.program_pauli _ _ _ _ _⟩
  · cases t <;> cases a <;> simp_all only [TypedPredicate.fits, Bool.false_eq_true]
    case introspect.pair y a =>
      exact ⟨fun _ => trivial, fun _ => AuxiliaryPrefixGuard.program_introspect _ _ _ _ _⟩
    case sample.pair y a =>
      exact ⟨fun _ => trivial, fun _ => AuxiliaryPrefixGuard.program_sample _ _ _ _ _⟩
    case read.read y yp a =>
      exact AuxiliaryPrefixGuard.program_read U V hV hn hs false w 0 0 y yp a
    case hide.hide k y yp x =>
      exact AuxiliaryPrefixGuard.program_hide U V hV hn hs false w 0 0 y yp x k

/-- Both semantic orientations and their local guards pass the complete
executable auxiliary kernel on honest, bounded source outputs. -/
theorem guarded_complete (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (π : BitStr → Fin Q → CL.𝔽₂) (DP : P → P → BitStr → BitStr → Bool)
    (t u : QuestionType P 7) (a b : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (ha : answerBound ((2 ^ n)^lam) a) (hb : answerBound ((2 ^ n)^lam) b)
    (hga : PrefixGuard.holds (padded V hs) t a) (hgb : PrefixGuard.holds (padded V hs) u b)
    (hsa : sourceOutput (V.sampler.dim (2 ^ n)) t a)
    (hsb : sourceOutput (V.sampler.dim (2 ^ n)) u b)
    (hpa : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) =
        CL.toBits (π c))
    (hpb : ∀ p c, (p = X ∨ p = Z) → u = .inl p → b = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters u t (bits b) (bits a)) =
        CL.toBits (π c))
    (h : AuxiliaryQuotient.check (padded V hs) X Z π (sourcePredicate V hs) DP t u a b = true) :
    guarded U X Z project
      (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) = true := by
  simp only [AuxiliaryQuotient.check, Bool.and_eq_true] at h
  have hfa := h.1.1.1.1.1
  have hfb := h.1.1.1.1.2
  apply (guarded_iff U X Z project _).mpr
  refine ⟨(prefixGuard_canonical U V hV hn hs _ t u a (bits b) hfa).mpr hga,
    (prefixGuard_canonical U V hV hn hs _ u t b (bits a) hfb).mpr hgb, ?_⟩
  apply (check_iff U X Z project _).mpr
  refine ⟨(format_canonical V lam n Q _ t u _ _).mpr (valid_bits t a hfa ha),
    (format_canonical V lam n Q _ u t _ _).mpr (valid_bits u b hfb hb), ?_,
    directed_complete U X Z project V hV hn hs hQ hR π t u a b hfa hfb ha hb hga hgb
      hsa hsb hpa h.1.2,
    directed_complete U X Z project V hV hn hs hQ hR π u t b a hfb hfa hb ha hgb hga
      hsb hsa hpb h.2⟩
  intro htu
  change t = u at htu
  subst u
  have he := h.1.1.1.2
  simp only [↓reduceIte] at he
  by_cases hab : a = b
  · exact congrArg bits hab
  · simp only [hab, decide_false, Bool.false_eq_true] at he

end MIPRE.Introspection.AuxiliaryDecision
end

end

/- MIPRE.Foundations.Introspection.VerifierSourceGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # The bounded verifier as the source of introspection

The semantic source game has exactly the verifier's distribution and decision
predicate. Padding preserves perfect PCC strategies and can be removed from
the soundness conclusion without any additional error.

Stated in a value model (Phase 4 of `planning/mipco-track.md`): removing the padding loses no value
in every value model approached by the projective strategies of the models it dominates
(`ValueModel.ProjApprox`), `val*` (`ValueModel.tensor_projApprox`) and `ω_co` among them.
-/

noncomputable section
namespace MIPRE.Introspection.VerifierSource
open CL Classical AuxiliaryProgram SourcePadding SourcePadding.Program

def predicate (V : Verifier 7) (n B : ℕ) :
    V.Questions (2^n) → V.Questions (2^n) → Verifier.Answers B → Verifier.Answers B → Bool :=
  fun x y a b => decide (V.decider.Accepts (2^n) (toBits x) (toBits y) a.val b.val)

theorem sourceGame_eq (V : Verifier 7) (n B : ℕ) :
    Honest.sourceGame (sourceFamily V n) (predicate V n B) = V.game (2^n) B := by
  unfold Honest.sourceGame SampledGame.game Verifier.game
  congr 1
  funext x y
  exact sampled_dist_eq_clDist _ _ x y

def paddedPredicate {n Q : ℕ} (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ Q) (B : ℕ) :
    (Fin Q → 𝔽₂) → (Fin Q → 𝔽₂) → Verifier.Answers B → Verifier.Answers B → Bool :=
  fun x y a b => AuxiliaryDecision.sourcePredicate V hs x y a.val b.val

/-- Canonical registers contain the entire original question space. -/
theorem dimension_le_registerBits {c lam n : ℕ} (hc : 2 ≤ c) (V : Verifier 7)
    (hV : V.IsBounded lam) (hn : 1 ≤ n) :
    V.sampler.dim (2^n) ≤ SourceCompiler.registerBits c lam n := by
  have hs := (hV.1 (2^n) ((two_le_exp_index_iff n).mpr hn)).1
  have hR := PauliSamplerParameters.originalBound_three_le_registerBits hc lam n
  rw [SourceCompiler.originalBound_eq] at hR
  omega

/-- The padded source retains a perfect PCC strategy. -/
theorem padded_hasPerfectPCC {n Q B : ℕ} (V : Verifier 7)
    (hs : V.sampler.dim (2^n) ≤ Q) (h : V.HasPerfectPCC (2^n) B) :
    ∃ R : SyncStrategy (Honest.sourceGame (AuxiliaryDecision.padded V hs)
        (paddedPredicate V hs B)).doubled,
      R.IsPCC ∧ R.value = 1 := by
  have hsrc : ∃ R : SyncStrategy (Honest.sourceGame (sourceFamily V n) (predicate V n B)).doubled,
      R.IsPCC ∧ R.value = 1 := by
    rw [sourceGame_eq]
    exact h
  obtain ⟨R,hR,hv⟩ := hsrc
  obtain ⟨S,hS,hvS,_⟩ := SourcePadding.exists_perfectPCC (firstEmbedding hs)
    (sourceFamily V n) (predicate V n B) R hR hv
  have he : Honest.sourceGame (AuxiliaryDecision.padded V hs) (paddedPredicate V hs B) =
      Honest.sourceGame (SourcePadding.family (firstEmbedding hs) (sourceFamily V n))
        (SourcePadding.decider (firstEmbedding hs) (predicate V n B)) :=
    SourcePadding.sourceGame_depthFamily (firstEmbedding hs) (sourceFamily V n)
      (predicate V n B) (by decide) (fun w => (V.sampler.cl_exactlyOn _ _).supportedOn)
  rw [he]
  exact ⟨S,hS,hvS⟩

/-- Removing the padded coordinates loses no source-game value, in every value model approached by
the projective strategies of the models it dominates. -/
theorem padded_quantumValue_le {n Q B : ℕ} (V : Verifier 7)
    (hs : V.sampler.dim (2^n) ≤ Q) {ω : ValueModel} (hω : ω.ProjApprox) :
    ω.val (Honest.sourceGame (AuxiliaryDecision.padded V hs)
      (paddedPredicate V hs B)) ≤ V.val ω (2^n) B := by
  have h := SourcePadding.quantumValue_depthFamily_le (firstEmbedding hs)
    (sourceFamily V n) (predicate V n B) hω (by decide)
    (fun w => (V.sampler.cl_exactlyOn _ _).supportedOn)
  rw [sourceGame_eq] at h
  exact h

end MIPRE.Introspection.VerifierSource

end
end

/- MIPRE.Foundations.Introspection.AdaptiveGameStage -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # An adaptive dilation from the actual parsed game tests

The three mixing errors are derived from the current game's failure,
primitive Z extraction, and the fixed hiding approximation. Deterministic
answer refinement retains all malformed mass. The common-ancilla residual
projectors are then constructed by the proved mixing and dilation theorem.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the product form is one of
POVMs in the matrices over the remaining registers with entries in its first algebra, and the
common ancilla is the dilation ancilla `DilationAncilla _ K` of `exists_adaptive_prefix_dilation`,
whose size `K` the theorem returns.
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

variable
  (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)
  (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
  (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
  (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
  {ε η δ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
  (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
  (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
  (w : Bool) (hL : (L w).SupportedOn univ) (j : Fin ℓ)
  (hSA : IsPVMIn (MA (QuestionType.sample w, 0)).op)
  (hSB : IsPVMIn (MB (QuestionType.sample w, 0)).op)
  (hZ : ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
    (((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z -
      smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2 ≤ η)
  (hHide : IsPVMIn (MA (QuestionType.hide w j, 0)).op)
  (hRead : IsPVMIn (MB (QuestionType.read w, 0)).op)
  (hfine : ∑ i, (Ξ.reg (ι → F)).xSqNorm
    (((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
    (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i)) ≤ δ)
  (M : (y : ι → F) → POVMIn (Option ((ι → F) × A))
    (Matrix (stageRemaining (L w) j.val y → F) (stageRemaining (L w) j.val y → F) 𝒜))
  (hform : ∀ a, ((MA (QuestionType.introspect w, 0)).map introspectPair).op a =
    ∑ y, prefixResidualOp (L w) j.val y ((M y).op a))
  (hsupport : ∀ y x a, (L w).outputPrefix j.val x ≠ y → (M y).op (some (x, a)) = 0)

include hΞ hε hη hδ hfail hq hSA hSB hZ hHide hRead hfine hform hsupport

/-- All three errors required by mixing follow from the actual tests and
the current structural prefix invariant, under one explicit budget. -/
theorem introspect_refined_stage_bounds :
    let budget := adaptiveStageBudget (ℓ - j.val)
      ((TypeGraph.edges E X Z ℓ).card * ε) η δ
    let R := fun y p => (stageAnswerRefinementPOVM (L w) j.val y (M y)).op p
    prefixStageMarginalError (L w) hL j.val Ξ R ≤ budget ∧
    prefixStageCommutatorError (L w) hL j.val Ξ R
      (fun _ => wZ) (fun _ => LinearMap.id) ≤ budget ∧
    prefixStageCommutatorError (L w) hL j.val Ξ R
      (fun _ => wX) (fun y => CL.lperp (coordinateLinear (CLChecks.stageLinear (L w) j.val y)))
      ≤ budget := by
  dsimp only
  simp only [stageAnswerRefinementPOVM_mats]
  have he : 0 ≤ (TypeGraph.edges E X Z ℓ).card * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hm := introspect_adaptive_marginal E X Z P L projectPauli D DP Ξ hΞ MA MB
    hfail q hq w hL hSA hZ j.val (fun y a => (M y).op a) hform hsupport
  have hz := introspect_adaptiveZ_commutator E X Z P L projectPauli D DP Ξ hΞ MA MB
    hfail q hq w hSB hZ hL j.val (fun y a => (M y).op a) hform
  have hx := introspect_adaptiveX_commutator E X Z P L projectPauli D DP Ξ hΞ MA MB
    hfail w hL j hHide hRead hfine (fun y a => (M y).op a) hform
  refine ⟨hm.trans ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using marginal_le_adaptiveStageBudget (ℓ - j.val) he hη hδ
  · rw [stageAnswerRefinement_commutator]
    apply hz.trans
    simpa only [mul_assoc] using
      (Z_le_adaptiveStageBudget (z := η) (ℓ - j.val) he hδ)
  · rw [stageAnswerRefinement_commutator]
    apply hx.trans
    simpa only [mul_assoc] using
      (X_le_adaptiveStageBudget (h := δ) (ℓ - j.val) he hη)

-- The structural `DecidableEq` instance of the dilation ancilla over the option-valued answer
-- alphabet exceeds the default instance size; with it, the statement's instance is the one
-- `exists_adaptive_prefix_dilation` produces.
set_option synthInstance.maxSize 512 in
/-- Actual game tests construct the common-ancilla adaptive projectors.
Only the current prefix product form and its answer support are structural
inputs; none of the three analytic mixing estimates is assumed. -/
theorem exists_game_adaptive_prefix_dilation
    (hM : ∀ y, IsPVMIn (M y).op)
    (hsmall : adaptiveStageBudget (ℓ - j.val)
      ((TypeGraph.edges E X Z ℓ).card * ε) η δ ≤ 1) :
    ∃ (K : ℕ) (R : AdaptiveDilationFamily (L w) j.val 𝒜
        (DilationAncilla (Option ((ι → F) × A)) K) (Option ((ι → F) × A)))
      (hR : ∀ y z, IsPVMIn (R y z)),
      (∑ p, ((Ξ.reg (ι → F)).expandA
          (Sum.inl (none, 0) : DilationAncilla (Option ((ι → F) × A)) K)).stateSqNorm
        ((diagonal fun _ => (adaptiveOldJointPOVM (L w) hL j.val
          (fun y => stageAnswerRefinementPOVM (L w) j.val y (M y))).op p) -
            (adaptiveReplacementPOVM (L w) hL j.val R hR).op p)) ≤
        2 * Real.sqrt (56 * Real.sqrt (adaptiveStageBudget (ℓ - j.val)
          ((TypeGraph.edges E X Z ℓ).card * ε) η δ)) := by
  have hb := introspect_refined_stage_bounds E X Z P L projectPauli D DP Ξ hΞ MA MB
    hε hη hδ hfail q hq w hL j hSA hSB hZ hHide hRead hfine M hform hsupport
  have hb0 := adaptiveStageBudget_nonneg (ℓ - j.val)
    (mul_nonneg (Nat.cast_nonneg (TypeGraph.edges E X Z ℓ).card) hε) hη hδ
  obtain ⟨K, R, hR, hd⟩ := exists_adaptive_prefix_dilation Ξ (L w) hL j.val hΞ
    (none : Option ((ι → F) × A))
    (fun y => stageAnswerRefinementPOVM (L w) j.val y (M y))
    (fun y => stageAnswerRefinementPOVM_isPVM (L w) j.val y (M y) (hM y))
    hb0 hsmall hb.1 hb.2.1 hb.2.2
  exact ⟨K, R, hR, adaptiveReplacement_distance Ξ (L w) hL j.val _ _ R hR hd⟩

end MIPRE.Introspection.TypedEstimates
end

end

/- MIPRE.Foundations.Introspection.AdaptiveSelectedMeasurement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual selected measurement before an adaptive replacement

The local updating decoder recovers the old option-valued measurement on
each prefix branch. Reassembly therefore recovers the full ambient option
measurement. Canonicalization turns this into exactly the raw selected
measurement required by the quantitative replacement theorem. No malformed
effect is assumed to vanish.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the residual measurements are
POVMs of block matrices over the remaining coordinates of each prefix with entries in an ordered
`⋆`-algebra `𝒜`, and the old joint measurement `adaptiveOldJointPOVM` and the selected measurement
are POVMs in `Matrix (ι → F) (ι → F) 𝒜`, the first player's algebra of the register model
`Ξ.reg (ι → F)`. The product form is an identity of operators `.op`. The old joint measurement no
longer carries a projectivity proof, so the recovery identities hold for any residual POVMs and
take no projectivity hypothesis (the matrix versions needed one only to build that proof). The
replacement `R` is a POVM in `Matrix T T (Matrix (ι → F) (ι → F) 𝒜)`, as in
`registeredReplacement`.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {F ι A B C : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- A dependent answer decoder commutes with the concrete prefix assembly. -/
theorem adaptiveOldJointPOVM_map_mats (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × B)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (f : AdaptiveStageAnswer P k B → C) (c : C) :
    ((adaptiveOldJointPOVM P hP k M).map f).op c =
      ∑ y, prefixResidualOp P k y (((M y).map (fun p => f ⟨y, p⟩)).op c) := by
  simp only [adaptiveOldJointPOVM, POVMIn.map_op, prefixResidualPOVM_op,
    Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro y _
  rw [prefixResidualOp_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : f ⟨y, p⟩ = c
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp, prefixResidualOp, smulKron_zero_left, map_zero]

/-- Decoding the refined actual joint measurement recovers the complete
old option-valued POVM, including its malformed effect. -/
theorem adaptiveRefinedJoint_decode (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → POVMIn (Option ((ι → F) × A))
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (hform : ∀ a, N.op a = ∑ y, prefixResidualOp P k y ((M y).op a))
    (hsupport : ∀ y x a, P.outputPrefix k x ≠ y → (M y).op (some (x, a)) = 0) :
    (adaptiveOldJointPOVM P hP k
      (fun y => stageAnswerRefinementPOVM P k y (M y))).map
        (fun p => stageAnswerDecode P k p.1 p.2.1 p.2.2) = N := by
  apply POVMIn.ext'
  intro a
  trans ∑ y, prefixResidualOp P k y
    (((stageAnswerRefinementPOVM P k y (M y)).map
      (fun p => stageAnswerDecode P k y p.1 p.2)).op a)
  · exact adaptiveOldJointPOVM_map_mats P hP k
      (fun y => stageAnswerRefinementPOVM P k y (M y))
      (fun p => stageAnswerDecode P k p.1 p.2.1 p.2.2) a
  · have hlocal (y : ι → F) :
        (stageAnswerRefinementPOVM P k y (M y)).map
          (fun p => stageAnswerDecode P k y p.1 p.2) = M y :=
      stageAnswerRefinementPOVM_decode_recover hP k y (M y) (hsupport y)
    simp only [hlocal]
    exact (hform a).symm

/-- The same exact recovery uses only the advanced prefix and the retained
answer, which is the decoder interface of the next-strategy theorem. -/
theorem adaptiveRefinedJoint_next_decode (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → POVMIn (Option ((ι → F) × A))
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (hform : ∀ a, N.op a = ∑ y, prefixResidualOp P k y ((M y).op a))
    (hsupport : ∀ y x a, P.outputPrefix k x ≠ y → (M y).op (some (x, a)) = 0) :
    (adaptiveOldJointPOVM P hP k
      (fun y => stageAnswerRefinementPOVM P k y (M y))).map
        (fun p => nextOptionDecoder P k (advanceStageAnswer P k p)) = N := by
  simp only [nextOptionDecoder_advanceStageAnswer hP]
  exact adaptiveRefinedJoint_decode P hP k M N hform hsupport

variable {PauliType PauliAnswer κ T : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]

/-- The raw normalized Introspect POVM is exactly the refined old joint
PVM followed by the actual updating decoder and raw-answer restoration. -/
theorem canonicalizeIntro_adaptive_selected (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (w : Bool)
    (M : (y : ι → F) → POVMIn (Option ((ι → F) × A))
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (hform : ∀ a, ((MA (QuestionType.introspect w, 0)).map
      TypedEstimates.introspectPair).op a =
        ∑ y, prefixResidualOp P k y ((M y).op a))
    (hsupport : ∀ y x a, P.outputPrefix k x ≠ y → (M y).op (some (x, a)) = 0) :
    canonicalizeIntro MA w (QuestionType.introspect w, 0) =
      (adaptiveOldJointPOVM P hP k
        (fun y => stageAnswerRefinementPOVM P k y (M y))).map
          (fun p => restoreIntroAnswer (nextOptionDecoder P k (advanceStageAnswer P k p))) := by
  rw [canonicalizeIntro_factor]
  have hd := adaptiveRefinedJoint_next_decode P hP k M
    ((MA (QuestionType.introspect w, 0)).map TypedEstimates.introspectPair) hform hsupport
  rw [← hd, POVMIn.map_map]

/-- Canonicalization at the selected question is overwritten by the actual
replacement. All other old questions are retained identically. -/
theorem registeredReplacement_canonicalizeIntro
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (w : Bool)
    (R : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix T T (Matrix (ι → F) (ι → F) 𝒜))) :
    registeredReplacement (canonicalizeIntro MA w) (QuestionType.introspect w, 0) R =
      registeredReplacement MA (QuestionType.introspect w, 0) R := by
  funext q
  by_cases hq : q = (QuestionType.introspect w, 0)
  · subst q
    simp only [registeredReplacement_at]
  · rw [registeredReplacement_other (canonicalizeIntro MA w) _ q R hq,
      registeredReplacement_other MA _ q R hq, canonicalizeIntro_other MA w q hq]

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveInductionInvariant -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The structural invariant used by the actual Introspect induction

The invariant records a projective residual measurement on the actual
remaining register, its exact ambient reconstruction, and support of every
valid reported answer. Malformed answers remain part of the measurement.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the measurements are POVMs in
the matrices over the registers with entries in an algebra `𝒜`, the first player's algebra of the
auxiliary model, which grows by an ancilla from one stage to the next.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- The concrete prefix invariant, including the support needed to recover
the selected measurement after deterministic answer refinement. -/
structure IntroPrefixInvariant (P : CL.CLFun F ι ℓ) (k : ℕ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜)) where
  residual : (y : ι → F) →
    POVMIn (Option ((ι → F) × A)) (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
  projective : ∀ y, IsPVMIn (residual y).op
  form : ∀ a, N.op a = ∑ y, prefixResidualOp P k y ((residual y).op a)
  support : ∀ y x a, P.outputPrefix k x ≠ y → (residual y).op (some (x, a)) = 0

/-- Every projective full-answer measurement supplies the initial
invariant on its original auxiliary space. -/
def initialIntroPrefixInvariant (P : CL.CLFun F ι ℓ)
    (N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜))
    (hN : IsPVMIn N.op) : IntroPrefixInvariant P 0 N where
  residual := initialResidualPOVM P N
  projective := initialResidualPOVM_isPVM P N hN
  form := initialResidualPOVM_reassembly P N
  support := initialResidualPOVM_some_support P N

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveInductionStep -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # A successor of the actual Introspect induction

The current game's tests construct the replacement. Canonicalization and
decoder recovery discharge the selected-measurement identity, and decoding
gives the next structural invariant. The fixed hiding and primitive Z
errors can be reused on the enlarged auxiliary space.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the register state is the
register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, and the successor lives on the
register model `(Ξ.expandA t₀).reg (ι → F)` of its one-sided extension by the dilation ancilla
`DilationAncilla (Option ((ι → F) × A)) K` in its fixed state `t₀ = inl (none, 0)`. The size `K`
is chosen by the dilation (`exists_game_adaptive_prefix_dilation`), so the successor theorem
returns it. The successor family is the registered replacement, a family of POVMs in
`Matrix (ι → F) (ι → F) (Matrix T T 𝒜)`, and its invariant is the decoded next-prefix invariant
over that algebra. The primitive Z errors of both players (`introAliceZError`, defined here next
to `introBobZError`) and their hiding errors are transported exactly to the extended model
(`StrategyReplacementErrors`); the successor theorem records these equalities for the iteration.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

section Successor
variable [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The actual question-indexed family after inserting the decoded
replacement, with the original family retained at every other question. -/
def introSuccessorFamily (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (w : Bool)
    (R : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hR : ∀ y z, IsPVMIn (R y z)) :
    CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) (Matrix T T 𝒜)) :=
  registeredReplacement MA (QuestionType.introspect w, 0)
    ((adaptiveReplacementPOVM P hP k R hR).map
      (fun p => restoreIntroAnswer (nextOptionDecoder P k (advanceStageAnswer P k p))))

theorem introSuccessorFamily_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (w : Bool)
    (R : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hR : ∀ y z, IsPVMIn (R y z))
    (hMA : ∀ q, IsPVMIn (MA q).op)
    (q : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    IsPVMIn (introSuccessorFamily P hP k MA w R hR q).op :=
  registeredReplacement_isPVM _ _ _ hMA
    (POVMIn.isPVMIn_map (adaptiveReplacementPOVM_isPVM P hP k R hR) _) q

/-- The returned raw selected measurement carries the complete next
option-valued product form, including valid-answer support. -/
def introSuccessorInvariant (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (w : Bool)
    (R : AdaptiveDilationFamily P k 𝒜 T (Option ((ι → F) × A)))
    (hR : ∀ y z, IsPVMIn (R y z)) :
    IntroPrefixInvariant P (k + 1)
      ((introSuccessorFamily P hP k MA w R hR (QuestionType.introspect w, 0)).map
        TypedEstimates.introspectPair) where
  residual := nextPrefixDecodedPOVM P hP k none R hR (nextOptionDecoder P k)
  projective := nextPrefixDecodedPOVM_option_isPVM P hP k R hR
  form := registeredReplacement_nextOption_mats P hP k R hR MA (QuestionType.introspect w, 0)
  support := nextPrefixDecodedPOVM_some_support P hP k R hR

end Successor

namespace TypedEstimates

section Bob
variable [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]

/-- The primitive Bob-Z error in the common register model. -/
def introBobZError (projectPauli : PauliAnswer → ι → F) (Z : PauliType)
    (q : κ → ZMod 2) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) : ℝ :=
  ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
    (((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z -
      smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2

/-- The primitive Bob-Z error is unchanged by a first-player ancilla in a fixed state. -/
theorem introBobZError_extVecA {T : Type*} [Fintype T] [DecidableEq T]
    (projectPauli : PauliAnswer → ι → F) (Z : PauliType)
    (q : κ → ZMod 2) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) :
    introBobZError projectPauli Z q (Ξ.expandA t₀) MB =
      introBobZError projectPauli Z q Ξ MB :=
  pauliBobError_registeredExtension Ξ t₀ projectPauli MB Z q (readout some)

end Bob

section Alice
variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- Alice's primitive computational-basis error, with malformed Pauli
answers kept as the separate option outcome. -/
def introAliceZError (projectPauli : PauliAnswer → ι → F) (Z : PauliType)
    (q : κ → ZMod 2) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) : ℝ :=
  ∑ z, (Ξ.reg (ι → F)).stateSqNorm
    (((MA (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z -
      smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))

end Alice

variable [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]

-- The structural `DecidableEq` instance of the dilation ancilla over the option-valued answer
-- alphabet exceeds the default instance size; with it, the statement's instance is the one
-- `exists_game_adaptive_prefix_dilation` produces.
set_option synthInstance.maxSize 512 in
/-- The actual current tests produce a projective next family and its
complete prefix invariant. No selected-measurement or mixing-error bound
is assumed: those are derived from the supplied current invariant. The
primitive Z errors and the hiding errors of both players are unchanged on
the extended model. -/
theorem exists_intro_successor
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op)
    (hMB : ∀ q, IsPVMIn (MB q).op)
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
    (w : Bool) (hL : (L w).SupportedOn univ) (j : Fin ℓ)
    (I : IntroPrefixInvariant (L w) j.val
      ((MA (QuestionType.introspect w, 0)).map introspectPair))
    {ε η δ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (hZ : introBobZError projectPauli Z q Ξ MB ≤ η)
    (hhide : hidingAliceError L w hL Ξ MA j ≤ δ)
    (hsmall : adaptiveStageBudget (ℓ - j.val)
      ((TypeGraph.edges E X Z ℓ).card * ε) η δ ≤ 1) :
    ∃ (K : ℕ) (MA' : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
        POVMIn (ParsedAnswer (ι → F) A PauliAnswer)
          (Matrix (ι → F) (ι → F) (Matrix (DilationAncilla (Option ((ι → F) × A)) K)
            (DilationAncilla (Option ((ι → F) × A)) K) 𝒜)))
      (_ : IntroPrefixInvariant (L w) (j.val + 1)
        ((MA' (QuestionType.introspect w, 0)).map introspectPair)),
      (∀ t, IsPVMIn (MA' t).op) ∧
      1 - ((Ξ.expandA (Sum.inl (none, 0) : DilationAncilla (Option ((ι → F) × A)) K)).reg
          (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA' MB ≤
        ε + adaptiveStepLoss (adaptiveStageBudget (ℓ - j.val)
          ((TypeGraph.edges E X Z ℓ).card * ε) η δ) ∧
      (∀ t, t ≠ (QuestionType.introspect w, 0) → MA' t = registeredExtendPOVM (MA t)) ∧
      (∀ i : Fin ℓ, hidingAliceError L w hL
        (Ξ.expandA (Sum.inl (none, 0) : DilationAncilla (Option ((ι → F) × A)) K)) MA' i =
          hidingAliceError L w hL Ξ MA i) ∧
      introAliceZError projectPauli Z q
          (Ξ.expandA (Sum.inl (none, 0) : DilationAncilla (Option ((ι → F) × A)) K)) MA' =
        introAliceZError projectPauli Z q Ξ MA ∧
      introBobZError projectPauli Z q
          (Ξ.expandA (Sum.inl (none, 0) : DilationAncilla (Option ((ι → F) × A)) K)) MB =
        introBobZError projectPauli Z q Ξ MB ∧
      (∀ i : Fin ℓ, hidingBobError L w hL
        (Ξ.expandA (Sum.inl (none, 0) : DilationAncilla (Option ((ι → F) × A)) K)) MB i =
          hidingBobError L w hL Ξ MB i) := by
  obtain ⟨K, R, hR, hd⟩ := exists_game_adaptive_prefix_dilation E X Z P L projectPauli D DP
    Ξ hΞ MA MB hε hη hδ hfail q hq w hL j
    (hMA _) (hMB _) hZ (hMA _) (hMB _) hhide
    I.residual I.form I.support I.projective hsmall
  let t₀ : DilationAncilla (Option ((ι → F) × A)) K := Sum.inl (none, 0)
  let J := adaptiveOldJointPOVM (L w) hL j.val
    (fun y => stageAnswerRefinementPOVM (L w) j.val y (I.residual y))
  let N := adaptiveReplacementPOVM (L w) hL j.val R hR
  let f := fun p : AdaptiveStageAnswer (L w) j.val (Option ((ι → F) × A)) =>
    restoreIntroAnswer (PauliAnswer := PauliAnswer)
      (nextOptionDecoder (L w) j.val (advanceStageAnswer (L w) j.val p))
  have hselected : canonicalizeIntro MA w (QuestionType.introspect w, 0) = J.map f :=
    canonicalizeIntro_adaptive_selected (L w) hL j.val MA w I.residual I.form I.support
  have hv := replaceExtended_value (Ξ.reg (ι → F)) (parsedGame E X Z P L projectPauli D DP)
    (by rw [BipartiteModel.norm_reg_ψ, hΞ]) t₀ (canonicalizeIntro MA w) MB
    (QuestionType.introspect w, 0) J N f hselected
    (adaptiveOldJointPOVM_isPVM (L w) hL j.val _
      (fun y => stageAnswerRefinementPOVM_isPVM (L w) j.val y (I.residual y) (I.projective y)))
    (adaptiveReplacementPOVM_isPVM _ _ _ R hR) hMB hd
  rw [← registeredReplacement_value_eq Ξ (parsedGame E X Z P L projectPauli D DP)
      t₀ (canonicalizeIntro MA w) MB (QuestionType.introspect w, 0) (N.map f),
    canonicalizeIntro_value, registeredReplacement_canonicalizeIntro] at hv
  refine ⟨K, introSuccessorFamily (L w) hL j.val MA w R hR,
    introSuccessorInvariant (L w) hL j.val MA w R hR,
    introSuccessorFamily_isPVM (L w) hL j.val MA w R hR hMA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hloss := (abs_sub_le_iff.mp hv).1
    change 1 - ((Ξ.expandA t₀).reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP)
      (registeredReplacement MA (QuestionType.introspect w, 0) (N.map f)) MB ≤ _
    unfold adaptiveStepLoss
    linarith
  · intro t ht
    exact registeredReplacement_other_eq MA (QuestionType.introspect w, 0) t (N.map f) ht
  · intro i
    exact hidingAliceError_registeredReplacement L w w hL Ξ t₀ MA (N.map f) i
  · exact pauliAliceError_registeredReplacement Ξ t₀ projectPauli MA (N.map f) w Z q
      (readout some)
  · exact introBobZError_extVecA projectPauli Z q Ξ t₀ MB
  · intro i
    exact hidingBobError_registeredExtension L w hL Ξ t₀ MB i

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveInductionIteration -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Finite iteration of the actual Alice Introspect replacement

Starting with the original projective family, each successor is constructed from the current
game's tests. The numerical inverse threshold discharges every smallness premise. All other
questions retain their extensions, and all fixed hiding errors and both primitive Z errors are
preserved exactly; the second player's hiding errors in both roles.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`). Each stage adjoins to the
first player an ancilla register whose size the Kraus–Halmos dilation chooses
(`exists_intro_successor`), so the model changes type from one stage to the next: the iterated
model is a model over the second player's algebra, packed with its algebras (`ModelOver`). Every
POVM strategy of it reduces to one of the original model (`BipartiteModel.POVMReduces`), which is
how a value model dominating the original model dominates it. The matrix version's explicit
carrier `introIterationAux`, state `introIterationState` and repeated extension
`introIterationExtend` have no counterpart: the iterated model carries them.
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates
open Finset Matrix Classical
set_option linter.unusedSectionVars false

universe u v

variable {PauliType PauliAnswer κ : Type*} {F ι A : Type}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

-- The dilation ancilla's instances exceed the default synthesis size (`AdaptiveGameStage`).
set_option synthInstance.maxSize 512 in
/-- A concrete projective strategy family exists after every finite Alice
stage, in a model reducing to the original one. The original primitive bounds and explicit
positive threshold suffice; no future structural invariant, future error bound, or
stage-smallness conclusion is assumed. The full option-valued invariant includes malformed
answers and the support of all valid answers. -/
theorem exists_intro_iteration
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
    (w : Bool) (hL : (L w).SupportedOn univ)
    {initial η δ : ℝ} (hi0 : 0 ≤ initial) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤
      initial)
    (hZ : introBobZError projectPauli Z q Ξ MB ≤ η)
    (hhide : ∀ j : Fin ℓ, hidingAliceError L w hL Ξ MA j ≤ δ)
    (hi : initial ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ)
    (hη : η ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ)
    (hδ : δ ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ)
    (n : ℕ) (hn : n ≤ ℓ) :
    ∃ (N : ModelOver.{u, v} ℬ)
      (MN : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
        POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) N.𝒜))
      (_ : IntroPrefixInvariant (L w) n
        ((MN (QuestionType.introspect w, 0)).map introspectPair)),
      ‖N.Ξ.ψ‖ = 1 ∧ (∀ t, IsPVMIn (MN t).op) ∧
      1 - (N.Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MN MB ≤
        adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card η δ initial n ∧
      introAliceZError projectPauli Z q N.Ξ MN = introAliceZError projectPauli Z q Ξ MA ∧
      introBobZError projectPauli Z q N.Ξ MB = introBobZError projectPauli Z q Ξ MB ∧
      (∀ j : Fin ℓ, hidingAliceError L w hL N.Ξ MN j = hidingAliceError L w hL Ξ MA j) ∧
      (∀ (w' : Bool) (hL' : (L w').SupportedOn univ) (j : Fin ℓ),
        hidingBobError L w' hL' N.Ξ MB j = hidingBobError L w' hL' Ξ MB j) ∧
      N.Ξ.POVMReduces Ξ := by
  induction n with
  | zero =>
      exact ⟨ModelOver.of Ξ, MA, initialIntroPrefixInvariant (L w)
        ((MA (QuestionType.introspect w, 0)).map introspectPair)
        (POVMIn.isPVMIn_map (hMA _) _), hΞ, hMA, hfail, rfl, rfl, fun _ => rfl,
        fun _ _ _ => rfl, BipartiteModel.POVMReduces.refl Ξ⟩
  | succ n ih =>
      have hn' : n ≤ ℓ := (Nat.le_succ n).trans hn
      obtain ⟨N, MN, IN, hNψ, hMN, hfailN, hzAN, hzBN, hhideN, hhideBN, hredN⟩ := ih hn'
      let j : Fin ℓ := ⟨n, by omega⟩
      have he : (0 : ℝ) ≤ (TypeGraph.edges E X Z ℓ).card := Nat.cast_nonneg _
      have hb : 0 ≤ adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card
          η δ initial n :=
        adaptiveFailureBudget_nonneg ℓ n _ η δ hi0
      have hdepth : adaptiveStageBudget (ℓ - j.val)
          ((TypeGraph.edges E X Z ℓ).card *
            adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card η δ initial n) η δ ≤
          adaptiveStageBudget ℓ
            ((TypeGraph.edges E X Z ℓ).card *
              adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card η δ initial n) η δ :=
        adaptiveStageBudget_mono_depth (Nat.sub_le ℓ j.val) (mul_nonneg he hb)
      have hsmall := hdepth.trans
        (adaptiveStageBudget_le_one_of_threshold ℓ ℓ he hi hη hδ n hn')
      obtain ⟨K, MS, IS, hMS, hfailS, _, hhideS, hzAS, hzBS, _⟩ := exists_intro_successor
        E X Z P L projectPauli D DP N.Ξ hNψ MN MB hMN hMB q hq w hL j IN
        hb hη0 hδ0 hfailN (hzBN.trans_le hZ) ((hhideN j).trans_le (hhide j)) hsmall
      let t₀ : DilationAncilla (Option ((ι → F) × A)) K := Sum.inl (none, 0)
      refine ⟨N.expandA t₀, MS, IS, (N.norm_expandA_ψ t₀).trans hNψ, hMS, ?_,
        hzAS.trans hzAN, hzBS.trans hzBN, fun i => (hhideS i).trans (hhideN i),
        fun w' hL' i => (hidingBobError_registeredExtension L w' hL' N.Ξ t₀ MB i).trans
          (hhideBN w' hL' i), BipartiteModel.POVMReduces.trans (N.povmReduces_expandA t₀) hredN⟩
      exact hfailS.trans (by
        rw [adaptiveFailureBudget_step]
        exact add_le_add le_rfl (adaptiveStepLoss_mono hdepth))

end MIPRE.Introspection.TypedEstimates
end

end


