-- Prove2me | Definitions.hex_e3.hex_aa.Def_NCTBatch226
-- name    : NCTBatch226
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:51:46.328598+00:00
-- url     : https://prove2.me/theorems/e3aa45ad-de2f-51d8-91ca-fa06bcae18e7
-- title:
--   Adaptive answer refinement and its marginals
-- statement:
--   A refinement of a partial answer produces the next answer and an updated strategy. The marginal identities compare the decoded answers with the original register measurements.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AdaptiveAnswerMarginal.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AdaptiveAnswerRefinement, MIPRE.Foundations.Introspection.AdaptivePrefixStrategy, MIPRE.Foundations.Introspection.AdaptivePrefixMarginal, MIPRE.Foundations.Introspection.ProductStageReadTests, MIPRE.Foundations.Introspection.AdaptiveAnswerDecode.

import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_6a.hex_c9.Def_NCTBatch217
import Definitions.hex_1f.hex_92.Def_NCTBatch161

/- MIPRE.Foundations.Introspection.AdaptiveAnswerRefinement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Refining actual Introspect answers for the adaptive stage

The stage coordinate is read from a valid full answer. A malformed answer is
retained as `none`, with coordinate zero; its operator is never discarded.
The second component retains the full old answer as a fixed tail alphabet.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the refinement is of a family in
any ring (a POVM in any ordered `⋆`-ring), and the commutator budget is that of the register model
`Ξ.reg (ι → F)` of an arbitrary auxiliary model.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}

/-- Select the current coordinate, retaining malformed answers separately in
the tail rather than postulating that their operator vanishes. -/
def stageAnswerCoordinate (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    Option ((ι → F) × A) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F)
  | none => 0
  | some a => coordinateRestrict (P.factorOfPrefix k y) a.1

def stageAnswerRefinement {R : Type*} [Ring R] (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M : Option ((ι → F) × A) → R) :=
  graphRefinement M (stageAnswerCoordinate P k y)

def stageAnswerRefinementPOVM {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M : POVMIn (Option ((ι → F) × A)) R) :=
  graphRefinementPOVM M (stageAnswerCoordinate P k y)

section POVM

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

theorem stageAnswerRefinementPOVM_mats (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M : POVMIn (Option ((ι → F) × A)) R) (p) :
    (stageAnswerRefinementPOVM P k y M).op p = stageAnswerRefinement P k y M.op p :=
  graphRefinementPOVM_mats _ _ _

theorem stageAnswerRefinementPOVM_isPVM (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M : POVMIn (Option ((ι → F) × A)) R) (hM : IsPVMIn M.op) :
    IsPVMIn (stageAnswerRefinementPOVM P k y M).op :=
  graphRefinementPOVM_isPVM _ _ hM

end POVM

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- Both the Z and dual-X local commutator budgets pass to the actual stage
alphabet exactly, including the malformed outcome. -/
theorem stageAnswerRefinement_commutator [StarModule ℂ 𝒜] [StarModule ℂ ℬ] (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → Option ((ι → F) × A) →
      Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (w : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →
      Matrix (Fin (Fintype.card (P.factorOfPrefix k y)) → F) _ ℂ)
    (L : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) →ₗ[F]
      (Fin (Fintype.card (P.factorOfPrefix k y)) → F)) :
    prefixStageCommutatorError P hP k Ξ (fun y => stageAnswerRefinement P k y (M y)) w L =
      ∑ y, prefixWeight P k y * ∑ a, ∑ z,
        (Ξ.reg (stageRemaining P k y → F)).stateSqNorm
          (M y a * registerReadout (stageSplit P hP k y) (w y) (L y) z -
            registerReadout (stageSplit P hP k y) (w y) (L y) z * M y a) := by
  rw [prefixStageCommutatorError_eq]
  simp only [ambientCommutatorError_eq, registerCommutatorError]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  exact graphRefinement_commutator_sum _ _ _ _

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptivePrefixStrategy -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A legal strategy after one adaptive product-form step

Mixing, one fixed residual ancilla, orthogonal prefix reassembly, and actual
question replacement are composed here. The output is a concrete
`TensorProductStrategy`; its state preserves the original EPR register and
all questions except the selected one retain their old measurements.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the output is a projective
strategy of the register model of the auxiliary model extended by the ancilla,
`(Ξ.expandA t₀).reg (ι → F)` (`registeredReplacementStrategy`).
-/

noncomputable section
namespace MIPRE.Introspection

open Finset Matrix Weyl Classical
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Returning from the extension ordering reveals exactly the prefix and
new Z-factor measurement constructed on the new auxiliary space. -/
theorem adaptiveReplacementPOVM_reindex (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) :
    (adaptiveReplacementPOVM P hP k D hD).pushforward BipartiteModel.layerSwap
        BipartiteModel.layerSwap_one =
      (adaptiveReplacementJointOp_isPVM P hP k D hD).toPOVMIn :=
  POVMIn.ext' fun p => layerSwap_layerSwap _

variable [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ ℬ] [StarProper ℬ]
  (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y Ans B : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype Ans] [DecidableEq Ans] [Fintype B] [DecidableEq B]

/-- The actual next strategy, including all unchanged questions. -/
def adaptiveReplacementStrategy (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    (G : Game X Y Ans B) (hΞ : ‖Ξ.ψ‖ = 1) (t₀ : T)
    (MA : X → POVMIn Ans (Matrix (ι → F) (ι → F) 𝒜))
    (MB : Y → POVMIn B (Matrix (ι → F) (ι → F) ℬ)) (q : X)
    (f : AdaptiveStageAnswer P k A → Ans)
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op)
    (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) :
    ((Ξ.expandA t₀).reg (ι → F)).ProjStrat G :=
  registeredReplacementStrategy Ξ G hΞ t₀ MA MB q
    ((adaptiveReplacementPOVM P hP k D hD).map f) hMA hMB
    (POVMIn.isPVMIn_map (adaptiveReplacementPOVM_isPVM P hP k D hD) f)

/-- **One complete adaptive replacement step.** The hypotheses are the three
full-carrier mixing errors and the old selected measurement's explicit
prefix form. The residual projectors and resulting legal strategy are
constructed, with a dimension-independent game-value bound. -/
theorem exists_adaptive_replacement_strategy (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (G : Game X Y Ans B) (hΞ : ‖Ξ.ψ‖ = 1) (a₀ : A)
    (MA : X → POVMIn Ans (Matrix (ι → F) (ι → F) 𝒜))
    (MB : Y → POVMIn B (Matrix (ι → F) (ι → F) ℬ)) (q : X)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (hM : ∀ y, IsPVMIn (M y).op)
    (f : AdaptiveStageAnswer P k A → Ans)
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op)
    (hselected : MA q = (adaptiveOldJointPOVM P hP k M).map f)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : prefixStageMarginalError P hP k Ξ (fun y => (M y).op) ≤ ε)
    (hZ : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wZ) (fun _ => LinearMap.id) ≤ ε)
    (hX : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wX) (fun y => CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) ≤ ε) :
    ∃ (K : ℕ) (D : AdaptiveDilationFamily P k 𝒜 (DilationAncilla A K) A)
      (hD : ∀ y z, IsPVMIn (D y z)),
      (∑ p, ((Ξ.reg (ι → F)).expandA (Sum.inl (a₀, 0) : DilationAncilla A K)).stateSqNorm
        ((diagonal fun _ => (adaptiveOldJointPOVM P hP k M).op p) -
          (adaptiveReplacementPOVM P hP k D hD).op p)) ≤
        2*Real.sqrt (56*Real.sqrt ε) ∧
      |(Ξ.reg (ι → F)).povmValue G MA MB -
        (adaptiveReplacementStrategy Ξ P hP k G hΞ (Sum.inl (a₀, 0)) MA MB q f hMA hMB
          D hD).value| ≤
        2*Real.sqrt (2*Real.sqrt (56*Real.sqrt ε)) := by
  obtain ⟨K, D, hD, hd⟩ := exists_adaptive_prefix_dilation Ξ P hP k hΞ a₀ M hM hε0 hε1
    hmarg hZ hX
  have hglobal := adaptiveReplacement_distance Ξ P hP k (Sum.inl (a₀, 0)) M D hD hd
  refine ⟨K, D, hD, hglobal, ?_⟩
  exact registeredReplacementStrategy_value_loss Ξ G hΞ (Sum.inl (a₀, 0)) MA MB q
    (adaptiveOldJointPOVM P hP k M) (adaptiveReplacementPOVM P hP k D hD) f hMA hMB
    hselected (adaptiveOldJointPOVM_isPVM P hP k M hM)
    (adaptiveReplacementPOVM_isPVM P hP k D hD) hglobal

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptivePrefixMarginal -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact marginal error at the next adaptive prefix

Advancing the old prefix and current-coordinate outcome preserves the
squared error exactly: this label map is injective on attainable prefixes,
and all other prefix-conditioned operators vanish. The ideal coarse
marginal is the actual next-prefix measurement.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the state norms are those of an
arbitrary model whose first player holds the matrices over `ι → F` with entries in an algebra `𝒜`,
the register model `Ξ.reg (ι → F)` of the stage error among them; coarse-graining is `fibSumIn`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical
set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

theorem fibSum_sqNorm_of_injective_support
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (X : I → 𝒜) (f : I → J) (good : I → Prop)
    (hzero : ∀ i, ¬ good i → X i = 0)
    (hinj : ∀ i j, good i → good j → f i = f j → i = j) :
    (∑ b, Ψ.stateSqNorm (fibSumIn X f b)) = ∑ i, Ψ.stateSqNorm (X i) := by
  have hz : Ψ.stateSqNorm (0 : 𝒜) = 0 := by
    simp [BipartiteModel.stateSqNorm, BipartiteModel.stateNorm, StateModel.snorm_zero]
  have hfib (b : J) : Ψ.stateSqNorm (fibSumIn X f b) =
      ∑ i ∈ univ.filter (fun i => f i = b), Ψ.stateSqNorm (X i) := by
    by_cases hex : ∃ i, good i ∧ f i = b
    · obtain ⟨i, hi, hfi⟩ := hex
      have him : i ∈ univ.filter (fun i => f i = b) := by simp [hfi]
      have hother (j : I) (hj : j ∈ univ.filter (fun i => f i = b)) (hji : j ≠ i) :
          X j = 0 := by
        apply hzero j
        intro hgj
        exact hji (hinj j i hgj hi ((mem_filter.mp hj).2.trans hfi.symm))
      rw [fibSumIn, Finset.sum_eq_single_of_mem i him hother,
        Finset.sum_eq_single_of_mem i him (fun j hj hji => by rw [hother j hj hji, hz])]
    · have hother (i : I) (hi : i ∈ univ.filter (fun i => f i = b)) : X i = 0 := by
        apply hzero i
        intro hg
        exact hex ⟨i, hg, (mem_filter.mp hi).2⟩
      have hsum : fibSumIn X f b = 0 := Finset.sum_eq_zero hother
      rw [hsum, hz]
      symm
      exact Finset.sum_eq_zero fun i hi => by rw [hother i hi, hz]
  rw [Finset.sum_congr rfl (fun b _ => hfib b)]
  exact Finset.sum_fiberwise univ f (fun i => Ψ.stateSqNorm (X i))

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}

/-- Advancing an arbitrary prefix-conditioned family preserves its total
squared state norm, without a measurement or state normalization premise. -/
theorem advancePrefix_fibSum_sqNorm (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) {ℬ' : Type*} [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
    (Ψ : BipartiteModel 𝒞 (Matrix (ι → F) (ι → F) 𝒜) ℬ')
    (M : (p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F)) →
      Matrix (stageRemaining P k p.1 → F) (stageRemaining P k p.1 → F) 𝒜) :
    (∑ v, Ψ.stateSqNorm (fibSumIn (fun p => prefixResidualOp P k p.1 (M p))
      (fun p => advancePrefix P k p.1 p.2) v)) =
      ∑ p, Ψ.stateSqNorm (prefixResidualOp P k p.1 (M p)) := by
  apply fibSum_sqNorm_of_injective_support Ψ _ _ (fun p => p.1 ∈ prefixOutcomes P k)
  · intro p hp
    exact prefixResidualOp_eq_zero P k p.1 hp (M p)
  · intro p q hp hq he
    have hh := advancePrefix_injective hP k
      (a₁ := ⟨⟨p.1, hp⟩, p.2⟩) (a₂ := ⟨⟨q.1, hq⟩, q.2⟩) he
    exact congrArg
      (fun r : (y : ↥(prefixOutcomes P k)) ×
          (Fin (Fintype.card (P.factorOfPrefix k y)) → F) =>
        (⟨r.1.val, r.2⟩ : (y : ι → F) ×
          (Fin (Fintype.card (P.factorOfPrefix k y)) → F))) hh

/-- The current-stage marginal error is exactly the distance between its
advanced coarse marginal and the actual next-prefix PVM. No coarse-graining
contraction is assumed: the equality follows from attainable-label injectivity. -/
theorem prefixStageMarginalError_reassembled [StarModule ℂ 𝒜] [StarModule ℂ ℬ]
    (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A →
      Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜) :
    prefixStageMarginalError P hP k Ξ M =
      ∑ v, (Ξ.reg (ι → F)).stateSqNorm
        (fibSumIn
          (fun p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F) =>
            prefixResidualOp P k p.1 (∑ a, M p.1 (p.2, a)))
          (fun p => advancePrefix P k p.1 p.2) v -
          smulKron 1 (Honest.hidingPrefixOp P (k + 1) (some v))) := by
  have hh := advancePrefix_fibSum_sqNorm P hP k (Ξ.reg (ι → F))
    (fun p => (∑ a, M p.1 (p.2, a)) -
      registerReadout (stageSplit P hP k p.1) wZ
        (coordinateLinear (CLChecks.stageLinear P k p.1)) p.2)
  simp only [prefixResidualOp_sub, fibSumIn, Finset.sum_sub_distrib,
    Fintype.sum_sigma] at hh
  unfold prefixStageMarginalError
  rw [← hh]
  apply Finset.sum_congr rfl
  intro v _
  rw [advancePrefix_projector_assembly P hP k v]
  rfl

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.ProductStageReadTests -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual Read joint measurement supplies the dual commutator

The two marginals are Introspect's full question/answer and one fixed
prefix/dual readout. Their consistency follows from the actual reading test
and hiding rigidity, respectively. Commutation is derived at this coarse
alphabet; no fine commutator is subsequently coarse-grained.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the measurements are POVMs
in its algebras, and the honest dual readout enters Alice's algebra as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}

def introFullPair : ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × A)
  | .pair y a => some (y, a)
  | _ => none

def readFullPair : ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × A)
  | .read y _ a => some (y, a)
  | _ => none

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [StarProper 𝒜] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]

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
  {ε : ℝ} (hfail : 1 - (Ξ.reg (ι → F)).povmValue
    (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΞ hfail

theorem introspect_read_full_estimate (w : Bool) :
    (∑ z, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.introspect w, 0)).map introFullPair).op z)
      (((MB (QuestionType.read w, 0)).map readFullPair).op z)) ≤
      2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  apply aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    (Ξ.reg (ι → F)) hunit MA MB hfail .introspect .read w w
    (TypeGraph.adj_introspect_read E X Z w)
  intro a b hab
  have hf := TypedPredicate.check_formats L X Z projectPauli D (fun p s => DP p s 0 0) hab
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i y a z zp b
  have he := TypedPredicate.check_reading L X Z projectPauli D (fun p s => DP p s 0 0) w hab
  exact congrArg some (Prod.ext he.1 he.2)

/-- The actual Read measurement supplies both tested marginals of the joint
measurement used for the X/dual half of product-form induction. -/
theorem introspect_dual_commutator [StarModule ℂ 𝒜] (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ)
    (hMA : IsPVMIn (MA (QuestionType.hide w j, 0)).op)
    (hMB : IsPVMIn (MB (QuestionType.read w, 0)).op) {δ : ℝ}
    (hfine : ∑ i, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
      (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i)) ≤ δ) :
    (∑ a, ∑ z, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.introspect w, 0)).map introFullPair).op a *
          smulKron 1 (Honest.readDualOp (L w) j.val hL z) -
        smulKron 1 (Honest.readDualOp (L w) j.val hL z) *
          ((MA (QuestionType.introspect w, 0)).map introFullPair).op a)) ≤
      16 * ((32 * ((ℓ - j.val : ℕ) : ℝ) ^ 2 + 6) *
        (TypeGraph.edges E X Z ℓ).card * ε + 4 * δ) := by
  let M := (MA (QuestionType.introspect w, 0)).map introFullPair
  let R : POVMIn (Option ((ι → F) × (ι → F))) (Matrix (ι → F) (ι → F) 𝒜) :=
    (Honest.readDualOp_isPVM (L w) j.val hL).toIn.smulKron_one.toPOVMIn
  let B := MB (QuestionType.read w, 0)
  let f := fun a : ParsedAnswer (ι → F) A PauliAnswer =>
    (readFullPair a, reportedDual (L w) j.val .read a)
  have hc := coarse_joint_commutator_bound (Ξ.reg (ι → F)) M R B hMB f
  have hl := introspect_read_full_estimate E X Z P L projectPauli D DP Ξ hΞ MA MB hfail w
  have hr := read_register_rigidity_bob E X Z P L projectPauli D DP Ξ hΞ MA MB hfail
    w hL j hMA hfine
  have hleft : coarseJointLeftError (Ξ.reg (ι → F)) M B f ≤
      2 * (TypeGraph.edges E X Z ℓ).card * ε := by
    simpa only [coarseJointLeftError, M, B, f, POVMIn.sum_op_map_prod] using hl
  have hright : coarseJointRightError (Ξ.reg (ι → F)) R B f ≤
      (32 * ((ℓ - j.val : ℕ) : ℝ) ^ 2 + 4) * (TypeGraph.edges E X Z ℓ).card * ε + 4 * δ := by
    simpa only [coarseJointRightError, R, B, f, POVMIn.sum_op_map_prod',
      IsPVMIn.toPOVMIn_op] using hr
  change (∑ a, ∑ z, (Ξ.reg (ι → F)).stateSqNorm (M.op a * R.op z - R.op z * M.op a)) ≤ _
  linarith only [hc, hleft, hright]

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.AdaptiveAnswerDecode -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Updating the full answer after an adaptive stage

The decoder overwrites precisely the visited coordinates and retains the
unvisited tail. Valid answers therefore report the new prefix even after
mixing and dilation change their old coordinate label. The malformed
outcome remains `none`; no assertion that its mass vanishes is used.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the recovered measurement is a
POVM in any ordered `⋆`-ring.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Classical
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}

/-- Overwrite the determined prefix while retaining the unvisited answer tail. -/
def stageAnswerDecode (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    Option ((ι → F) × A) → Option ((ι → F) × A)
  | none => none
  | some a => some (advancePrefix P k y z + CL.proj (stageRemaining P (k + 1) y) a.1, a.2)

/-- Every fixed old prefix remains fixed after inserting arbitrary current
coordinates; no membership in the linear map's image is required. -/
theorem advancePrefix_outputPrefix_fixed {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (hy : P.outputPrefix k y = y)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    P.outputPrefix (k + 1) (advancePrefix P k y z) = advancePrefix P k y z := by
  rw [← CLChecks.proj_prefixRegister hP, advancePrefix_register hP]
  apply CL.proj_eq_self_iff.mpr
  intro i hi
  have hiy : i ∉ CLChecks.prefixRegister P k y := by
    intro hh
    exact hi (CLChecks.prefixRegister_mono P y (Nat.le_succ k) hh)
  have hiz : i ∉ P.factorOfPrefix k y := by
    intro hh
    exact hi (by rw [CLChecks.prefixRegister_step]; exact mem_union_right _ hh)
  have hyp := congrFun ((CLChecks.proj_prefixRegister hP k y).trans hy) i
  have hy0 : y i = 0 := by simpa [CL.proj_apply, hiy] using hyp.symm
  simp [advancePrefix, coordinateInsert, hy0, hiz]

/-- A decoded valid answer reports the actual advanced prefix automatically. -/
theorem stageAnswerDecode_prefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (hy : P.outputPrefix k y = y)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) (x : ι → F) :
    P.outputPrefix (k + 1)
      (advancePrefix P k y z + CL.proj (stageRemaining P (k + 1) y) x) =
      advancePrefix P k y z := by
  calc
    _ = P.outputPrefix (k + 1) (advancePrefix P k y z) := by
      apply CLChecks.outputPrefix_eq_of_agree
      intro i hi
      rw [advancePrefix_register hP] at hi
      simp [stageRemaining, CL.proj_apply, hi]
    _ = _ := advancePrefix_outputPrefix_fixed hP k y hy z

/-- On the old deterministic graph, decoding recovers the entire answer
whenever its old prefix agrees with the branch. -/
theorem stageAnswerDecode_recover_some {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F) (a : A)
    (hy : P.outputPrefix k x = y) :
    stageAnswerDecode P k y (stageAnswerCoordinate P k y (some (x, a))) (some (x, a)) =
      some (x, a) := by
  have he : P.outputPrefix k y = P.outputPrefix k x := by
    rw [← hy, CLChecks.outputPrefix_outputPrefix hP x (le_refl k)]
  have hr := CLChecks.prefixRegister_congr hP k he
  have hf := CLChecks.stageFactor_congr hP k he
  have hd : Disjoint (CLChecks.prefixRegister P k x) (P.factorOfPrefix k x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp (CLChecks.stageFactor_subset_residual hP k x hj)).2 hi
  simp only [stageAnswerDecode, stageAnswerCoordinate, advancePrefix,
    coordinateInsert_restrict, stageRemaining, hr, hf]
  congr 2
  rw [← hy, ← CLChecks.proj_prefixRegister hP k x,
    ← CL.proj_union_of_disjoint hd, ← CLChecks.prefixRegister_step,
    CL.proj_add_proj_compl]

/-- Recovery includes the malformed outcome, with no hypothesis on its mass. -/
theorem stageAnswerDecode_recover {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (a : Option ((ι → F) × A))
    (ha : ∀ x b, a = some (x, b) → P.outputPrefix k x = y) :
    stageAnswerDecode P k y (stageAnswerCoordinate P k y a) a = a := by
  cases a with
  | none => rfl
  | some a => exact stageAnswerDecode_recover_some hP k y a.1 a.2 (ha _ _ rfl)

/-- For a full answer with the correct old prefix, advancing by its actual
selected coordinates gives precisely its reported next prefix. -/
theorem advancePrefix_coordinate_of_outputPrefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F)
    (hy : P.outputPrefix k x = y) :
    advancePrefix P k y (coordinateRestrict (P.factorOfPrefix k y) x) =
      P.outputPrefix (k + 1) x := by
  have hyfix : P.outputPrefix k y = y := by
    rw [← hy, CLChecks.outputPrefix_outputPrefix hP x (le_refl k)]
  have hr := stageAnswerDecode_recover_some (A := Unit) hP k y x () hy
  have he : advancePrefix P k y (coordinateRestrict (P.factorOfPrefix k y) x) +
      CL.proj (stageRemaining P (k + 1) y) x = x := by
    exact congrArg Prod.fst (Option.some.inj hr)
  have hp := stageAnswerDecode_prefix hP k y hyfix
    (coordinateRestrict (P.factorOfPrefix k y) x) x
  rw [he] at hp
  exact hp.symm

/-- Once the next prefix is named, the update depends only on that prefix
and its remaining answer tail. -/
theorem stageAnswerDecode_next {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) (a : Option ((ι → F) × A)) :
    stageAnswerDecode P k y z a = a.map (fun p =>
      (advancePrefix P k y z +
        CL.proj (stageRemaining P (k + 1) (advancePrefix P k y z)) p.1, p.2)) := by
  cases a <;> simp [stageAnswerDecode, advancePrefix_remaining hP]

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- The actual stage refinement followed by the updating decoder recovers
the old residual measurement under its exact old-prefix support invariant.
There is deliberately no vanishing hypothesis for the malformed effect. -/
theorem stageAnswerRefinementPOVM_decode_recover {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F)
    (M : POVMIn (Option ((ι → F) × A)) R)
    (hsupport : ∀ x a, P.outputPrefix k x ≠ y → M.op (some (x, a)) = 0) :
    (stageAnswerRefinementPOVM P k y M).map
      (fun p => stageAnswerDecode P k y p.1 p.2) = M := by
  apply graphRefinementPOVM_decode
  intro a ha
  apply stageAnswerDecode_recover hP
  intro x b hab
  subst a
  by_contra h
  exact ha (hsupport x b h)

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveAnswerMarginal -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The stage marginal with its actual malformed-answer mass

The deterministic graph assigns `none` to current coordinate zero. Its
coarse marginal therefore equals the valid reported-prefix marginal plus
the corresponding old-prefix malformed block. Orthogonality of those
blocks charges their entire error to the single reported `none` outcome.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the families are of matrices
over the registers with entries in any algebra `𝒜`, coarse-graining is `fibSumIn`, and the error is
that of the register model `Ξ.reg (ι → F)` of an arbitrary auxiliary model.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The option-valued prefix actually reported by a full Introspect answer. -/
def fullAnswerPrefix (P : CL.CLFun F ι ℓ) (k : ℕ) :
    Option ((ι → F) × A) → Option (ι → F) :=
  Option.map (fun a => P.outputPrefix k a.1)

theorem prefixResidualOp_zero (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    prefixResidualOp (𝒜 := 𝒜) P k y 0 = 0 := by
  rw [prefixResidualOp, smulKron_zero_left, map_zero]

theorem stageAnswerRefinement_coarse_marginal (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → Option ((ι → F) × A) →
      Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (N : Option ((ι → F) × A) → Matrix (ι → F) (ι → F) 𝒜)
    (hform : ∀ a, N a = ∑ y, prefixResidualOp P k y (M y a))
    (hsupport : ∀ y x a, P.outputPrefix k x ≠ y → M y (some (x, a)) = 0)
    (v : ι → F) :
    fibSumIn
      (fun p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F) =>
        prefixResidualOp P k p.1 (∑ a, stageAnswerRefinement P k p.1 (M p.1) (p.2, a)))
      (fun p => advancePrefix P k p.1 p.2) v =
      fibSumIn N (fullAnswerPrefix P (k + 1)) (some v) +
        prefixResidualOp P k v (M v none) := by
  let C (y : ι → F) (a : Option ((ι → F) × A)) := prefixResidualOp P k y (M y a)
  have hlift (y : ι → F) (p : (Fin (Fintype.card (P.factorOfPrefix k y)) → F) ×
      Option ((ι → F) × A)) :
      prefixResidualOp P k y (stageAnswerRefinement P k y (M y) p) =
        graphRefinement (C y) (stageAnswerCoordinate P k y) p := by
    by_cases hp : p.1 = stageAnswerCoordinate P k y p.2
    · simp [stageAnswerRefinement, graphRefinement, hp, C]
    · simp [stageAnswerRefinement, graphRefinement, hp, prefixResidualOp_zero]
  have hv (y : ι → F) (a : (ι → F) × A) :
      (if advancePrefix P k y (coordinateRestrict (P.factorOfPrefix k y) a.1) = v
        then C y (some a) else 0) =
      if P.outputPrefix (k + 1) a.1 = v then C y (some a) else 0 := by
    by_cases ha : P.outputPrefix k a.1 = y
    · rw [advancePrefix_coordinate_of_outputPrefix hP k y a.1 ha]
    · have hz : C y (some a) = 0 := by
        change prefixResidualOp P k y (M y (some a)) = 0
        rw [hsupport y a.1 a.2 ha, prefixResidualOp_zero]
      simp [hz]
  have hreported : fibSumIn N (fullAnswerPrefix P (k + 1)) (some v) =
      ∑ a : (ι → F) × A, if P.outputPrefix (k + 1) a.1 = v then N (some a) else 0 := by
    unfold fibSumIn
    simp only [Finset.sum_filter, Fintype.sum_option]
    simp only [fullAnswerPrefix, Option.map_none, Option.map_some, Option.some.injEq,
      reduceCtorEq, if_false, zero_add]
  calc
    _ = ∑ y, fibSumIn (graphRefinement (C y) (stageAnswerCoordinate P k y))
        (fun p => advancePrefix P k y p.1) v := by
      unfold fibSumIn
      simp only [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type,
        prefixResidualOp_sum, hlift]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : advancePrefix P k y z = v
      · simp only [if_pos hz]
      · simp only [if_neg hz, Finset.sum_const_zero]
    _ = ∑ y, fibSumIn (C y)
        (fun a => advancePrefix P k y (stageAnswerCoordinate P k y a)) v := by
      simp only [graphRefinement_fibSum]
    _ = (∑ y, ∑ a : (ι → F) × A,
        if P.outputPrefix (k + 1) a.1 = v then C y (some a) else 0) + C v none := by
      unfold fibSumIn
      simp only [Finset.sum_filter, Fintype.sum_option]
      change (∑ y, ((if advancePrefix P k y 0 = v then C y none else 0) +
        ∑ a : (ι → F) × A,
          if advancePrefix P k y (coordinateRestrict (P.factorOfPrefix k y) a.1) = v
            then C y (some a) else 0)) = _
      simp_rw [hv]
      have hz (y : ι → F) : advancePrefix P k y 0 = y := by simp [advancePrefix]
      simp only [hz, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact add_comm _ _
    _ = _ := by
      congr 1
      rw [Finset.sum_comm, hreported]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : P.outputPrefix (k + 1) a.1 = v
      · simp only [if_pos ha]
        exact (hform (some a)).symm
      · simp only [if_neg ha, Finset.sum_const_zero]

theorem fullAnswerPrefix_none {R : Type*} [AddCommMonoid R] (P : CL.CLFun F ι ℓ) (k : ℕ)
    (N : Option ((ι → F) × A) → R) :
    fibSumIn N (fullAnswerPrefix P k) none = N none := by
  simp [fibSumIn, fullAnswerPrefix, Finset.sum_filter]

/-- The true option-valued reported-prefix error controls the mixing
marginal at cost two. The malformed mass is charged once, using exact
orthogonality of its old-prefix blocks. -/
theorem stageAnswerRefinement_marginal_le_reported [StarModule ℂ 𝒜] [StarModule ℂ ℬ]
    (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : (y : ι → F) → Option ((ι → F) × A) →
      Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (N : Option ((ι → F) × A) → Matrix (ι → F) (ι → F) 𝒜)
    (hform : ∀ a, N a = ∑ y, prefixResidualOp P k y (M y a))
    (hsupport : ∀ y x a, P.outputPrefix k x ≠ y → M y (some (x, a)) = 0) :
    prefixStageMarginalError P hP k Ξ (fun y => stageAnswerRefinement P k y (M y)) ≤
      2 * ∑ v, (Ξ.reg (ι → F)).stateSqNorm
        (fibSumIn N (fullAnswerPrefix P (k + 1)) v -
          smulKron 1 (Honest.hidingPrefixOp P (k + 1) v)) := by
  let Ψ := Ξ.reg (ι → F)
  let R (v : ι → F) := fibSumIn N (fullAnswerPrefix P (k + 1)) (some v)
  let D (v : ι → F) := prefixResidualOp P k v (M v none)
  let J (v : ι → F) := smulKron (1 : 𝒜) (Honest.hidingPrefixOp P (k + 1) (some v))
  have ht := Ψ.sum_snorm_sq_triangle univ
    (fun v => Ψ.πA (R v + D v)) (fun v => Ψ.πA (R v)) (fun v => Ψ.πA (J v))
  have htri : (∑ v, Ψ.stateSqNorm (R v + D v - J v)) ≤
      2 * ∑ v, Ψ.stateSqNorm (D v) + 2 * ∑ v, Ψ.stateSqNorm (R v - J v) := by
    simpa only [BipartiteModel.stateSqNorm, BipartiteModel.stateNorm, ← map_sub,
      add_sub_cancel_left] using ht
  have hd : (∑ v, Ψ.stateSqNorm (D v)) = Ψ.stateSqNorm (N none) := by
    rw [hform none, stateSqNorm_sum_prefixResidualOp Ψ P hP]
  have hn : smulKron (1 : 𝒜) (Honest.hidingPrefixOp P (k + 1) none) = 0 := by
    rw [Honest.hidingPrefixOp_none, smulKron_zero_right]
  rw [prefixStageMarginalError_reassembled]
  simp_rw [stageAnswerRefinement_coarse_marginal P hP k M N hform hsupport]
  change (∑ v, Ψ.stateSqNorm (R v + D v - J v)) ≤ _
  rw [Fintype.sum_option, fullAnswerPrefix_none, hn, sub_zero, mul_add]
  exact hd ▸ htri

end MIPRE.Introspection
end

end


