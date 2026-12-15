-- Prove2me | Definitions.hex_d5.hex_17.Def_NCTBatch231
-- name    : NCTBatch231
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:53:00.65948+00:00
-- url     : https://prove2.me/theorems/d5173e5d-e497-5e25-9528-24af3ac009c7
-- title:
--   Preserving the invariant of an adaptive strategy
-- statement:
--   The next strategy preserves the current prefix conditions with a bounded increase in error. Sampling, hiding and readout inequalities provide the controls needed for the next iteration.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/ReadRigidityGame.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AdaptiveNextInvariant, MIPRE.Foundations.Introspection.HidingRigidityIteration, MIPRE.Foundations.Introspection.HidingBaseRigidity, MIPRE.Foundations.Introspection.AdaptiveDualFactor, MIPRE.Foundations.Introspection.IntrospectCanonicalization.

import Definitions.hex_a0.hex_b5.Def_NCTBatch225
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_e3.hex_aa.Def_NCTBatch226
import Definitions.hex_89.hex_e5.Def_NCTBatch218
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_ef.hex_f1.Def_NCTBatch209
import Definitions.hex_ce.hex_12.Def_NCTBatch208
import Definitions.hex_6a.hex_c9.Def_NCTBatch217

/- MIPRE.Foundations.Introspection.AdaptiveNextInvariant -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Closing the next-prefix measurement invariant

The next residual PVM is constructed from the previous prefix and current
coordinate branch. Unattainable next prefixes receive a fixed default PVM;
their ambient operators are zero. The answer component, including any dummy
answer, is retained without an additional support assumption.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a next residual operator is a
block matrix over the remaining coordinates of the next prefix whose entries are block matrices
over the ancilla `T` with entries in any algebra `𝒜`
(`Matrix (stageRemaining P (k + 1) v → F) _ (Matrix T T 𝒜)`), so the auxiliary system and the
ancilla live inside the algebra. The transport of `nextResidualOp` to an equal next label is
unchanged; the default PVM at an unattainable prefix is the register readout of the constant
answer, entering as `smulKron 1 _`, as in `initialResidualPOVM`. Projectivity is `IsPVMIn`, and
the coarse-graining of the joint replacement measurement along the advanced answer is `fibSumIn`.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
variable {T : Type*} [Fintype T] [DecidableEq T]

abbrev AttainableStageCoordinate (P : CL.CLFun F ι ℓ) (k : ℕ) :=
  (y : ↥(prefixOutcomes P k)) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F)

theorem exists_advancePrefix_source (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (v : ι → F) (hv : v ∈ prefixOutcomes P (k + 1)) :
    ∃ p : AttainableStageCoordinate P k, advancePrefix P k p.1 p.2 = v := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hv
  exact ⟨⟨⟨(P.truncate k).eval x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩,
    (adaptiveLinearOutcome P k x).2⟩, advancePrefix_eval hP k x⟩

def nextPrefixSource (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (v : ι → F) (hv : v ∈ prefixOutcomes P (k + 1)) :
    AttainableStageCoordinate P k := (exists_advancePrefix_source P hP k v hv).choose

theorem nextPrefixSource_advance (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (v : ι → F) (hv : v ∈ prefixOutcomes P (k + 1)) :
    advancePrefix P k (nextPrefixSource P hP k v hv).1
      (nextPrefixSource P hP k v hv).2 = v :=
  (exists_advancePrefix_source P hP k v hv).choose_spec

/-- Transport the already constructed residual block to an equal next label. -/
def nextResidualOpAt (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F)
    (v : ι → F) (hv : advancePrefix P k y z = v)
    (N : Matrix T T (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
      (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜)) :
    Matrix (stageRemaining P (k + 1) v → F) (stageRemaining P (k + 1) v → F) (Matrix T T 𝒜) :=
  hv ▸ nextResidualOp P hP k y z N

theorem nextResidualOpAt_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F)
    (v : ι → F) (hv : advancePrefix P k y z = v)
    (N : A → Matrix T T (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
      (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜))
    (hN : IsPVMIn N) : IsPVMIn (nextResidualOpAt P hP k y z v hv ∘ N) := by
  subst v
  exact nextResidualOp_isPVM P hP k y z N hN

theorem prefixResidualOp_nextResidualOpAt (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F)
    (v : ι → F) (hv : advancePrefix P k y z = v)
    (N : Matrix T T (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
      (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜)) :
    prefixResidualOp P (k + 1) (advancePrefix P k y z) (nextResidualOp P hP k y z N) =
      prefixResidualOp P (k + 1) v (nextResidualOpAt P hP k y z v hv N) := by
  subst v
  rfl

/-- The residual projectors after advancing to the next prefix. -/
def nextPrefixResidual (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A) (v : ι → F) (a : A) :
    Matrix (stageRemaining P (k + 1) v → F) (stageRemaining P (k + 1) v → F) (Matrix T T 𝒜) :=
  if hv : v ∈ prefixOutcomes P (k + 1) then
    let p := nextPrefixSource P hP k v hv
    nextResidualOpAt P hP k p.1 p.2 v (nextPrefixSource_advance P hP k v hv) (D p.1 p.2 a)
  else smulKron 1 (readout (fun _ => a₀) a)

theorem nextPrefixResidual_isPVM [StarModule ℂ 𝒜] (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) (v : ι → F) :
    IsPVMIn (nextPrefixResidual P hP k a₀ D v) := by
  by_cases hv : v ∈ prefixOutcomes P (k + 1)
  · let p := nextPrefixSource P hP k v hv
    have he : nextPrefixResidual P hP k a₀ D v =
        nextResidualOpAt P hP k p.1 p.2 v (nextPrefixSource_advance P hP k v hv) ∘ D p.1 p.2 := by
      funext a
      simp only [nextPrefixResidual, dif_pos hv, Function.comp_apply, p]
    rw [he]
    exact nextResidualOpAt_isPVM P hP k p.1 p.2 v _ _ (hD p.1 p.2)
  · have he : nextPrefixResidual P hP k a₀ D v = fun a => smulKron (1 : Matrix T T 𝒜)
        (readout (fun _ : stageRemaining P (k + 1) v → F => a₀) a) := by
      funext a
      simp only [nextPrefixResidual, dif_neg hv]
    rw [he]
    exact IsPVMIn.smulKron_one (readout_isPVM _).toIn

/-- Retain the original residual answer and advance only the prefix label. -/
def advanceStageAnswer (P : CL.CLFun F ι ℓ) (k : ℕ) (p : AdaptiveStageAnswer P k A) :
    (ι → F) × A := (advancePrefix P k p.1 p.2.1, p.2.2)

theorem adaptiveReplacementJointOp_off_prefix (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (p : AdaptiveStageAnswer P k A) (hp : p.1 ∉ prefixOutcomes P k) :
    adaptiveReplacementJointOp P hP k D p = 0 :=
  prefixResidualOp_eq_zero P k p.1 hp _

theorem adaptiveReplacementJointOp_off_next (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (p : AdaptiveStageAnswer P k A)
    (hp : (advanceStageAnswer P k p).1 ∉ prefixOutcomes P (k + 1)) :
    adaptiveReplacementJointOp P hP k D p = 0 := by
  by_cases hy : p.1 ∈ prefixOutcomes P k
  · rw [adaptiveReplacementJointOp_next_factor P hP k D p.1 hy]
    exact prefixResidualOp_eq_zero P (k + 1) _ hp _
  · exact adaptiveReplacementJointOp_off_prefix P hP k D p hy

theorem advanceStageAnswer_injective_support (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (p q : AdaptiveStageAnswer P k A) (hp : p.1 ∈ prefixOutcomes P k)
    (hq : q.1 ∈ prefixOutcomes P k)
    (he : advanceStageAnswer P k p = advanceStageAnswer P k q) : p = q := by
  have hcoord := advancePrefix_injective hP k
    (a₁ := ⟨⟨p.1, hp⟩, p.2.1⟩) (a₂ := ⟨⟨q.1, hq⟩, q.2.1⟩) (congrArg Prod.fst he)
  have ha : p.2.2 = q.2.2 := congrArg Prod.snd he
  cases p with | mk y p =>
    cases q with | mk y' q =>
      have hy : y = y' := congrArg (fun r : AttainableStageCoordinate P k => r.1.val) hcoord
      subst y'
      have hz : p.1 = q.1 := by
        have hh := Sigma.mk.inj_iff.mp hcoord
        exact eq_of_heq hh.2
      exact congrArg (Sigma.mk y) (Prod.ext hz ha)

/-- The actual advanced joint PVM has the required next-prefix product form.
All off-image branches vanish exactly; no conclusion-shaped premise is used. -/
theorem adaptiveReplacementJointOp_next_reassembly (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (a₀ : A)
    (D : AdaptiveDilationFamily P k 𝒜 T A) (v : ι → F) (a : A) :
    fibSumIn (adaptiveReplacementJointOp P hP k D) (advanceStageAnswer P k) (v, a) =
      prefixResidualOp P (k + 1) v (nextPrefixResidual P hP k a₀ D v a) := by
  by_cases hv : v ∈ prefixOutcomes P (k + 1)
  · let p := nextPrefixSource P hP k v hv
    let q : AdaptiveStageAnswer P k A := ⟨p.1, (p.2, a)⟩
    have hq : advanceStageAnswer P k q = (v, a) :=
      Prod.ext (nextPrefixSource_advance P hP k v hv) rfl
    have hm : q ∈ univ.filter (fun r => advanceStageAnswer P k r = (v, a)) := by simp [hq]
    have heq : fibSumIn (adaptiveReplacementJointOp P hP k D) (advanceStageAnswer P k) (v, a) =
        adaptiveReplacementJointOp P hP k D q := by
      apply Finset.sum_eq_single_of_mem q hm
      intro r hr hrq
      apply adaptiveReplacementJointOp_off_prefix P hP k D r
      intro hrg
      exact hrq (advanceStageAnswer_injective_support P hP k r q hrg p.1.property
        ((mem_filter.mp hr).2.trans hq.symm))
    rw [heq]
    change adaptiveReplacementJointOp P hP k D ⟨p.1.val, (p.2, a)⟩ = _
    rw [adaptiveReplacementJointOp_next_factor P hP k D p.1 p.1.property]
    have hp := nextPrefixSource_advance P hP k v hv
    change prefixResidualOp P (k + 1) (advancePrefix P k p.1 p.2)
      (nextResidualOp P hP k p.1 p.2 (D p.1 p.2 a)) = _
    simp only [nextPrefixResidual, dif_pos hv]
    exact prefixResidualOp_nextResidualOpAt P hP k p.1 p.2 v hp _
  · rw [prefixResidualOp_eq_zero P (k + 1) v hv]
    apply Finset.sum_eq_zero
    intro p hp
    apply adaptiveReplacementJointOp_off_next P hP k D p
    have he : (advanceStageAnswer P k p).1 = v := congrArg Prod.fst (mem_filter.mp hp).2
    simpa only [he] using hv

/-- The reassembled next-prefix family is a projective measurement on the
same ambient register, with entries in the single enlarged auxiliary algebra `Matrix T T 𝒜`. -/
theorem nextPrefixJoint_isPVM [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [StarProper 𝒜] (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) :
    IsPVMIn (fun p : (ι → F) × A =>
      prefixResidualOp P (k + 1) p.1 (nextPrefixResidual P hP k a₀ D p.1 p.2)) := by
  have h := isPVMIn_fibSumIn (adaptiveReplacementJointOp_isPVM P hP k D hD)
    (advanceStageAnswer P k)
  have he : fibSumIn (adaptiveReplacementJointOp P hP k D) (advanceStageAnswer P k) =
      (fun p : (ι → F) × A =>
        prefixResidualOp P (k + 1) p.1 (nextPrefixResidual P hP k a₀ D p.1 p.2)) := by
    funext p
    exact adaptiveReplacementJointOp_next_reassembly P hP k a₀ D p.1 p.2
  rwa [he] at h

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.HidingRigidityIteration -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Finite iteration of the actual hiding rigidity step

Write `e = |E| epsilon`. The actual same-type loop and adjacent hiding edge
give `A_k <= 4e + 2B_k` and `B_(k+1) <= 6B_k + C`, where
`C = (18 + 48 ell^2)e + 6delta`. The closed bound has no dependence on the
question or answer alphabet. The base and Introspect-prefix errors are the
explicit inputs, to be supplied by the Pauli-X and Pauli-Z tests.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the state is the register model
`Ξ.reg (ι → F)` of a normalized auxiliary model.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical Honest

set_option linter.unusedSectionVars false

def hidingStepBudget (ℓ : ℕ) (e δ : ℝ) : ℝ := (18 + 48*(ℓ:ℝ)^2)*e + 6*δ

def hidingIterationBudget (ℓ : ℕ) (e δ β : ℝ) (k : ℕ) : ℝ :=
  (6:ℝ)^k*β + ((6:ℝ)^k-1)/5*hidingStepBudget ℓ e δ

@[simp] theorem hidingIterationBudget_zero (ℓ : ℕ) (e δ β : ℝ) :
    hidingIterationBudget ℓ e δ β 0 = β := by simp [hidingIterationBudget]

theorem hidingIterationBudget_succ (ℓ : ℕ) (e δ β : ℝ) (k : ℕ) :
    hidingIterationBudget ℓ e δ β (k+1) =
      6*hidingIterationBudget ℓ e δ β k + hidingStepBudget ℓ e δ := by
  unfold hidingIterationBudget
  rw [pow_succ]
  ring

def hidingUniformBudget (ℓ : ℕ) (e δ β : ℝ) : ℝ :=
  (6:ℝ)^ℓ * (β + hidingStepBudget ℓ e δ)

theorem hidingStepBudget_nonneg (ℓ : ℕ) {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ) :
    0 ≤ hidingStepBudget ℓ e δ := by unfold hidingStepBudget; positivity

theorem hidingIterationBudget_le_uniform {ℓ k : ℕ} (hk : k ≤ ℓ)
    {e δ β : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) :
    hidingIterationBudget ℓ e δ β k ≤ hidingUniformBudget ℓ e δ β := by
  have hC := hidingStepBudget_nonneg ℓ he hδ
  have hp : (6:ℝ)^k ≤ (6:ℝ)^ℓ := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 6) hk)
  have hc : ((6:ℝ)^k-1)/5 ≤ (6:ℝ)^k := by
    have hz : 0 ≤ (6:ℝ)^k := by positivity
    linarith
  calc
    hidingIterationBudget ℓ e δ β k ≤ (6:ℝ)^k*β + (6:ℝ)^k*hidingStepBudget ℓ e δ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hC)
    _ = (6:ℝ)^k*(β+hidingStepBudget ℓ e δ) := by ring
    _ ≤ hidingUniformBudget ℓ e δ β := mul_le_mul_of_nonneg_right hp (add_nonneg hβ hC)

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

def hidingIntroPrefixError (L : Bool → CL.CLFun F ι ℓ) (w : Bool) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) : ℝ :=
  ∑ y, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
    (((MB (QuestionType.introspect w, 0)).map
      (reportedPrefix (L w) j.val .introspect)).op y -
        smulKron 1 (hidingPrefixOp (L w) j.val y)))^2

theorem hidingIntroPrefixError_nonneg (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) :
    0 ≤ hidingIntroPrefixError L w Ξ MB j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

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
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (hL : (L w).SupportedOn univ)
    (hMA : ∀ j : Fin ℓ, IsPVMIn (MA (QuestionType.hide w j, 0)).op)
    (hMB : ∀ j : Fin ℓ, IsPVMIn (MB (QuestionType.hide w j, 0)).op)

include hΞ hε hfail hMA hMB

/-- A single recurrence step uses actual tests in their given orientation. -/
theorem hiding_register_recurrence (k j : Fin ℓ) (hk : k.val+1=j.val) {δ : ℝ}
    (hintro : hidingIntroPrefixError L w Ξ MB j ≤ δ) :
    hidingBobError L w hL Ξ MB j ≤ 6*hidingBobError L w hL Ξ MB k +
      hidingStepBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δ := by
  have hnext := hiding_next_register_rigidity E X Z P L projectPauli D DP Ξ hΞ
    MA MB hfail w k j hk hL (hMA k) (hMB j)
    (show _ ≤ hidingAliceError L w hL Ξ MA k from le_rfl) hintro
  have hloop := hiding_register_orientation E X Z P L projectPauli D DP Ξ hΞ
    MA MB hfail w hL k
  have hn : ℓ-j.val+1 ≤ ℓ := by omega
  have hn' : ((ℓ-j.val+1:ℕ):ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast hn
  have hsq : (((ℓ-j.val+1:ℕ):ℝ))^2 ≤ (ℓ:ℝ)^2 := by nlinarith [sq_nonneg (((ℓ-j.val+1:ℕ):ℝ)-(ℓ:ℝ))]
  have he : 0 ≤ ((TypeGraph.edges E X Z ℓ).card:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hb := mul_le_mul_of_nonneg_right
    (show (6:ℝ)+48*((ℓ-j.val+1:ℕ):ℝ)^2 ≤ 6+48*(ℓ:ℝ)^2 by linarith) he
  change hidingBobError L w hL Ξ MB j ≤ _ at hnext
  dsimp only [hidingStepBudget]
  nlinarith

/-- Finite induction over every real hiding level, starting with Bob's
actual level-zero estimate and the actual Introspect-prefix estimates. -/
theorem hiding_register_iteration (hℓ : 0 < ℓ) {δ β : ℝ}
    (hbase : hidingBobError L w hL Ξ MB ⟨0,hℓ⟩ ≤ β)
    (hintro : ∀ j : Fin ℓ, hidingIntroPrefixError L w Ξ MB j ≤ δ) (j : Fin ℓ) :
    hidingBobError L w hL Ξ MB j ≤
      hidingIterationBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δ β j.val ∧
    hidingAliceError L w hL Ξ MA j ≤ 4*(TypeGraph.edges E X Z ℓ).card*ε +
      2*hidingIterationBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δ β j.val := by
  have hb : ∀ n (hn : n < ℓ), hidingBobError L w hL Ξ MB ⟨n,hn⟩ ≤
      hidingIterationBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δ β n := by
    intro n
    induction n with
    | zero => intro hn; simpa only [hidingIterationBudget_zero] using hbase
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hstep := hiding_register_recurrence E X Z P L projectPauli D DP Ξ hΞ
        MA MB hε hfail w hL hMA hMB ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl (hintro ⟨n+1,hn⟩)
      rw [hidingIterationBudget_succ]
      linarith
  have hj := hb j.val j.isLt
  have ha := hiding_register_orientation E X Z P L projectPauli D DP Ξ hΞ MA MB hfail w hL j
  exact ⟨hj,by linarith⟩

/-- One explicit bound holds at every level, with no extra nonnegativity
premises on the supplied base and prefix budgets. -/
theorem hiding_register_iteration_uniform (hℓ : 0 < ℓ) {δ β : ℝ}
    (hbase : hidingBobError L w hL Ξ MB ⟨0,hℓ⟩ ≤ β)
    (hintro : ∀ j : Fin ℓ, hidingIntroPrefixError L w Ξ MB j ≤ δ) (j : Fin ℓ) :
    hidingBobError L w hL Ξ MB j ≤ hidingUniformBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δ β ∧
    hidingAliceError L w hL Ξ MA j ≤ 4*(TypeGraph.edges E X Z ℓ).card*ε +
      2*hidingUniformBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δ β := by
  have hj := hiding_register_iteration E X Z P L projectPauli D DP Ξ hΞ MA MB hε hfail
    w hL hMA hMB hℓ hbase hintro j
  have hβ := (hidingBobError_nonneg L w hL Ξ MB ⟨0,hℓ⟩).trans hbase
  have hδ := (hidingIntroPrefixError_nonneg L w Ξ MB ⟨0,hℓ⟩).trans (hintro ⟨0,hℓ⟩)
  have hu := hidingIterationBudget_le_uniform j.isLt.le
    (mul_nonneg (Nat.cast_nonneg (TypeGraph.edges E X Z ℓ).card) hε) hδ hβ
  exact ⟨hj.1.trans hu,by linarith [hj.2]⟩

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.HidingBaseRigidity -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Initializing hiding rigidity from the extracted Pauli-X family

The fine Pauli-X replacement estimate is first converted to cross-party
consistency using its exact EPR mirror. Projective coarse-graining therefore
costs nothing. The actual Pauli-X/first-hiding edge then identifies the first
hiding family, with error `2 deltaX + 4 |E| epsilon` on a full EPR-plus-auxiliary
state. No first-hiding rigidity hypothesis is used.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the EPR-plus-auxiliary state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model, and the honest families enter
as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical

set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}

theorem pauliX_firstHide_mapped {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (P : CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R)
    (z : Option (Honest.HideLabel F ι)) :
    fibSumIn (fun x => (M.map (pauliProjection projectPauli)).op x)
      (Option.map (Honest.firstHideAnswer P)) z =
      (M.map (fun a => Option.map (Honest.firstHideAnswer P)
        (pauliProjection projectPauli a))).op z := by
  rw [fibSumIn, ← POVMIn.map_op, POVMIn.map_map]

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
  {ε : ℝ} (hfail : 1 - (Ξ.reg (ι → F)).povmValue
    (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΞ hfail

/-- A cross-party extracted Pauli-X guarantee initializes the actual hiding
chain. Only the Pauli-X measurement needs projectivity at this step. -/
theorem hiding_first_register_rigidity_cross
    (w : Bool) (k : Fin ℓ) (hk : k.val = 0) (hL : (L w).SupportedOn univ)
    (qX : κ → ZMod 2) (hqX : ∀ z, (P X).eval z = qX)
    (hMA : IsPVMIn (MA (.inl X, qX)).op) {δX : ℝ}
    (hPauli : ∑ x, (Ξ.reg (ι → F)).xSqNorm
      (((MA (.inl X, qX)).map (pauliProjection projectPauli)).op x)
      (smulKron 1 (Honest.pauliXReadout x)) ≤ δX) :
    hidingBobError L w hL Ξ MB k ≤ 4 * (TypeGraph.edges E X Z ℓ).card * ε + 2 * δX := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hcoarse := (Ξ.reg (ι → F)).sum_xSqNorm_fibSum_le hunit
    (POVMIn.isPVMIn_map hMA (pauliProjection projectPauli))
    ((Honest.pauliXReadout_isPVM (F := F) (ι := ι)).toIn.smulKron_one (R := ℬ))
    (Option.map (Honest.firstHideAnswer (L w)))
  have hc := hcoarse.trans hPauli
  simp only [pauliX_firstHide_mapped, fibSumIn_smulKron_one, ← fibSum_eq_fibSumIn,
    Honest.pauliXReadout_firstHide (L w) hL] at hc
  have htest := hiding_first_agreement_estimate E X Z P L projectPauli D DP
    (Ξ.reg (ι → F)) hunit MA MB hfail w k hk qX hqX
  let M := (MA (.inl X, qX)).map (fun a =>
    Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a))
  have hc' : ∑ z, (Ξ.reg (ι → F)).stateSqNorm
      (smulKron (1 : 𝒜) (Honest.hideCoarseOp (L w) 0 hL z) - M.op z) ≤ δX := by
    calc
      _ = ∑ z, (Ξ.reg (ι → F)).xSqNorm (M.op z)
          (smulKron (1 : ℬ) (Honest.hideCoarseOp (L w) 0 hL z)) := by
        apply Finset.sum_congr rfl
        intro z _
        exact (xSqNorm_eq_stateSqNorm_of_mirror _ _ _ _
          (Honest.hideCoarseOp_registerState_mirror (L w) 0 hL Ξ z)).symm
      _ ≤ δX := hc
  have ht := (Ξ.reg (ι → F)).sum_xSqNorm_le_of_two_step
    (fun z => smulKron (1 : 𝒜) (Honest.hideCoarseOp (L w) 0 hL z))
    (fun z => M.op z)
    (fun z => ((MB (QuestionType.hide w k, 0)).map (hidingCoarse (L w) 0)).op z)
    hc' htest
  simpa only [hidingBobError, hk] using ht.trans_eq (by ring)

/-- The usual same-party extracted Pauli-X replacement estimate suffices:
the ideal X projectors are exact mirrors on the EPR register, independently
of the auxiliary state. -/
theorem hiding_first_register_rigidity
    (w : Bool) (k : Fin ℓ) (hk : k.val = 0) (hL : (L w).SupportedOn univ)
    (qX : κ → ZMod 2) (hqX : ∀ z, (P X).eval z = qX)
    (hMA : IsPVMIn (MA (.inl X, qX)).op) {δX : ℝ}
    (hPauli : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (.inl X, qX)).map (pauliProjection projectPauli)).op x -
        smulKron 1 (Honest.pauliXReadout x)) ≤ δX) :
    hidingBobError L w hL Ξ MB k ≤ 4 * (TypeGraph.edges E X Z ℓ).card * ε + 2 * δX := by
  apply hiding_first_register_rigidity_cross E X Z P L projectPauli D DP Ξ hΞ MA MB hfail
    w k hk hL qX hqX hMA
  simpa only [xSqNorm_eq_stateSqNorm_of_mirror _ _ _ _
    (Honest.pauliXReadout_registerState_mirror Ξ _), BipartiteModel.stateSqNorm_sub_comm]
    using hPauli

end MIPRE.Introspection.TypedEstimates

end
end

/- MIPRE.Foundations.Introspection.AdaptiveDualFactor -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exact prefix/dual factorization at every adaptive CL stage -/

noncomputable section
namespace MIPRE.Introspection.Honest
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

section Diagonal
variable {I J K Y Y₁ Y₂ : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

theorem readout_split (e : I ≃ J × K) (f : I → Y) (g : J → Y₁) (r : K → Y₂)
    (y : Y) (y₁ : Y₁) (y₂ : Y₂)
    (hf : ∀ x, f x = y ↔ g (e x).1 = y₁ ∧ r (e x).2 = y₂) :
    readout f y = registerOp e (readout g y₁ ⊗ₖ readout r y₂) := by
  ext x x'
  simp only [registerOp_apply, Matrix.kroneckerMap_apply, readout, Matrix.diagonal_apply]
  by_cases he : x = x'
  · subst x'
    simp only [if_true]
    by_cases hg : g (e x).1 = y₁ <;> by_cases hr : r (e x).2 = y₂ <;>
      simp [hf x, hg, hr]
  · have hs : ¬ ((e x).1 = (e x').1 ∧ (e x).2 = (e x').2) := by
      intro h
      exact he (e.injective (Prod.ext h.1 h.2))
    rcases not_and_or.mp hs with hs | hs <;> simp [he, hs]

theorem readout_constant (y₀ y : Y) :
    readout (fun _ : I => y₀) y = if y₀ = y then 1 else 0 := by
  ext x x'
  by_cases hy : y₀ = y <;> by_cases hx : x = x' <;> simp [readout, hy, hx, Matrix.one_apply]

end Diagonal

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem prefixReadout_cons_succ {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ) (y : ι → F) :
    readout (fun x : V → F => ((CL.CLFun.cons S L next).truncate (k+1)).eval
      (insertRegister V x)) y = registerOp (coordinateSplit S V h.1)
        (synOf wZ (coordinateLinear L) (coordinateRestrict S y) ⊗ₖ
          readout (fun x : ↥(V \ S) → F => ((next (CL.proj S y)).truncate k).eval
            (insertRegister (V \ S) x)) (CL.proj Sᶜ y)) := by
  rw [← readout_eq_synOf]
  apply readout_split
  intro x
  have hp := h.proj_eval_truncate_succ k (insertRegister V x)
  constructor
  · intro hx
    have hL : L (insertRegister V x) = CL.proj S y := by rw [← hp.1, hx]
    have hl := congrArg (coordinateRestrict S) hL
    rw [linear_insertRegister h.1, coordinateRestrict_insert] at hl
    have hr := hp.2
    rw [hx, hL, tail_insertRegister S V h.1] at hr
    refine ⟨?_, hr.symm⟩
    simpa only [← coordinateInsert_restrict, coordinateRestrict_insert] using hl
  · rintro ⟨hl, hr⟩
    have hL : L (insertRegister V x) = CL.proj S y := by
      rw [linear_insertRegister h.1, hl, coordinateInsert_restrict]
    rw [CL.CLFun.truncate_succ_cons, CL.CLFun.eval_cons, hL,
      tail_insertRegister S V h.1, hr, CL.proj_add_proj_compl]

/-- The actual honest Hide marginal equals the preceding Z prefix multiplied
by the current X-dual spectral readout. Earlier dual answers have been summed
out in the proved adaptive recursion. -/
theorem dualRegister_factor (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (y yp : ι → F) :
    dualRegister P k V h (y,yp) =
      readout (fun x : V → F => (P.truncate k).eval (insertRegister V x)) y *
        synOf wX (fun x : V → F => CLChecks.dualReadout P k y (insertRegister V x)) yp := by
  induction P generalizing V k y yp with
  | zero =>
    have hd : dualRegister (CL.CLFun.zero : CL.CLFun F ι 0) k V h (y,yp) =
        dualRegister .zero 0 V h (y,yp) := by cases k <;> rfl
    rw [hd, dualRegister_zero]
    simp only [CL.CLFun.eval_truncate_zero, CLChecks.dualReadout, readout_constant]
    by_cases hy : y = 0
    · subst y; simp
    · simp [hy, Ne.symm hy]
  | cons S L next ih =>
    cases k with
    | zero =>
      rw [dualRegister_zero]
      simp only [CL.CLFun.truncate_zero, CL.CLFun.eval_zero, readout_constant]
      by_cases hy : y = 0
      · subst y; simp
      · simp [hy, Ne.symm hy]
    | succ k =>
      rw [dualRegister_cons_succ L next h k y yp, prefixReadout_cons_succ L next h k y,
        dualReadout_tail_split L next h k y yp,
        ← registerOp_mul, ← Matrix.mul_kronecker_mul, mul_one, ih _ k (V \ S) (h.2 _)]

theorem synX_univRestriction {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : (ι → F) → Y) (y : Y) :
    registerOp univRestriction (synOf wX (fun x => f (insertRegister univ x)) y) =
      synOf wX f y := by
  ext x x'
  simp only [registerOp_apply, synOf, Matrix.sum_apply, Finset.sum_filter]
  symm
  apply Fintype.sum_equiv (univRestriction (F := F) (ι := ι))
  intro z
  simp only [insertRegister_univ]
  by_cases hz : f z = y
  · simp only [hz, if_true]
    exact (congrArg (fun M => M x x') (pauliX_univRestriction z)).symm
  · simp [hz]

/-- The source prefix/dual product is the existing honest Read dual marginal,
not a separately stipulated family. -/
theorem readDualOp_factor (P : CL.CLFun F ι ℓ) (h : P.SupportedOn univ)
    (k : ℕ) (y yp : ι → F) :
    readDualOp P k h (some (y,yp)) = hidingPrefixOp P k (some y) *
      synOf wX (CLChecks.dualReadout P k y) yp := by
  rw [readDualOp_eq_registerDual, dualRegister_factor, registerOp_mul, synX_univRestriction,
    hidingPrefixOp_some]
  congr 1
  ext x x'
  simp [registerOp_apply, readout, Matrix.diagonal_apply,
    univRestriction.injective.eq_iff]

/-- The current dual-X readout on exactly the unvisited register. -/
def residualDualOp (P : CL.CLFun F ι ℓ) (k : ℕ) (y yp : ι → F) :
    Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) (↥((CLChecks.prefixRegister P k y)ᶜ) → F) ℂ :=
  synOf wX (fun x => CLChecks.dualReadout P k y
    (insertRegister (CLChecks.prefixRegister P k y)ᶜ x)) yp

/-- Full concrete tensor factorization under the prefix's own coordinate split,
valid uniformly at every CL stage and every claimed prefix/dual label. -/
theorem readDualOp_prefix_factor (P : CL.CLFun F ι ℓ) (h : P.SupportedOn univ)
    (k : ℕ) (y yp : ι → F) :
    readDualOp P k h (some (y,yp)) =
      registerOp (ambientSplit (CLChecks.prefixRegister P k y))
        (prefixProjector P k y ⊗ₖ residualDualOp P k y yp) := by
  rw [readDualOp_factor, hidingPrefixOp_factor P h, dualReadout_prefix_split P h,
    ← registerOp_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rfl

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.IntrospectCanonicalization -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact normalization of the Introspect answer format

All malformed Introspect constructors are already rejected by the parsed
predicate. They may therefore be merged into one malformed representative,
without assuming that their effects vanish and without changing game value.
The normalized measurement factors exactly through its full option-valued
question/answer report, and preserves that report and projectivity.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the measurements are POVMs in any
ordered `⋆`-ring, and the value identity holds in any bipartite model.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {V A PauliAnswer : Type*}

/-- A fixed malformed representative avoids any inhabitedness requirement
on the source-answer and Pauli-answer alphabets. -/
def restoreIntroAnswer [Zero V] : Option (V × A) → ParsedAnswer V A PauliAnswer
  | none => .hide 0 0 0
  | some p => .pair p.1 p.2

section Answer
variable {F ι PauliType : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

@[simp] theorem introspectPair_restoreIntroAnswer (a : Option ((ι → F) × A)) :
    TypedEstimates.introspectPair (restoreIntroAnswer (PauliAnswer := PauliAnswer) a) = a := by
  cases a <;> rfl

def canonicalIntroAnswer (a : ParsedAnswer (ι → F) A PauliAnswer) :
    ParsedAnswer (ι → F) A PauliAnswer :=
  restoreIntroAnswer (TypedEstimates.introspectPair a)

@[simp] theorem introspectPair_canonicalIntroAnswer
    (a : ParsedAnswer (ι → F) A PauliAnswer) :
    TypedEstimates.introspectPair (canonicalIntroAnswer a) = TypedEstimates.introspectPair a :=
  introspectPair_restoreIntroAnswer _

theorem check_canonicalIntroAnswer_left
    (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (w : Bool) (t : QuestionType PauliType ℓ)
    (a b : ParsedAnswer (ι → F) A PauliAnswer) :
    TypedPredicate.check L X Z projectPauli D DP (QuestionType.introspect w) t
      (canonicalIntroAnswer a) b =
      TypedPredicate.check L X Z projectPauli D DP (QuestionType.introspect w) t a b := by
  cases a
  case pair => rfl
  all_goals simp [canonicalIntroAnswer, restoreIntroAnswer, TypedEstimates.introspectPair,
    TypedPredicate.check, TypedPredicate.fits]

end Answer

section Measurements
variable {F ι PauliType κ R : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype PauliType] [DecidableEq PauliType]
  [Fintype κ] [DecidableEq κ] [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
  [Fintype A] [Fintype PauliAnswer] {ℓ : ℕ}

/-- The actual family changes only the selected zero-content Introspect
question, by deterministic postprocessing of its old answer. -/
def canonicalizeIntro
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (w : Bool) :=
  fun q => if q = (QuestionType.introspect w, 0) then (MA q).map canonicalIntroAnswer else MA q

theorem canonicalizeIntro_at
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (w : Bool) :
    canonicalizeIntro MA w (QuestionType.introspect w, 0) =
      (MA (QuestionType.introspect w, 0)).map canonicalIntroAnswer := by
  simp [canonicalizeIntro]

theorem canonicalizeIntro_other
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (w : Bool)
    (q : CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (hq : q ≠ (QuestionType.introspect w, 0)) : canonicalizeIntro MA w q = MA q := by
  simp only [canonicalizeIntro, if_neg hq]

theorem canonicalizeIntro_factor
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (w : Bool) :
    canonicalizeIntro MA w (QuestionType.introspect w, 0) =
      ((MA (QuestionType.introspect w, 0)).map TypedEstimates.introspectPair).map
        restoreIntroAnswer := by
  rw [canonicalizeIntro_at, POVMIn.map_map]
  rfl

theorem canonicalizeIntro_isPVM
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (w : Bool)
    (hMA : ∀ q, IsPVMIn (MA q).op)
    (q : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    IsPVMIn (canonicalizeIntro MA w q).op := by
  by_cases hq : q = (QuestionType.introspect w, 0)
  · simp only [canonicalizeIntro, if_pos hq]
    exact POVMIn.isPVMIn_map (hMA q) canonicalIntroAnswer
  · simpa only [canonicalizeIntro, if_neg hq] using hMA q

end Measurements

namespace TypedEstimates
variable {F ι PauliType PauliAnswer κ A : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer] [Fintype A]
  [Fintype κ] [DecidableEq κ] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

theorem canonicalizeIntro_condWin
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    (w : Bool) (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    Ψ.condWin (parsedGame E X Z P L projectPauli D DP) (canonicalizeIntro MA w) MB q r =
      Ψ.condWin (parsedGame E X Z P L projectPauli D DP) MA MB q r := by
  by_cases hq : q = (QuestionType.introspect w, 0)
  · subst q
    change testAcceptance Ψ
      (questionCheck L X Z projectPauli D DP (QuestionType.introspect w, 0) r)
      (canonicalizeIntro MA w (QuestionType.introspect w, 0)).op (MB r).op = _
    rw [canonicalizeIntro_at, testAcceptance_map_left]
    have hd : (fun a b => questionCheck L X Z projectPauli D DP
        (QuestionType.introspect w, 0) r (canonicalIntroAnswer a) b) =
        questionCheck L X Z projectPauli D DP (QuestionType.introspect w, 0) r := by
      funext a b
      exact check_canonicalIntroAnswer_left L X Z projectPauli D _ w r.1 a b
    rw [hd]
    rfl
  · simp only [BipartiteModel.condWin, canonicalizeIntro_other MA w q hq]

/-- Format normalization has exactly the original parsed-game value,
including the entire malformed-answer mass. -/
theorem canonicalizeIntro_value
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ) (w : Bool) :
    Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) (canonicalizeIntro MA w) MB =
      Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB := by
  simp only [BipartiteModel.povmValue, canonicalizeIntro_condWin]

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveMarginalTest -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual game controls Alice's next-prefix marginal

Bob's prefix rigidity follows from Sample and primitive Z extraction. The
actual Introspect consistency loop and the exact EPR mirror transfer this
estimate to Alice, with no assumed Alice prefix rigidity or alphabet loss.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, and the exact mirror is the
register model's (`Honest.hidingPrefixOp_registerState_mirror`).
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical Honest
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- Every Alice Introspect-prefix marginal is controlled by the actual
consistency and Sample tests and the primitive Bob-Z error. Malformed and
unattainable outcomes remain in the complete option-valued alphabet. -/
theorem introspect_prefix_register_rigidity_alice [StarModule ℂ 𝒜] [PartialOrder 𝒜]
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
    (j : ℕ) :
    (∑ y, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.introspect w, 0)).map (reportedPrefix (L w) j .introspect)).op y -
        smulKron 1 (hidingPrefixOp (L w) j y))) ≤
      8 * η + 28 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hBob := introspect_prefix_register_rigidity_bob E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail q hq w hL hS hZ j
  have hψ : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hloop := aux_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .introspect .introspect w w (TypeGraph.adj_self E X Z (QuestionType.introspect w))
    (reportedPrefix (L w) j .introspect) (reportedPrefix (L w) j .introspect)
    (fun a b hab => congrArg (reportedPrefix (L w) j .introspect)
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have ht := same_side_via_common_other (Ξ.reg (ι → F))
    (fun y => ((MA (QuestionType.introspect w, 0)).map (reportedPrefix (L w) j .introspect)).op y)
    (fun y => smulKron 1 (hidingPrefixOp (L w) j y))
    (fun y => ((MB (QuestionType.introspect w, 0)).map (reportedPrefix (L w) j .introspect)).op y)
  simp only [xSqNorm_eq_bOp_distance_of_mirror _ _ _ _
    (hidingPrefixOp_registerState_mirror (L w) j Ξ _), ← map_sub] at ht
  linarith only [ht, hloop, hBob]

end MIPRE.Introspection.TypedEstimates
end

end

/- MIPRE.Foundations.Introspection.AdaptiveZTest -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Actual Sample tests bound the conditional adaptive Z error

The product-form hypothesis is only the current strategy's induction form.
Its conditional Z-commutator estimate follows from actual parsed-game
success and primitive Pauli-Z extraction. All malformed Introspect answers
remain in the common option-valued residual alphabet.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the product form is one of
matrices over the remaining registers with entries in its first algebra, and the honest readouts
enter as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

theorem readout_some_comp {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (g : I → C) (c : C) :
    readout (fun i => some (g i)) (some c) = readout g c := by
  ext i j
  simp [readout]

theorem readout_none_comp {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (g : I → C) :
    readout (fun i => some (g i)) none = 0 := by
  ext i j
  simp [readout]

/-- The impossible `none` ideal contributes zero, without splitting the
actual measurement's outcome alphabet. -/
theorem option_readout_commutator_sum {I C B : Type*}
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype B]
    (Ψ : BipartiteModel 𝒞 (Matrix I I 𝒜) ℬ) (g : I → C) (M : B → Matrix I I 𝒜) :
    (∑ b, ∑ c : Option C, Ψ.stateSqNorm
      (M b * smulKron 1 (readout (fun i => some (g i)) c) -
        smulKron 1 (readout (fun i => some (g i)) c) * M b)) =
    ∑ b, ∑ c : C, Ψ.stateSqNorm
      (M b * smulKron 1 (readout g c) - smulKron 1 (readout g c) * M b) := by
  have hz : Ψ.stateSqNorm (0 : Matrix I I 𝒜) = 0 := by
    simp [BipartiteModel.stateSqNorm, BipartiteModel.stateNorm, StateModel.snorm_zero]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_option]
  simp only [readout_none_comp, readout_some_comp, smulKron_zero_right,
    mul_zero, zero_mul, sub_self, hz, zero_add]

namespace TypedEstimates

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] {ℓ : ℕ}

/-- The actual Sample joint measurement supplies the conditional Z estimate
for a strategy in the current adaptive product form. The prefix law, local
registers, and ideal readout identification are all discharged internally. -/
theorem introspect_adaptiveZ_commutator [StarModule ℂ 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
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
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q) (w : Bool)
    (hS : IsPVMIn (MB (QuestionType.sample w, 0)).op)
    (hZ : ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2 ≤ η)
    (hL : (L w).SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → Option ((ι → F) × A) →
      Matrix (stageRemaining (L w) k y → F) (stageRemaining (L w) k y → F) 𝒜)
    (hform : ∀ a, ((MA (QuestionType.introspect w, 0)).map introspectPair).op a =
      ∑ y, prefixResidualOp (L w) k y (M y a)) :
    (∑ y, prefixWeight (L w) k y * ∑ a, ∑ z,
      (Ξ.reg (stageRemaining (L w) k y → F)).stateSqNorm
        (M y a * registerReadout (stageSplit (L w) hL k y) wZ LinearMap.id z -
          registerReadout (stageSplit (L w) hL k y) wZ LinearMap.id z * M y a)) ≤
      64 * η + 224 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have ht := introspect_coarseZ_commutator_alice E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail q hq w hS hZ (adaptiveZOutcome (L w) k)
  have he := option_readout_commutator_sum (Ξ.reg (ι → F))
    (adaptiveZOutcome (L w) k)
    (fun a => ((MA (QuestionType.introspect w, 0)).map introspectPair).op a)
  have hbound := he.symm.trans_le ht
  have hg := adaptiveZ_reassembled_commutator_sum (L w) hL k Ξ M
  apply hg.symm.trans_le
  calc
    _ = ∑ a, ∑ c, (Ξ.reg (ι → F)).stateSqNorm
        (((MA (QuestionType.introspect w, 0)).map introspectPair).op a *
            smulKron (1 : 𝒜) (readout (adaptiveZOutcome (L w) k) c) -
          smulKron (1 : 𝒜) (readout (adaptiveZOutcome (L w) k) c) *
            ((MA (QuestionType.introspect w, 0)).map introspectPair).op a) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [hform a]
    _ ≤ _ := hbound

end TypedEstimates
end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryDecisionSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Semantic soundness of the executable auxiliary predicate

Canonical byte answers accepted by the executable checks satisfy the full
quotient predicate. The cross edge projects to the original bounded verifier.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryAnswer AuxiliaryProgram SourcePadding SourcePadding.Program
open Classical
set_option maxHeartbeats 100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]
variable {parameters : Parameters}

/-- The source predicate on the padded register uses the original decision program. -/
def sourcePredicate {n Q : ℕ} (V : Verifier 7) (hs : V.sampler.dim (2 ^ n) ≤ Q)
    (x y : Fin Q → CL.𝔽₂) (a b : BitStr) : Bool :=
  decide (V.decider.Accepts (2 ^ n) (CL.toBits (CL.pull (firstEmbedding hs) x))
    (CL.toBits (CL.pull (firstEmbedding hs) y)) a b)

theorem directed_cross_sound (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (x y : Fin Q → CL.𝔽₂) (a b : BitStr)
    (h : directed U X Z project (canonical V lam n Q ((2 ^ n)^lam) parameters
      (.inr (.introspect,false)) (.inr (.introspect,true))
      (bits (.pair x a)) (bits (.pair y b))) = true) :
    sourcePredicate V hs x y a b = true := by
  have hh := (directed_cross U X Z project V hV hn _ _).mp h
  simp only [SourceCompiler.leftParts, SourceCompiler.rightParts, comp_apply, pair_apply,
    SourceCompiler.inputQ, SourceCompiler.inputLeft, SourceCompiler.inputRight, fst_apply,
    snd_apply, DynamicParser.pairParts_apply, bits,
    AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _)] at hh
  simpa only [sourcePredicate, decide_eq_true_eq, toBits_pull_first] using hh.2

/-- Every executable directed comparison implies its quotient semantics. -/
theorem directed_sound (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (π : BitStr → Fin Q → CL.𝔽₂) (t u : QuestionType P 7)
    (a b : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (hp : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) =
        CL.toBits (π c))
    (h : directed U X Z project
      (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) = true) :
    AuxiliaryQuotient.directed (padded V hs) X Z π (sourcePredicate V hs) t u a b = true := by
  fun_cases AuxiliaryQuotient.directed (padded V hs) X Z π (sourcePredicate V hs) t u a b
  all_goals try simp only [decide_eq_true_eq]
  case case1 w a z b =>
    have he := (directed_z_sample U X Z project V lam n Q ((2 ^ n)^lam) w a z b).mp h
    have hpa := hp Z a (Or.inr rfl) rfl rfl
    simp only [bits] at hpa
    rw [hpa] at he
    have hh := congrArg (CL.ofBits Q) he
    simpa only [CL.ofBits_toBits] using hh
  case case3 w y a z b =>
    exact ((directed_sampling U X Z project V hV hn hs hQ hR w y z a b).mp h).2.2
  case case5 w y a z zp b =>
    exact ((directed_reading U X Z project V lam n hQ hR w y z zp a b).mp h).2.2
  case case7 k w v y yp x z zp a hw =>
    rcases hw with ⟨rfl,hk⟩
    exact ((directed_last U X Z project V hV hn hs w k hk y yp x z zp a).mp h).2.2
  case case9 k w j v y yp x z zp t hw =>
    rcases hw with ⟨rfl,hk⟩
    exact ((directed_next U X Z project V hV hn hs w k j hk y yp x z zp t).mp h).2.2
  case case11 p k w a y yp x hw =>
    rcases hw with ⟨rfl,hk⟩
    have hk0 : k = 0 := Fin.ext hk
    subst k
    exact (directed_first U p Z project V hV hn hs w (π a) y yp x a
      (hp p a (Or.inl rfl) rfl rfl)).mp h
  case case13 x a y b =>
    exact directed_cross_sound U X Z project V hV hn hs x y a b h

/-- The executable format check is the canonical auxiliary byte format. -/
theorem format_canonical (V : Verifier 7) (lam n Q R : ℕ)
    (t u : QuestionType P 7) (a b : BitStr) :
    format (canonical V lam n Q R parameters t u a b) = true ↔ Valid Q R t a := by
  rw [format_apply]
  rcases t with p | ⟨t,w⟩
  · change (true = true ↔ True)
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  · cases t <;> simp only [leftType, left, canonical, comp_apply, fst_apply, snd_apply,
      width, bounds, originalBound, leftBits, Valid]
    all_goals exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- The two executable orientations, formats and consistency together imply
the complete quotient predicate. Pauli acceptance is supplied by its parser. -/
theorem check_sound (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (π : BitStr → Fin Q → CL.𝔽₂) (DP : P → P → BitStr → BitStr → Bool)
    (t u : QuestionType P 7) (a b : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (ha : TypedPredicate.fits t a = true) (hb : TypedPredicate.fits u b = true)
    (hpa : ∀ p c, (p = X ∨ p = Z) → t = .inl p → a = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) =
        CL.toBits (π c))
    (hpb : ∀ p c, (p = X ∨ p = Z) → u = .inl p → b = .pauli c →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters u t (bits b) (bits a)) =
        CL.toBits (π c))
    (hDP : ∀ p q x y, t = .inl p → u = .inl q → a = .pauli x → b = .pauli y →
      DP p q x y = true)
    (h : check U X Z project
      (canonical V lam n Q ((2 ^ n)^lam) parameters t u (bits a) (bits b)) = true) :
    AuxiliaryQuotient.check (padded V hs) X Z π (sourcePredicate V hs) DP t u a b = true := by
  have hh := (check_iff U X Z project _).mp h
  have he : t = u → bits a = bits b := hh.2.2.1
  have hd := directed_sound U X Z project V hV hn hs hQ hR π t u a b hpa hh.2.2.2.1
  have hr := directed_sound U X Z project V hV hn hs hQ hR π u t b a hpb hh.2.2.2.2
  simp only [AuxiliaryQuotient.check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨ha,hb⟩,?_⟩,?_⟩,hd⟩,hr⟩
  · split
    · rename_i htu
      subst u
      have hab := (bits_eq_iff t a b ha hb).mp (he rfl)
      subst b
      simp only [decide_true]
    · rfl
  · rcases t with p | ⟨t,w⟩ <;> rcases u with q | ⟨u,v⟩ <;>
      cases a <;> cases b <;> try rfl
    exact hDP p q _ _ rfl rfl rfl rfl

/-- Soundness for every raw accepted answer, including the canonical parser
round trip needed to interpret same-type byte equality. -/
theorem check_raw_sound (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * ((2 ^ n)^lam) ≤ Q)
    (π : BitStr → Fin Q → CL.𝔽₂) (DP : P → P → BitStr → BitStr → Bool)
    (t u : QuestionType P 7) (a b : BitStr)
    (hpa : ∀ p, (p = X ∨ p = Z) → t = .inl p →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters t u a b) = CL.toBits (π a))
    (hpb : ∀ p, (p = X ∨ p = Z) → u = .inl p →
      project (canonical V lam n Q ((2 ^ n)^lam) parameters u t b a) = CL.toBits (π b))
    (hDP : ∀ p q, t = .inl p → u = .inl q → DP p q a b = true)
    (h : check U X Z project
      (canonical V lam n Q ((2 ^ n)^lam) parameters t u a b) = true) :
    AuxiliaryQuotient.check (padded V hs) X Z π (sourcePredicate V hs) DP t u
      (decode Q t a) (decode Q u b) = true := by
  have hh := (check_iff U X Z project _).mp h
  have ha := bits_decode ((2 ^ n)^lam) t a
    ((format_canonical V lam n Q ((2 ^ n)^lam) t u a b).mp hh.1)
  have hb := bits_decode ((2 ^ n)^lam) u b
    ((format_canonical V lam n Q ((2 ^ n)^lam) u t b a).mp hh.2.1)
  apply check_sound U X Z project V hV hn hs hQ hR π DP t u
    (decode Q t a) (decode Q u b) (decode_fits _ _) (decode_fits _ _)
  · intro p c hp ht hc
    rw [ha,hb]
    subst t
    have : a = c := ParsedAnswer.pauli.inj hc
    subst c
    exact hpa p hp rfl
  · intro p c hp ht hc
    rw [hb,ha]
    subst u
    have : b = c := ParsedAnswer.pauli.inj hc
    subst c
    exact hpb p hp rfl
  · intro p q x y ht hu hx hy
    subst t u
    have hax : a = x := ParsedAnswer.pauli.inj hx
    have hby : b = y := ParsedAnswer.pauli.inj hy
    subst x y
    exact hDP p q rfl rfl
  · simpa only [ha,hb] using h

end MIPRE.Introspection.AuxiliaryDecision
end

end

/- MIPRE.Foundations.Introspection.AdaptiveNextStrategy -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # A returned strategy with its constructed next-prefix invariant

The selected measurement is identified with the next-prefix residual PVM,
including its actual coordinate carrier and the one shared new ancilla.
Any answer decoder may then be applied to the pair of next prefix and
retained answer. This composes the exact invariant closure with the existing
dimension-independent game-value estimate.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the next joint PVM and the
decoded next residual PVMs are measurements of block matrices over the register whose entries are
block matrices over the ancilla `T` with entries in any algebra `𝒜`
(`POVMIn _ (Matrix (ι → F) (ι → F) (Matrix T T 𝒜))`), which is the first player's algebra of the
register model `(Ξ.expandA t₀).reg (ι → F)` of the returned strategy. The reassociation
`Equiv.prodAssoc` of the replacement measurement becomes its push-forward along the exchange of
the two layers, `BipartiteModel.layerSwap`, which commutes with coarse-graining
(`POVMIn.map_pushforward`). The returned strategy is a projective strategy of that model, so its
selected measurement is the decoded next joint PVM itself, with no basis equivalence
(`adaptiveReplacementStrategy_next_at`); the one shared ancilla is `DilationAncilla A K`, in its
fixed state `inl (a₀, 0)`, with the `K` returned by the dilation.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

/-- Coarse-graining a POVM commutes with pushing it forward along a unital `⋆`-homomorphism. -/
theorem POVMIn.map_pushforward {R S X Y : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [PartialOrder R] [StarOrderedRing R] [Ring S] [StarRing S] [Algebra ℂ S] [PartialOrder S]
    [StarOrderedRing S] [Fintype X] [Fintype Y] [DecidableEq Y] (φ : R →⋆ₙₐ[ℂ] S)
    (hφ : φ 1 = 1) (f : X → Y) (M : POVMIn X R) :
    (M.map f).pushforward φ hφ = (M.pushforward φ hφ).map f :=
  POVMIn.ext' fun y => by
    rw [POVMIn.pushforward_op, POVMIn.map_op, POVMIn.map_op, map_sum]
    rfl

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {T : Type*} [Fintype T] [DecidableEq T]

def nextPrefixJointPOVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) :
    POVMIn ((ι → F) × A) (Matrix (ι → F) (ι → F) (Matrix T T 𝒜)) :=
  (nextPrefixJoint_isPVM P hP k a₀ D hD).toPOVMIn

/-- After exchanging the ancilla and register layers, the actual replacement
measurement is exactly the constructed next-prefix PVM with its answer retained. -/
theorem adaptiveReplacementPOVM_next (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) :
    ((adaptiveReplacementPOVM P hP k D hD).pushforward BipartiteModel.layerSwap
        BipartiteModel.layerSwap_one).map (advanceStageAnswer P k) =
      nextPrefixJointPOVM P hP k a₀ D hD := by
  rw [adaptiveReplacementPOVM_reindex]
  refine POVMIn.ext' fun p => ?_
  rw [POVMIn.map_op]
  exact adaptiveReplacementJointOp_next_reassembly P hP k a₀ D p.1 p.2

variable {X Y Ans B : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype Ans] [DecidableEq Ans] [Fintype B] [DecidableEq B]

/-- The next residual measurement on the common decoded answer alphabet. -/
def nextPrefixDecodedPOVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) (g : (ι → F) × A → Ans) (v : ι → F) :
    POVMIn Ans (Matrix (stageRemaining P (k + 1) v → F) (stageRemaining P (k + 1) v → F)
      (Matrix T T 𝒜)) :=
  ((nextPrefixResidual_isPVM P hP k a₀ D hD v).toPOVMIn).map (fun a => g (v, a))

theorem nextPrefixDecodedPOVM_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) (g : (ι → F) × A → Ans) (v : ι → F) :
    IsPVMIn (nextPrefixDecodedPOVM P hP k a₀ D hD g v).op :=
  POVMIn.isPVMIn_map (M := (nextPrefixResidual_isPVM P hP k a₀ D hD v).toPOVMIn)
    (nextPrefixResidual_isPVM P hP k a₀ D hD v) _

/-- Decoding the actual joint measurement gives exactly the sum of the
decoded residual measurements behind the next-prefix projectors. -/
theorem nextPrefixJointPOVM_map_mats (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (a₀ : A) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (hD : ∀ y z, IsPVMIn (D y z)) (g : (ι → F) × A → Ans) (b : Ans) :
    ((nextPrefixJointPOVM P hP k a₀ D hD).map g).op b =
      ∑ v, prefixResidualOp P (k + 1) v ((nextPrefixDecodedPOVM P hP k a₀ D hD g v).op b) := by
  simp only [nextPrefixJointPOVM, nextPrefixDecodedPOVM, POVMIn.map_op,
    IsPVMIn.toPOVMIn_op, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [prefixResidualOp_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : g (v, a) = b
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, prefixResidualOp, smulKron_zero_left, map_zero]

/-- Decoding the retained answer commutes with advancing the concrete
replacement into its next-prefix residual form. -/
theorem adaptiveReplacementPOVM_next_decode (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (a₀ : A)
    (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z))
    (g : (ι → F) × A → Ans) :
    ((adaptiveReplacementPOVM P hP k D hD).map
      (fun p => g (advanceStageAnswer P k p))).pushforward BipartiteModel.layerSwap
        BipartiteModel.layerSwap_one =
      (nextPrefixJointPOVM P hP k a₀ D hD).map g := by
  rw [POVMIn.map_pushforward, ← POVMIn.map_map _ (advanceStageAnswer P k) g,
    adaptiveReplacementPOVM_next]

/-- The actual question-indexed strategy family has the constructed next
form at the selected question; the other questions are still supplied by
the existing registered replacement constructor. -/
theorem registeredReplacement_next_at (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (a₀ : A)
    (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z))
    (MA : X → POVMIn Ans (Matrix (ι → F) (ι → F) 𝒜)) (q : X) (g : (ι → F) × A → Ans) :
    registeredReplacement MA q ((adaptiveReplacementPOVM P hP k D hD).map
      (fun p => g (advanceStageAnswer P k p))) q =
        (nextPrefixJointPOVM P hP k a₀ D hD).map g := by
  rw [registeredReplacement_at, adaptiveReplacementPOVM_next_decode]

/-- The selected measurement's entries satisfy the next induction invariant
with the constructed decoded residual PVM, on the actual remaining register. -/
theorem registeredReplacement_next_mats (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (a₀ : A)
    (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z))
    (MA : X → POVMIn Ans (Matrix (ι → F) (ι → F) 𝒜)) (q : X) (g : (ι → F) × A → Ans)
    (b : Ans) :
    (registeredReplacement MA q ((adaptiveReplacementPOVM P hP k D hD).map
      (fun p => g (advanceStageAnswer P k p))) q).op b =
      ∑ v, prefixResidualOp P (k + 1) v ((nextPrefixDecodedPOVM P hP k a₀ D hD g v).op b) := by
  rw [registeredReplacement_next_at P hP k a₀ D hD MA q g, nextPrefixJointPOVM_map_mats]

variable [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ ℬ] [StarProper ℬ]
  (Ξ : BipartiteModel 𝒞 𝒜 ℬ)

/-- The same selected-measurement identity for the actual projective strategy of the register
model extended by the ancilla, for any ancilla state. -/
theorem adaptiveReplacementStrategy_next_at (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (G : Game X Y Ans B) (hΞ : ‖Ξ.ψ‖ = 1) (a₀ : A) (t₀ : T)
    (MA : X → POVMIn Ans (Matrix (ι → F) (ι → F) 𝒜))
    (MB : Y → POVMIn B (Matrix (ι → F) (ι → F) ℬ)) (q : X)
    (g : (ι → F) × A → Ans)
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op)
    (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) :
    (adaptiveReplacementStrategy Ξ P hP k G hΞ t₀ MA MB q
      (fun p => g (advanceStageAnswer P k p)) hMA hMB D hD).PA q =
      (nextPrefixJointPOVM P hP k a₀ D hD).map g :=
  registeredReplacement_next_at P hP k a₀ D hD MA q g

/-- One quantitative adaptive step returns the next-prefix residual PVMs
and a legal strategy whose selected measurement has exactly that form.
The only structural input concerns the old selected measurement. -/
theorem exists_adaptive_next_strategy (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ)
    (G : Game X Y Ans B) (hΞ : ‖Ξ.ψ‖ = 1) (a₀ : A)
    (MA : X → POVMIn Ans (Matrix (ι → F) (ι → F) 𝒜))
    (MB : Y → POVMIn B (Matrix (ι → F) (ι → F) ℬ)) (q : X)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (hM : ∀ y, IsPVMIn (M y).op)
    (g : (ι → F) × A → Ans)
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op)
    (hselected : MA q = (adaptiveOldJointPOVM P hP k M).map
      (fun p => g (advanceStageAnswer P k p)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : prefixStageMarginalError P hP k Ξ (fun y => (M y).op) ≤ ε)
    (hZ : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wZ) (fun _ => LinearMap.id) ≤ ε)
    (hX : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wX) (fun y => CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) ≤ ε) :
    ∃ (K : ℕ) (D : AdaptiveDilationFamily P k 𝒜 (DilationAncilla A K) A)
      (hD : ∀ y z, IsPVMIn (D y z)),
      (∀ v, IsPVMIn (nextPrefixResidual P hP k a₀ D v)) ∧
      (adaptiveReplacementStrategy Ξ P hP k G hΞ (Sum.inl (a₀, 0)) MA MB q
        (fun p => g (advanceStageAnswer P k p)) hMA hMB D hD).PA q =
        (nextPrefixJointPOVM P hP k a₀ D hD).map g ∧
      |(Ξ.reg (ι → F)).povmValue G MA MB -
        (adaptiveReplacementStrategy Ξ P hP k G hΞ (Sum.inl (a₀, 0)) MA MB q
          (fun p => g (advanceStageAnswer P k p)) hMA hMB D hD).value| ≤
        2 * Real.sqrt (2 * Real.sqrt (56 * Real.sqrt ε)) := by
  obtain ⟨K, D, hD, _, hv⟩ := exists_adaptive_replacement_strategy Ξ P hP k G hΞ a₀
    MA MB q M hM (fun p => g (advanceStageAnswer P k p)) hMA hMB hselected
    hε0 hε1 hmarg hZ hX
  exact ⟨K, D, hD, nextPrefixResidual_isPVM P hP k a₀ D hD,
    adaptiveReplacementStrategy_next_at Ξ P hP k G hΞ a₀ _ MA MB q g hMA hMB D hD, hv⟩

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.HidingRigidityGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Full hiding rigidity from the actual game and extracted Pauli bounds

The X/Hide-zero test supplies the induction base, and the Z/Sample/Introspect
tests supply every prefix estimate. Consequently the final theorem assumes
only the primitive extracted Pauli bounds, actual game success, and the
projectivity needed for the cross-party coarse-grainings. Its bound is uniform
over all hiding levels and includes malformed answer mass.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the measurements are POVMs
in its algebras, and the honest Pauli readouts enter as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical Honest
set_option linter.unusedSectionVars false

/-- A single explicit Bob budget at every hiding level. -/
def hidingPauliBudget (ℓ : ℕ) (e δX ηZ : ℝ) : ℝ :=
  (6:ℝ)^ℓ * ((94 + 48*(ℓ:ℝ)^2)*e + 2*δX + 24*ηZ)

theorem hidingPauliBudget_eq_uniform (ℓ : ℕ) (e δX ηZ : ℝ) :
    hidingPauliBudget ℓ e δX ηZ =
      hidingUniformBudget ℓ e (4*ηZ+12*e) (4*e+2*δX) := by
  unfold hidingPauliBudget hidingUniformBudget hidingStepBudget
  ring

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- Complete hiding rigidity in the extracted register state. There is no
assumed hiding or prefix conclusion, and no symmetry premise on `DP`.
The two primitive Pauli errors are same-party distances: Alice X and Bob Z. -/
theorem hiding_register_rigidity_of_pauli [StarModule ℂ 𝒜] [PartialOrder 𝒜]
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
    {ε δX ηZ : ℝ}
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    (hPX : IsPVMIn (MA (QuestionType.pauli X, qX)).op)
    (hX : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x -
        smulKron 1 (pauliXReadout x)) ≤ δX)
    (hZ : ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2 ≤ ηZ)
    (w : Bool) (hL : (L w).SupportedOn univ)
    (hS : IsPVMIn (MA (QuestionType.sample w, 0)).op)
    (hMA : ∀ j : Fin ℓ, IsPVMIn (MA (QuestionType.hide w j, 0)).op)
    (hMB : ∀ j : Fin ℓ, IsPVMIn (MB (QuestionType.hide w j, 0)).op)
    (j : Fin ℓ) :
    hidingBobError L w hL Ξ MB j ≤
      hidingPauliBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δX ηZ ∧
    hidingAliceError L w hL Ξ MA j ≤ 4*(TypeGraph.edges E X Z ℓ).card*ε +
      2*hidingPauliBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δX ηZ := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hε : 0 ≤ ε := by
    apply le_trans ?_ hfail
    rw [(Ξ.reg (ι → F)).one_sub_povmValue_eq]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((parsedGame E X Z P L projectPauli D DP).μ_nonneg x y)
        ((Ξ.reg (ι → F)).condFail_nonneg hunit x y)
  have hℓ : 0 < ℓ := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hbase := hiding_first_register_rigidity E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail w ⟨0,hℓ⟩ rfl hL qX hqX hPX hX
  have hintro : ∀ k : Fin ℓ, hidingIntroPrefixError L w Ξ MB k ≤
      4*ηZ+12*(TypeGraph.edges E X Z ℓ).card*ε := fun k =>
    introspect_prefix_register_rigidity_bob E X Z P L projectPauli D DP
      Ξ hΞ MA MB hfail qZ hqZ w hL hS hZ k.val
  have h := hiding_register_iteration_uniform E X Z P L projectPauli D DP
    Ξ hΞ MA MB hε hfail w hL hMA hMB hℓ hbase hintro j
  simpa only [hidingPauliBudget_eq_uniform, mul_assoc] using h

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.AdaptiveDualLocal -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The honest dual marginal in the selected mixing coordinates

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the honest dual readout enters
the matrices over `ι → F` with entries in any algebra `𝒜` as `smulKron 1 _`, and the prefix
factorization is an identity there. -/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Weyl Classical Honest
open scoped Kronecker
set_option linter.unusedSectionVars false

/-- A register operator `P ⊗ N`, read along `e : I ≃ J × R` and tensored with `X`, is the block
matrix `(X ⊗ N) ⊗ P` over `J` of block matrices over `R`, read along the split. -/
theorem aOp_registerOp_kron {I J R 𝒜 : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    (e : I ≃ J × R) (X : 𝒜) (P : Matrix J J ℂ) (N : Matrix R R ℂ) :
    smulKron X (registerOp e (P ⊗ₖ N)) = regSplitHom e (smulKron (smulKron X N) P) := by
  ext i i'
  simp only [smulKron_apply, registerOp_apply, regSplitHom_apply, kroneckerMap_apply, mul_smul,
    Matrix.smul_apply]

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {ℓ : ℕ}

theorem synX_coordinateInsert {S : Finset ι}
    (L : (Fin (Fintype.card S) → F) →ₗ[F] (Fin (Fintype.card S) → F))
    (z : Fin (Fintype.card S) → F) :
    synOf wX (fun x => coordinateInsert S (L x)) (coordinateInsert S z) = synOf wX L z := by
  have he (x : Fin (Fintype.card S) → F) : coordinateInsert S (L x) = coordinateInsert S z ↔
      L x = z := by
    constructor
    · intro hx
      simpa only [coordinateRestrict_insert] using congrArg (coordinateRestrict S) hx
    · exact congrArg (coordinateInsert S)
  unfold synOf
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]

/-- The residual dual-X operator reads exactly the current stage's dual
linear map and acts as identity on the next continuation. -/
theorem residualDualOp_stage (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    residualDualOp P k y (coordinateInsert (P.factorOfPrefix k y) z) =
      registerOp (stageSplit P hP k y)
        (synOf wX (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) z ⊗ₖ
          (1 : Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) _ ℂ)) := by
  have hf (x : stageRemaining P k y → F) :
      CLChecks.dualReadout P k y (insertRegister (stageRemaining P k y) x) =
      coordinateInsert (P.factorOfPrefix k y)
        (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y)) (stageSplit P hP k y x).1) := by
    rw [CLChecks.dualReadout_stageLinear hP,
      restrict_insertRegister _ _ (stageFactor_subset_remaining P hP k y)]
    rfl
  unfold residualDualOp
  simp_rw [hf]
  rw [synX_split_first (stageSplit P hP k y)
    (pauliX_coordinateSplit (F := F) _ _ (stageFactor_subset_remaining P hP k y))
    (fun x => coordinateInsert (P.factorOfPrefix k y)
      (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y)) x))]
  rw [synX_coordinateInsert]

/-- The actual honest dual family, including any auxiliary factor, is exactly
the prefix-conditioned current X-dual readout consumed by adaptive mixing. -/
theorem readDualOp_stage_factor {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    smulKron (1 : 𝒜) (readDualOp P k hP (some (y, coordinateInsert (P.factorOfPrefix k y) z))) =
      prefixResidualOp P k y (registerReadout (stageSplit P hP k y)
        wX (CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) z) := by
  rw [readDualOp_prefix_factor P hP, aOp_registerOp_kron, residualDualOp_stage P hP]
  unfold prefixResidualOp registerReadout
  rw [← registerParty_kron_one]

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.ReadRigidityGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Full Read rigidity from game success and primitive Pauli estimates

The complete hiding theorem supplies the input of the actual hiding-to-Read
chain. The resulting estimates hold for every dual prefix and both players,
with one explicit bound independent of the question and answer alphabets.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state is
the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the measurements are POVMs
in its algebras, and the honest readouts enter as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical Honest
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

def readAliceError (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (j : Fin ℓ) : ℝ :=
  ∑ z, (Ξ.reg (ι → F)).xSqNorm
    (((MA (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)).op z)
    (smulKron 1 (readDualOp (L w) j.val hL z))

def readBobError (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) : ℝ :=
  ∑ z, (Ξ.reg (ι → F)).xSqNorm
    (smulKron 1 (readDualOp (L w) j.val hL z))
    (((MB (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)).op z)

/-- Both actual Read families are rigid at every dual prefix. The inputs are
game success and the extracted X/Z estimates, without a Read or hiding
rigidity premise. No projectivity of either Read measurement is needed. -/
theorem read_register_rigidity_of_pauli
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
    {ε δX ηZ : ℝ}
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    (hPX : IsPVMIn (MA (QuestionType.pauli X, qX)).op)
    (hX : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x -
        smulKron 1 (pauliXReadout x)) ≤ δX)
    (hZ : ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2 ≤ ηZ)
    (w : Bool) (hL : (L w).SupportedOn univ)
    (hS : IsPVMIn (MA (QuestionType.sample w, 0)).op)
    (hMA : ∀ j : Fin ℓ, IsPVMIn (MA (QuestionType.hide w j, 0)).op)
    (hMB : ∀ j : Fin ℓ, IsPVMIn (MB (QuestionType.hide w j, 0)).op)
    (j : Fin ℓ) :
    readAliceError L w hL Ξ MA j ≤
      (16*(ℓ:ℝ)^2+8)*((TypeGraph.edges E X Z ℓ).card*ε) +
        4*hidingPauliBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δX ηZ ∧
    readBobError L w hL Ξ MB j ≤
      (32*(ℓ:ℝ)^2+20)*((TypeGraph.edges E X Z ℓ).card*ε) +
        8*hidingPauliBudget ℓ ((TypeGraph.edges E X Z ℓ).card*ε) δX ηZ := by
  have hh := hiding_register_rigidity_of_pauli E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail qX qZ hqX hqZ hPX hX hZ w hL hS hMA hMB j
  have ha := read_register_rigidity_alice E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail w hL j (hMA j) hh.2
  have hb := read_register_rigidity_bob E X Z P L projectPauli D DP
    Ξ hΞ MA MB hfail w hL j (hMA j) hh.2
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hε : 0 ≤ ε := by
    apply le_trans ?_ hfail
    rw [(Ξ.reg (ι → F)).one_sub_povmValue_eq]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((parsedGame E X Z P L projectPauli D DP).μ_nonneg x y)
        ((Ξ.reg (ι → F)).condFail_nonneg hunit x y)
  have he : 0 ≤ ((TypeGraph.edges E X Z ℓ).card:ℝ)*ε :=
    mul_nonneg (Nat.cast_nonneg _) hε
  have hn : ((ℓ-j.val:ℕ):ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast Nat.sub_le ℓ j.val
  have hsq : ((ℓ-j.val:ℕ):ℝ)^2 ≤ (ℓ:ℝ)^2 := by
    have hz : (0:ℝ) ≤ ((ℓ-j.val:ℕ):ℝ) := Nat.cast_nonneg _
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hsq he
  change readAliceError L w hL Ξ MA j ≤ _ at ha
  change readBobError L w hL Ξ MB j ≤ _ at hb
  constructor <;> nlinarith

end MIPRE.Introspection.TypedEstimates

end

end


