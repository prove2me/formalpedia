-- Prove2me | Definitions.hex_a0.hex_b5.Def_NCTBatch225
-- name    : NCTBatch225
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:51:13.151126+00:00
-- url     : https://prove2.me/theorems/a0b5f38b-f045-5cda-abea-d4feccc1f8cf
-- title:
--   Guarding prefixes in the auxiliary decision
-- statement:
--   The guard tests the conditions under which a prefix can be extended. The sampling and hiding estimates constrain the measured registers, and the auxiliary decision program checks the designated relations.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/ProductStageZTests.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AuxiliaryPrefixGuardProgram, MIPRE.Foundations.Introspection.AdaptiveNextFactor, MIPRE.Foundations.Introspection.AuxiliaryDecisionCorrect, MIPRE.Foundations.Introspection.SamplingRigidity, MIPRE.Foundations.Introspection.HidingRigidityOrientation.

import Definitions.hex_75.hex_95.Def_NCTBatch124
import Definitions.hex_6a.hex_c9.Def_NCTBatch217
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_1f.hex_92.Def_NCTBatch161
import Definitions.hex_c0.hex_92.Def_NCTBatch174

/- MIPRE.Foundations.Introspection.AuxiliaryPrefixGuardProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Executable local prefix guards

The question type selects one of the seven fixed scan depths. The full
register width, source program, clock and raw answer remain runtime data.
The caller's format check validates the tuple; here its first field is scanned.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryPrefixGuard
open Cost Cost.PolyTimeFun SourcePadding SourcePadding.Program AuxiliaryProgram
set_option linter.unusedSectionVars false
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]

abbrev Input (P : Type*) := AuxiliarySource.Context × ℕ × QuestionType P 7 × BitStr

def context : PolyTimeFun (Input P) AuxiliarySource.Context := fst
def width : PolyTimeFun (Input P) ℕ := fst.comp snd
def label : PolyTimeFun (Input P) (QuestionType P 7) := fst.comp (snd.comp snd)
def answer : PolyTimeFun (Input P) BitStr := snd.comp (snd.comp snd)
def claim : PolyTimeFun (Input P) BitStr :=
  fst.comp (DynamicParser.tripleParts.comp (answer.pair width))

/-- The endpoint's role selects the source CL function. -/
def contextFor (w : Bool) : PolyTimeFun (Input P) AuxiliarySource.Context :=
  (AuxiliarySource.budget.comp context).pair ((AuxiliarySource.source.comp context).pair
    ((AuxiliarySource.index.comp context).pair ((const w).pair
      ((AuxiliarySource.level.comp context).pair (AuxiliarySource.inputPrefix.comp context)))))

def scan (U : ClockedUniversalMachine) (w : Bool) (k : ℕ) : PolyTimeFun (Input P) Bool :=
  fst.comp ((AuxiliaryScan.program (factorFromContext U) (matrixFromContext U) k).comp
    ((contextFor w).pair claim))

def branch (U : ClockedUniversalMachine) : QuestionType P 7 → PolyTimeFun (Input P) Bool
  | .inr (.hide k, w) => scan U w k.val
  | .inr (.read, w) => scan U w 6
  | _ => const true

/-- A uniform polynomial-time program; finite enumeration chooses control only. -/
def program (U : ClockedUniversalMachine) : PolyTimeFun (Input P) Bool :=
  choose label (branch U) (const true)

@[simp] theorem program_apply (U : ClockedUniversalMachine) (x : Input P) :
    program U x = branch U (label x) x := by
  simp [program]

@[simp] theorem program_pauli (U : ClockedUniversalMachine) (ctx : AuxiliarySource.Context)
    (Q : ℕ) (p : P) (bs : BitStr) : program U (ctx, Q, .inl p, bs) = true := by
  simp [label, branch]

@[simp] theorem program_introspect (U : ClockedUniversalMachine)
    (ctx : AuxiliarySource.Context) (Q : ℕ) (w : Bool) (bs : BitStr) :
    program (P := P) U (ctx, Q, .inr (.introspect, w), bs) = true := by
  simp [label, branch]

@[simp] theorem program_sample (U : ClockedUniversalMachine)
    (ctx : AuxiliarySource.Context) (Q : ℕ) (w : Bool) (bs : BitStr) :
    program (P := P) U (ctx, Q, .inr (.sample, w), bs) = true := by
  simp [label, branch]

theorem contextFor_queryContext (V : Verifier 7) (lam n : ℕ) (v w : Bool)
    (initialLevel : ℕ) {Q : ℕ} (initial : Fin Q → CL.𝔽₂)
    (t : QuestionType P 7) (bs : BitStr) :
    contextFor w (queryContext V lam n v initialLevel initial, Q, t, bs) =
      queryContext V lam n w initialLevel initial := rfl

/-- The scan flag is exactly prefix attainability for the actual bounded,
same-depth padded source. No query correctness assumption remains. -/
theorem scan_correct (U : ClockedUniversalMachine) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (v w : Bool)
    (initialLevel : ℕ) (initial y yp : Fin Q → CL.𝔽₂) (last : BitStr)
    (t : QuestionType P 7) (k : ℕ) (hk : k ≤ 7) :
    scan U w k (queryContext V lam n v initialLevel initial, Q, t,
      AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) last) = true ↔
      ∃ x, ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).truncate k).eval x =
        (depthFamily (firstEmbedding hQ) (sourceFamily V n) w).outputPrefix k y := by
  have hp := (depthFamily_exactlyOn (firstEmbedding hQ) (sourceFamily V n)
    (by omega) (fun w => V.sampler.cl_exactlyOn (2 ^ n) (Player.ofBool w)) w).supportedOn
  have hqueries := AuxiliarySourceScan.queriesCorrectBelow U V hV hn hQ w
    initialLevel initial k hk
  simp only [scan, comp_apply, pair_apply, fst_apply, contextFor_queryContext, claim,
    answer, width, snd_apply, DynamicParser.tripleParts_apply,
    AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _)]
  constructor
  · intro hs
    obtain ⟨x, _, hx⟩ := AuxiliaryScan.program_sound (factorFromContext U)
      (matrixFromContext U) (queryContext V lam n w initialLevel initial) hp y k hqueries hs
    exact ⟨x, hx⟩
  · exact AuxiliaryScan.program_complete (factorFromContext U) (matrixFromContext U)
      (queryContext V lam n w initialLevel initial) hp y k hqueries

/-- Exact Hide guard on the canonical full-register answer encoding. -/
theorem program_hide {PA : Type*} (U : ClockedUniversalMachine) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (v w : Bool)
    (initialLevel : ℕ) (initial y yp z : Fin Q → CL.𝔽₂) (k : Fin 7) :
    program (P := P) U (queryContext V lam n v initialLevel initial, Q, .inr (.hide k, w),
      AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits z)) = true ↔
      PrefixGuard.holds (depthFamily (firstEmbedding hQ) (sourceFamily V n))
        (.inr (.hide k, w) : QuestionType P 7) (.hide y yp z : ParsedAnswer _ BitStr PA) := by
  rw [program_apply]
  change scan U w k.val _ = true ↔ _
  exact scan_correct U V hV hn hQ v w initialLevel initial y yp (CL.toBits z)
    (.inr (.hide k, w)) k.val (by omega)

/-- Exact Read guard; only its first six source stages are required. -/
theorem program_read {PA : Type*} (U : ClockedUniversalMachine) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (v w : Bool)
    (initialLevel : ℕ) (initial y yp : Fin Q → CL.𝔽₂) (a : BitStr) :
    program (P := P) U (queryContext V lam n v initialLevel initial, Q, .inr (.read, w),
      AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) a) = true ↔
      PrefixGuard.holds (depthFamily (firstEmbedding hQ) (sourceFamily V n))
        (.inr (.read, w) : QuestionType P 7) (.read y yp a : ParsedAnswer _ BitStr PA) := by
  rw [program_apply]
  change scan U w 6 _ = true ↔ _
  exact scan_correct U V hV hn hQ v w initialLevel initial y yp a
    (.inr (.read, w)) 6 (by omega)

end MIPRE.Introspection.AuxiliaryPrefixGuard

end
end

/- MIPRE.Foundations.Introspection.AdaptiveNextFactor -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact next-prefix factorization of the adaptive replacement

The old prefix and current Z projector combine into the actual next prefix
projector. The remaining coordinates are transported by their proved set
equality, with the same auxiliary space for every branch.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a dilated residual operator is
a block matrix over the ancilla of block matrices over the remaining coordinates, with entries in
any algebra `𝒜`, so the auxiliary system lives inside the algebra. The reassociation
`((R → F) × H) × A ≃ (R → F) × (H × A)`, which moved the ancilla next to the auxiliary space,
becomes the exchange of the two layers (`BipartiteModel.layerSwap`), which moves the ancilla
inside, next to the algebra; the next residual operator (`nextResidualOp`) is this exchange
relabelled along the set equality of the remaining coordinates, a unital `⋆`-homomorphism along
which projectivity is pushed forward. The entry formulas (`prefixResidualOp_apply`,
`adaptiveReplacementJointOp_apply`) have their entries in the algebra, and the next-prefix
factorization is proved entrywise, as before.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- Transport an assignment between literally equal coordinate subsets. -/
def registerSetEquiv {S T : Finset ι} (h : S = T) : (S → F) ≃ (T → F) where
  toFun x i := x ⟨i, h.symm ▸ i.property⟩
  invFun x i := x ⟨i, h ▸ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nextRemaining_eq (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    stageRemaining P (k + 1) (advancePrefix P k y z) =
      stageRemaining P k y \ P.factorOfPrefix k y :=
  (advancePrefix_remaining hP k y z).trans (stageRemaining_step P k y).symm

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Pull the dilated remaining operator into the actual next-prefix carrier: the ancilla layer is
moved inside (`layerSwap`), and the remaining coordinates are relabelled along their proved set
equality. -/
def nextResidualOp (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F)
    (N : Matrix T T (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
      (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜)) :
    Matrix (stageRemaining P (k + 1) (advancePrefix P k y z) → F)
      (stageRemaining P (k + 1) (advancePrefix P k y z) → F) (Matrix T T 𝒜) :=
  submatrixHom (registerSetEquiv (F := F) (nextRemaining_eq P hP k y z))
    (BipartiteModel.layerSwap N)

theorem nextResidualOp_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F)
    (N : A → Matrix T T (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
      (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜))
    (hN : IsPVMIn N) : IsPVMIn (nextResidualOp P hP k y z ∘ N) :=
  (hN.pushforward BipartiteModel.layerSwap_one).pushforward (submatrixHom_one _)

theorem advancePrefix_fibre (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (hy : y ∈ prefixOutcomes P k)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) (x : ι → F) :
    (P.truncate (k + 1)).eval x = advancePrefix P k y z ↔
      adaptiveLinearOutcome P k x = ⟨y, z⟩ := by
  constructor
  · intro hx
    have hi := advancePrefix_injective hP k
      (a₁ := ⟨⟨(P.truncate k).eval x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩,
        (adaptiveLinearOutcome P k x).2⟩)
      (a₂ := ⟨⟨y, hy⟩, z⟩) ((advancePrefix_eval hP k x).trans hx)
    exact congrArg
      (fun p : (v : ↥(prefixOutcomes P k)) ×
          (Fin (Fintype.card (P.factorOfPrefix k v)) → F) =>
        (⟨p.1.val, p.2⟩ : (v : ι → F) ×
          (Fin (Fintype.card (P.factorOfPrefix k v)) → F))) hi
  · intro hx
    rw [← advancePrefix_adaptiveLinearOutcome hP k x, hx]

/-- An entry of a reinserted residual operator: the entry of the residual operator on the
remaining coordinates if the prefix coordinates agree and lie in the fibre of the prefix, and zero
otherwise. -/
theorem prefixResidualOp_apply (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F)
    (M : Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)
    (x x' : ι → F) :
    prefixResidualOp P k y M x x' =
      if (∀ i ∈ CLChecks.prefixRegister P k y, x i = x' i) ∧ (P.truncate k).eval x = y then
        M (fun i => x i) (fun i => x' i) else 0 := by
  have he : (fun i : CLChecks.prefixRegister P k y => x i) =
      (fun i : CLChecks.prefixRegister P k y => x' i) ↔
      ∀ i ∈ CLChecks.prefixRegister P k y, x i = x' i := by
    constructor
    · intro h i hi; exact congrFun h ⟨i, hi⟩
    · intro h; funext i; exact h i i.property
  have hf : (P.truncate k).eval
      (Honest.insertRegister (CLChecks.prefixRegister P k y)
        (fun i : CLChecks.prefixRegister P k y => x i)) = y ↔
      (P.truncate k).eval x = y := by
    change (P.truncate k).eval (Honest.insertRegister (CLChecks.prefixRegister P k y)
      (ambientSplit (CLChecks.prefixRegister P k y) x).1) = y ↔ _
    rw [Honest.insertRegister_ambientSplit]
    exact (CLChecks.truncate_fibre_proj hP k y x).symm
  rw [prefixResidualOp, regSplitHom_apply, smulKron_apply, Matrix.smul_apply]
  change Honest.prefixProjector P k y (fun i => x i) (fun i => x' i) •
    M (fun i => x i) (fun i => x' i) = _
  simp only [Honest.prefixProjector, readout, Matrix.diagonal_apply, he, hf]
  by_cases ha : ∀ i ∈ CLChecks.prefixRegister P k y, x i = x' i <;>
    by_cases hb : (P.truncate k).eval x = y <;> simp [ha, hb]

theorem adaptiveLinearOutcome_eq_iff (P : CL.CLFun F ι ℓ) (k : ℕ)
    (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) (x : ι → F) :
    adaptiveLinearOutcome P k x = ⟨y, z⟩ ↔
      (P.truncate k).eval x = y ∧
        coordinateLinear (CLChecks.stageLinear P k y)
          (coordinateRestrict (P.factorOfPrefix k y) x) = z := by
  by_cases hy : (P.truncate k).eval x = y
  · subst y
    simp only [adaptiveLinearOutcome, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · have hn : adaptiveLinearOutcome P k x ≠ ⟨y, z⟩ := by
      intro h; exact hy (congrArg Sigma.fst h)
    simp [hn, hy]

theorem coordinateRestrict_eq_iff (S : Finset ι) (x x' : ι → F) :
    coordinateRestrict S x = coordinateRestrict S x' ↔ ∀ i ∈ S, x i = x' i := by
  constructor
  · intro h i hi
    have hh := congrFun h (Fintype.equivFin S ⟨i, hi⟩)
    simpa only [coordinateRestrict, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply] using hh
  · intro h; funext j
    exact h _ ((Fintype.equivFin S).symm j).property

/-- An entry of the reassociated dilation is the readout entry times the entry, with the ancilla
layer inside, of the dilated residual operator on the remaining coordinates. -/
private theorem reassociatedConditionalDilation_apply {V I R Y : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    (e : V ≃ I × R) (Z : Y → Matrix I I ℂ) (Q : Y → A → Matrix T T (Matrix R R 𝒜))
    (p : Y × A) (v v' : V) :
    reassociatedConditionalDilation e Z Q p v v' =
      Z p.1 (e v).1 (e v').1 • BipartiteModel.layerSwap (Q p.1 p.2) (e v).2 (e v').2 := by
  ext t t'
  rfl

theorem adaptiveReplacementJointOp_apply (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) (a : A)
    (x x' : ι → F) :
    adaptiveReplacementJointOp P hP k D ⟨y, (z, a)⟩ x x' =
      if ((∀ i ∈ CLChecks.prefixRegister P k y, x i = x' i) ∧
          (∀ i ∈ P.factorOfPrefix k y, x i = x' i)) ∧
          ((P.truncate k).eval x = y ∧
            coordinateLinear (CLChecks.stageLinear P k y)
              (coordinateRestrict (P.factorOfPrefix k y) x) = z) then
        BipartiteModel.layerSwap (D y z a) (fun i => x i) (fun i => x' i) else 0 := by
  rw [adaptiveReplacementJointOp, prefixResidualOp_apply P hP,
    reassociatedConditionalDilation_apply, ← readout_eq_synOf]
  change (if (∀ i ∈ CLChecks.prefixRegister P k y, x i = x' i) ∧ (P.truncate k).eval x = y then
    readout (coordinateLinear (CLChecks.stageLinear P k y)) z
        (coordinateRestrict (P.factorOfPrefix k y) x)
        (coordinateRestrict (P.factorOfPrefix k y) x') •
      BipartiteModel.layerSwap (D y z a) (fun i => x i) (fun i => x' i) else 0) = _
  simp only [readout, Matrix.diagonal_apply, coordinateRestrict_eq_iff]
  split_ifs <;> simp_all

/-- Every attainable old-prefix block is exactly a next-prefix residual
block. The current coordinate outcome may be outside the linear image;
both sides then vanish, without imposing a support hypothesis on `D`. -/
theorem adaptiveReplacementJointOp_next_factor (P : CL.CLFun F ι ℓ)
    (hP : P.SupportedOn univ) (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A)
    (y : ι → F) (hy : y ∈ prefixOutcomes P k)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) (a : A) :
    adaptiveReplacementJointOp P hP k D ⟨y, (z, a)⟩ =
      prefixResidualOp P (k + 1) (advancePrefix P k y z)
        (nextResidualOp P hP k y z (D y z a)) := by
  refine Matrix.ext fun x x' => ?_
  rw [adaptiveReplacementJointOp_apply, prefixResidualOp_apply P hP]
  have hc : ((∀ i ∈ CLChecks.prefixRegister P (k + 1) (advancePrefix P k y z),
      x i = x' i) ∧ (P.truncate (k + 1)).eval x = advancePrefix P k y z) ↔
      ((∀ i ∈ CLChecks.prefixRegister P k y, x i = x' i) ∧
        (∀ i ∈ P.factorOfPrefix k y, x i = x' i)) ∧
        ((P.truncate k).eval x = y ∧
          coordinateLinear (CLChecks.stageLinear P k y)
            (coordinateRestrict (P.factorOfPrefix k y) x) = z) := by
    rw [advancePrefix_register hP, CLChecks.prefixRegister_step,
      advancePrefix_fibre P hP k y hy, adaptiveLinearOutcome_eq_iff]
    simp only [mem_union, or_imp, forall_and]
  exact if_congr hc.symm rfl rfl

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryDecisionCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Source semantics of the assembled auxiliary branches

The runtime context is instantiated with the existing bounded source
verifier. Every factor and matrix is obtained from its actual clocked
sampler, only at prefixes certified by the scan.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryProgram SourcePadding SourcePadding.Program
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]

variable {parameters : Parameters}

def canonical (V : Verifier 7) (lam n Q R : ℕ) (parameters : Parameters) (t u : QuestionType P 7)
    (a b : BitStr) : Input P 7 :=
  ((queryContext V lam n false 0 (0 : Fin Q → CL.𝔽₂),
    ((Q,R,V.sampler.dim (2 ^ n),V.decider.prog),parameters)),(t,a),(u,b))

def padded {n Q : ℕ} (V : Verifier 7) (hQ : V.sampler.dim (2 ^ n) ≤ Q) :
    Bool → CL.CLFun CL.𝔽₂ (Fin Q) 7 :=
  depthFamily (firstEmbedding hQ) (sourceFamily V n)

theorem padded_supported {n Q : ℕ} (V : Verifier 7)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) :
    (padded V hQ w).SupportedOn Finset.univ :=
  (depthFamily_exactlyOn (firstEmbedding hQ) (sourceFamily V n) (by decide)
    (fun w => V.sampler.cl_exactlyOn _ _) w).supportedOn

theorem directed_canonical (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) (V : Verifier 7) (lam n Q R : ℕ)
    (t u : QuestionType P 7) (a b : BitStr) :
    directed U X Z project (canonical V lam n Q R parameters t u a b) =
      branch U X Z project (route X Z (t,u)).1 (canonical V lam n Q R parameters t u a b) :=
  directed_apply U X Z project _

/-- The Z/Sample edge compares the full register, including padding coordinates. -/
theorem directed_z_sample (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) (V : Verifier 7) (lam n Q R : ℕ)
    (w : Bool) (a : BitStr) (z : Fin Q → CL.𝔽₂) (b : BitStr) :
    let x := canonical V lam n Q R parameters (.inl Z) (.inr (.sample,w)) a
      (AnswerParser.pairBits (CL.toBits z) b)
    directed U X Z project x = true ↔ project x = CL.toBits z := by
  dsimp only
  rw [directed_canonical]
  simp only [route, ↓reduceIte]
  change equal project (fst.comp rightPair) _ = true ↔ _
  rw [equal_iff]
  simp only [comp_apply, rightPair, pair_apply, fst_apply, rightBits, right, width, bounds,
    canonical, snd_apply, DynamicParser.pairParts_apply,
    AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _)]

/-- The actual source Sample call enforces the full padded CL relation. -/
theorem directed_sampling (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q R : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (hQ : 4 ≤ Q) (hR : 3 * R ≤ Q)
    (w : Bool) (y z : Fin Q → CL.𝔽₂) (a b : BitStr) :
    directed U X Z project (canonical V lam n Q R parameters
      (.inr (.introspect,w)) (.inr (.sample,w))
      (AnswerParser.pairBits (CL.toBits y) a) (AnswerParser.pairBits (CL.toBits z) b)) = true ↔
      a.length ≤ R ∧ b.length ≤ R ∧ CLChecks.sampling (padded V hs w) (y,a) (z,b) := by
  rw [directed_canonical]
  simp only [route, ↓reduceIte]
  simp only [branch, show (1 : Fin 8).val = 1 from rfl, comp_apply, pair_apply, metadata,
    finiteFunction_apply, leftType, rightType, left, right, canonical, fst_apply, snd_apply,
    route, ↓reduceIte]
  change ClockedSourceChecks.sampling U (unary (ansBound 5 lam n), V.sampler.prog,
    7,w,2 ^ n,Q,R,V.sampler.dim (2 ^ n),AnswerParser.pairBits (CL.toBits y) a,
      AnswerParser.pairBits (CL.toBits z) b) = true ↔ _
  exact ClockedSourceChecks.sampling_depthFamily U V hV hn (by decide)
    (AuxiliarySourceScan.level_size_le hV.two_le hn (by decide : 6 < 7)) hs hQ hR w y z a b

/-- Introspect/Read retains the ordinary answer cutoff and full-register question. -/
theorem directed_reading (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) (V : Verifier 7) (lam n : ℕ)
    {Q R : ℕ} (hQ : 4 ≤ Q) (hR : 3 * R ≤ Q) (w : Bool)
    (y z zp : Fin Q → CL.𝔽₂) (a b : BitStr) :
    directed U X Z project (canonical V lam n Q R parameters
      (.inr (.introspect,w)) (.inr (.read,w))
      (AnswerParser.pairBits (CL.toBits y) a)
      (AnswerParser.tripleBits (CL.toBits z) (CL.toBits zp) b)) = true ↔
      a.length ≤ R ∧ b.length ≤ R ∧ CLChecks.reading (y,a) (z,zp,b) := by
  rw [directed_canonical]
  simp only [route, ↓reduceIte]
  exact readingCheck_vectors hQ hR (2 ^ n) (V.sampler.dim (2 ^ n)) y z zp a b

/-- The first hiding edge uses the actual source's initial dual quotient. -/
theorem directed_first (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q R : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool)
    (x y yp z : Fin Q → CL.𝔽₂) (a : BitStr)
    (hp : project (canonical V lam n Q R parameters (.inl X) (.inr (.hide 0,w)) a
      (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits z))) = CL.toBits x) :
    directed U X Z project (canonical V lam n Q R parameters (.inl X) (.inr (.hide 0,w)) a
      (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits z))) = true ↔
      AuxiliaryQuotient.hidingPauli (padded V hs w) x (y,yp,z) := by
  rw [directed_canonical]
  simp only [route, Fin.val_zero, and_self, ↓reduceIte]
  simp only [branch, show (5 : Fin 8).val = 5 from rfl, comp_apply, pair_apply]
  simp only [sourceContext, contextWith, metadata, finiteFunction_apply, comp_apply,
    pair_apply, fst_apply, snd_apply, leftType, rightType, left, right, canonical,
    route, Fin.val_zero, and_self, ↓reduceIte]
  simp only [rightTriple, rightBits, right, width, bounds, context, comp_apply, pair_apply,
    fst_apply, snd_apply, DynamicParser.tripleParts_apply]
  change AuxiliaryBoundary.first (factorFromContext U) (matrixFromContext U) (queryContext V lam n w 0 (0 : Fin Q → CL.𝔽₂), project _,
    AnswerParser.tripleParts Q (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits z))) = true ↔ _
  dsimp only [canonical] at hp
  rw [hp, AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _)]
  exact AuxiliaryBoundary.first_correct_of_queries _ _ _ (padded V hs w) x y yp z
    (AuxiliarySourceScan.queriesCorrectAt U V hV hn hs w 0 0 0 (by decide))

/-- The interior hiding edge is exactly the quotient comparison together
with its two legally queried prefix conditions. -/
theorem directed_next (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q R : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (k j : Fin 7) (hk : k.val + 1 = j.val)
    (y yp x z zp t : Fin Q → CL.𝔽₂) :
    directed U X Z project (canonical V lam n Q R parameters (.inr (.hide k,w)) (.inr (.hide j,w))
      (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits x))
      (AnswerParser.tripleBits (CL.toBits z) (CL.toBits zp) (CL.toBits t))) = true ↔
      (∃ a, ((padded V hs w).truncate k.val).eval a = (padded V hs w).outputPrefix k.val y) ∧
      (∃ a, ((padded V hs w).truncate (k.val+1)).eval a = (padded V hs w).outputPrefix (k.val+1) z) ∧
      AuxiliaryQuotient.hidingNext (padded V hs w) k.val (y,yp,x) (z,zp,t) := by
  rw [directed_canonical]
  simp only [route, hk, and_self, ↓reduceIte]
  simp only [branch, show (4 : Fin 8).val = 4 from rfl, choose_apply, comp_apply, snd_apply, metadata, finiteFunction_apply,
    pair_apply, leftType, rightType, left, right, canonical, fst_apply, route, hk,
    and_self, ↓reduceIte, nextBranch]
  simp only [sourceContext, contextWith, metadata, comp_apply, pair_apply, finiteFunction_apply,
    leftType, rightType, left, right, fst_apply, snd_apply, route, hk, and_self, ↓reduceIte]
  simp only [leftTriple, rightTriple, leftBits, rightBits, left, right, width, bounds, context,
    comp_apply, pair_apply, fst_apply, snd_apply, DynamicParser.tripleParts_apply]
  change AuxiliaryHiding.check (factorFromContext U) (matrixFromContext U) k.val (queryContext V lam n w 0 (0 : Fin Q → CL.𝔽₂), AnswerParser.tripleParts Q
    (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits x)), AnswerParser.tripleParts Q
    (AnswerParser.tripleBits (CL.toBits z) (CL.toBits zp) (CL.toBits t))) = true ↔ _
  rw [AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _),
    AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _)]
  rw [← hk]
  exact AuxiliaryHiding.check_correct _ _ _ (padded_supported V hs w) k.val y yp x z zp t
    (fun i hi => AuxiliarySourceScan.queriesCorrectAt U V hV hn hs w 0 0 i (by omega))

/-- The terminal hiding edge compares the penultimate prefixes and full dual labels. -/
theorem directed_last (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q R : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (k : Fin 7) (hk : k.val + 1 = 7)
    (y yp x z zp : Fin Q → CL.𝔽₂) (a : BitStr) :
    directed U X Z project (canonical V lam n Q R parameters (.inr (.hide k,w)) (.inr (.read,w))
      (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits x))
      (AnswerParser.tripleBits (CL.toBits z) (CL.toBits zp) a)) = true ↔
      (∃ b, ((padded V hs w).truncate 6).eval b = (padded V hs w).outputPrefix 6 y) ∧
      (∃ b, ((padded V hs w).truncate 6).eval b = (padded V hs w).outputPrefix 6 z) ∧
      CLChecks.hidingRead (padded V hs w) (y,yp,x) (z,zp,a) := by
  rw [directed_canonical]
  simp only [route, hk, and_self, ↓reduceIte]
  simp only [branch, show (3 : Fin 8).val = 3 from rfl, comp_apply, pair_apply, fst_apply]
  simp only [sourceContext, contextWith, metadata, comp_apply, pair_apply, finiteFunction_apply,
    leftType, rightType, left, right, canonical, fst_apply, snd_apply, route, hk,
    and_self, ↓reduceIte]
  simp only [leftTriple, rightTriple, leftBits, rightBits, left, right, width, bounds, context,
    comp_apply, pair_apply, fst_apply, snd_apply, DynamicParser.tripleParts_apply,
    AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _)]
  exact AuxiliaryBoundary.last_correct _ _ _ (padded_supported V hs w) y yp x z zp
    (fun i hi => AuxiliarySourceScan.queriesCorrectAt U V hV hn hs w 0 0 i (by omega))

/-- The cross-Introspect branch runs the original decision program after
the full source-membership and original-answer guards. -/
theorem directed_cross (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n) (a b : BitStr) :
    let g : SourceCompiler.GuardInput :=
      (2 ^ n,Q,(2 ^ n)^lam,V.sampler.dim (2 ^ n),a,b)
    directed U X Z project (canonical V lam n Q ((2 ^ n)^lam) parameters
      (.inr (.introspect,false)) (.inr (.introspect,true)) a b) = true ↔
      SourceCompiler.GuardReady g ∧ V.decider.Accepts (2 ^ n)
        ((SourceCompiler.leftParts g).1.take (V.sampler.dim (2 ^ n)))
        ((SourceCompiler.rightParts g).1.take (V.sampler.dim (2 ^ n)))
        (SourceCompiler.leftParts g).2 (SourceCompiler.rightParts g).2 := by
  dsimp only
  rw [directed_canonical]
  simp only [route]
  exact ClockedSourceChecks.cross_original U V hV hn (V.sampler.dim (2 ^ n)) a b

end MIPRE.Introspection.AuxiliaryDecision
end

end

/- MIPRE.Foundations.Introspection.SamplingRigidity -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Sampling supplies the Introspect-prefix rigidity input

The actual Z/Sample and Sample/Introspect tests transfer extracted Pauli-Z
rigidity to every Introspect prefix. The only coarse-graining of a distance
is between two projective measurements on opposite parties, so the loss is
independent of the seed and answer alphabets.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the state is the register model
`Ξ.reg (ι → F)` of a normalized auxiliary model, and the honest Z readouts enter as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical Honest
set_option linter.unusedSectionVars false

section Triangle

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {Y : Type*} [Fintype Y]

theorem sampling_replace_bob (S : Y → 𝒜) (Z Q : Y → ℬ) {e η : ℝ}
    (hS : ∑ y, Ψ.xSqNorm (S y) (Z y) ≤ e)
    (hZ : ∑ y, Ψ.snorm (Ψ.πB (Z y - Q y)) ^ 2 ≤ η) :
    ∑ y, Ψ.xSqNorm (S y) (Q y) ≤ 2 * e + 2 * η := by
  have ht := Ψ.sum_snorm_sq_triangle univ (fun y => Ψ.πA (S y))
    (fun y => Ψ.πB (Z y)) (fun y => Ψ.πB (Q y))
  simp only [← map_sub] at ht
  simp only [BipartiteModel.xSqNorm, BipartiteModel.xNorm] at hS ⊢
  linarith only [ht, hS, hZ]

theorem sampling_common_alice (S : Y → 𝒜) (I Q : Y → ℬ) {e η : ℝ}
    (hI : ∑ y, Ψ.xSqNorm (S y) (I y) ≤ e)
    (hQ : ∑ y, Ψ.xSqNorm (S y) (Q y) ≤ η) :
    ∑ y, Ψ.snorm (Ψ.πB (I y - Q y)) ^ 2 ≤ 2 * e + 2 * η := by
  have ht := Ψ.sum_snorm_sq_triangle univ (fun y => Ψ.πB (I y))
    (fun y => Ψ.πA (S y)) (fun y => Ψ.πB (Q y))
  simp only [Ψ.snorm_sub_comm (Ψ.πB (I _)) (Ψ.πA (S _))] at ht
  simp only [← map_sub] at ht
  simp only [BipartiteModel.xSqNorm, BipartiteModel.xNorm] at hI hQ
  linarith only [ht, hI, hQ]

end Triangle

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

theorem introspect_prefix_register_rigidity_bob [StarModule ℂ 𝒜] [PartialOrder 𝒜]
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
    (∑ y, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.introspect w, 0)).map
        (reportedPrefix (L w) j .introspect)).op y -
          smulKron 1 (hidingPrefixOp (L w) j y))) ^ 2) ≤
      4 * η + 12 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hψ : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hsample := aux_pauli_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .sample w Z q hq
    (TypeGraph.symmetric E X Z _ _ (TypeGraph.adj_pauliZ_sample E X Z w))
    sampleSeed (pauliProjection projectPauli)
    (fun a b hab => check_sample_pauliZ_seed L X Z projectPauli D
      (fun p s => DP p s 0 q) w hab)
  have hseed := sampling_replace_bob (Ξ.reg (ι → F))
    (fun z => ((MA (QuestionType.sample w, 0)).map sampleSeed).op z)
    (fun z => ((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z)
    (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) hsample hZ
  have hcoarse := (Ξ.reg (ι → F)).sum_xSqNorm_fibSum_le hψ
    (POVMIn.isPVMIn_map hS sampleSeed)
    (readout_isPVM (some : (ι → F) → Option (ι → F))).toIn.smulKron_one
    (Option.map ((L w).truncate j).eval)
  simp only [sampledQuestionPrefix_mapped, idealZ_prefix_fibSum] at hcoarse
  have hprefix := hcoarse.trans hseed
  have hintro := aux_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .sample .introspect w w (TypeGraph.adj_sample_introspect E X Z w)
    (sampledQuestionPrefix (L w) j) (reportedPrefix (L w) j .introspect)
    (fun a b hab => check_sample_introspect_prefix L X Z projectPauli D
      (fun p s => DP p s 0 0) w hL j hab)
  have ht := sampling_common_alice (Ξ.reg (ι → F))
    (fun y => ((MA (QuestionType.sample w, 0)).map (sampledQuestionPrefix (L w) j)).op y)
    (fun y => ((MB (QuestionType.introspect w, 0)).map
      (reportedPrefix (L w) j .introspect)).op y)
    (fun y => smulKron 1 (hidingPrefixOp (L w) j y))
    hintro hprefix
  exact ht.trans_eq (by ring)

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.HidingRigidityOrientation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Transferring honest hiding rigidity through the actual consistency loop

The two ideal families are exact mirrors on the EPR register with arbitrary
auxiliaries. The parsed game's same-type test therefore transfers Bob's
estimate to Alice with error `4 |E| epsilon + 2 beta`. No symmetry of the
Pauli predicate or of the full game is required.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the EPR register with arbitrary
auxiliaries is the register model `Ξ.reg (ι → F)`, exact mirrors are vector identities, and the
honest families enter as `smulKron 1 _`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical

set_option linter.unusedSectionVars false

/-- An exact ideal mirror and one actual consistency relation transfer
rigidity to the other party without changing the outcome alphabet. -/
theorem sum_xSqNorm_mirror_transfer {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]
    [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) {I : Type*} [Fintype I]
    (M P : I → 𝒜) (N Q : I → ℬ)
    (hmirror : ∀ i, Ψ.π (Ψ.πA (P i)) Ψ.ψ = Ψ.π (Ψ.πB (Q i)) Ψ.ψ) :
    (∑ i, Ψ.xSqNorm (M i) (Q i)) ≤
      2 * (∑ i, Ψ.xSqNorm (M i) (N i)) + 2 * ∑ i, Ψ.xSqNorm (P i) (N i) := by
  have h := Ψ.sum_snorm_sq_triangle univ (fun i => Ψ.πA (M i))
    (fun i => Ψ.πB (N i)) (fun i => Ψ.πB (Q i))
  simp only [xSqNorm_eq_bOp_distance_of_mirror Ψ _ _ _ (hmirror _)]
  simpa only [BipartiteModel.xSqNorm, BipartiteModel.xNorm] using h

namespace TypedEstimates

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

def hidingAliceError (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (j : Fin ℓ) : ℝ :=
  ∑ i, (Ξ.reg (ι → F)).xSqNorm
    (((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
    (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i))

def hidingBobError (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) : ℝ :=
  ∑ i, (Ξ.reg (ι → F)).xSqNorm
    (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i))
    (((MB (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)

theorem hidingBobError_nonneg (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) :
    0 ≤ hidingBobError L w hL Ξ MB j :=
  Finset.sum_nonneg fun _ _ => BipartiteModel.xSqNorm_nonneg _ _ _

/-- The same-type parsed test supplies the orientation transfer. The actual
measurements may be arbitrary POVMs in this lemma. -/
theorem hiding_register_orientation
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
    (w : Bool) (hL : (L w).SupportedOn univ) (j : Fin ℓ) :
    hidingAliceError L w hL Ξ MA j ≤
      4 * (TypeGraph.edges E X Z ℓ).card * ε + 2 * hidingBobError L w hL Ξ MB j := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hloop := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    (Ξ.reg (ι → F)) hunit MA MB hfail (.hide j) (.hide j) w w
    (TypeGraph.adj_self E X Z (.inr (.hide j,w)))
    (hidingCoarse (L w) j.val) (hidingCoarse (L w) j.val)
    (fun a b hab => congrArg (hidingCoarse (L w) j.val)
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have htransfer := sum_xSqNorm_mirror_transfer (Ξ.reg (ι → F))
    (fun i => ((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
    (fun i => smulKron (1 : 𝒜) (Honest.hideCoarseOp (L w) j.val hL i))
    (fun i => ((MB (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
    (fun i => smulKron (1 : ℬ) (Honest.hideCoarseOp (L w) j.val hL i))
    (Honest.hideCoarseOp_registerState_mirror (L w) j.val hL Ξ)
  exact htransfer.trans (by dsimp only [hidingBobError]; linarith)

end TypedEstimates
end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AdaptiveDualMarginal -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual adaptive hiding marginal retaining one dual register -/

noncomputable section
namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem matrix_ite_entry_dual {I J : Type*} (p : Prop) [Decidable p]
    (M N : Matrix I J ℂ) (i : I) (j : J) :
    (if p then M else N) i j = if p then M i j else N i j := by
  by_cases h : p <;> simp [h]

def dualLabel (P : CL.CLFun F ι ℓ) (k : ℕ) (a : HideLabel F ι) : ReadLabel F ι :=
  (a.1, CL.proj (P.factorOfPrefix k a.1) a.2.1)

def dualRegister (P : CL.CLFun F ι ℓ) (k : ℕ) (V : Finset ι)
    (h : P.SupportedOn V) : ReadLabel F ι → Matrix (V → F) (V → F) ℂ :=
  fibSum (hideRegister P k V h) (dualLabel P k)

theorem readDualOp_eq_registerDual (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (p : ReadLabel F ι) :
    readDualOp P k h (some p) = registerOp univRestriction (dualRegister P k univ h p) := by
  unfold readDualOp hideCoarseOp
  rw [show fibSum (fibSum (hideOp P k h) (hideLabelCoarse P k))
      TypedEstimates.hidingForgetTail (some p) =
      fibSum (hideOp P k h) (TypedEstimates.hidingForgetTail ∘ hideLabelCoarse P k) (some p) from
    coarseOp_comp _ _ _ _]
  unfold dualRegister fibSum
  ext x x'
  simp only [registerOp_apply, Matrix.sum_apply, Finset.sum_filter, matrix_ite_entry_dual, Matrix.zero_apply]
  apply Finset.sum_congr rfl
  intro a _
  change (if (TypedEstimates.hidingForgetTail ∘ hideLabelCoarse P k) a = some p then
      hideOp P k h a x x' else 0) =
    (if dualLabel P k a = p then hideOp P k h a x x' else 0)
  by_cases hz : hideOp P k h a = 0
  · simp [hz]
  · have hf := hideOp_prefix_fixed P k h a hz
    have hg : (TypedEstimates.hidingForgetTail ∘ hideLabelCoarse P k) a =
        some (dualLabel P k a) := by
      simp only [TypedEstimates.hidingForgetTail, hideLabelCoarse, hideLabelAnswer,
        TypedEstimates.hidingCoarse, Function.comp_apply, Option.map_some, hf, dualLabel]
    have hc : ((TypedEstimates.hidingForgetTail ∘ hideLabelCoarse P k) a = some p) ↔
        dualLabel P k a = p := by rw [hg, Option.some.injEq]
    exact if_congr hc rfl rfl

theorem dualLabel_join {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (a : HideLabel F ι) (ha : CL.proj (V \ S) a.1 = a.1) :
    dualLabel (.cons S L next) (k + 1) (joinHide S (z, a)) =
      (coordinateInsert S z.1 + a.1,
        CL.proj ((next (coordinateInsert S z.1)).factorOfPrefix k a.1) a.2.1) := by
  have hp := proj_local_add z.1 a.1 ha
  have hs : (next (coordinateInsert S z.1)).factorOfPrefix k a.1 ⊆ V \ S :=
    (CLChecks.factorOfPrefix_subset_prefixRegister _ _ _).trans
      (CLChecks.prefixRegister_subset (h.2 _) _ _)
  simp only [dualLabel, joinHide, CL.CLFun.factorOfPrefix_cons_succ, hp.1, hp.2]
  congr 1
  ext i
  by_cases hi : i ∈ (next (coordinateInsert S z.1)).factorOfPrefix k a.1
  · have hiS := (mem_sdiff.mp (hs hi)).2
    simp [CL.proj_apply, coordinateInsert, hiS]
  · simp [CL.proj_apply, hi]

theorem dualLabel_join_eq_iff {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (a : HideLabel F ι) (ha : CL.proj (V \ S) a.1 = a.1) (y yp : ι → F) :
    dualLabel (.cons S L next) (k + 1) (joinHide S (z, a)) = (y, yp) ↔
      z.1 = coordinateRestrict S y ∧
        dualLabel (next (coordinateInsert S z.1)) k a = (CL.proj Sᶜ y, yp) := by
  rw [dualLabel_join L next h k z a ha]
  simp only [Prod.mk.injEq, dualLabel]
  constructor
  · rintro ⟨hy, hd⟩
    have hp := proj_local_add z.1 a.1 ha
    rw [hy] at hp
    refine ⟨?_, hp.2.symm, hd⟩
    have he := congrArg (coordinateRestrict S) hp.1
    simpa only [← coordinateInsert_restrict, coordinateRestrict_insert] using he.symm
  · rintro ⟨hz, hy, hd⟩
    refine ⟨?_, hd⟩
    rw [hz, hy, coordinateInsert_restrict, CL.proj_add_proj_compl]

theorem localRead_sum_dual {S : Finset ι} (L : CL.RegLinear F S)
    (a : Fin (Fintype.card S) → F) :
    (∑ b, localRead L (a,b)) = synOf wZ (coordinateLinear L) a := by
  simp only [localRead, ← Finset.mul_sum]
  rw [(linear_measurement_isPVM wX isWeylFamily_wX (CL.lperp (coordinateLinear L))).sum_eq_one,
    mul_one]

theorem dualRegister_zero (P : CL.CLFun F ι ℓ) (V : Finset ι) (h : P.SupportedOn V)
    (y yp : ι → F) :
    dualRegister P 0 V h (y,yp) = if y = 0 then
      synOf wX (fun x : V → F => CLChecks.dualReadout P 0 0 (insertRegister V x)) yp else 0 := by
  unfold dualRegister
  rw [hideRegister_zero_fun]
  change coarseOp (dualLabel P 0) (coarseOp (stopHideAnswer P V) (proj wX)) (y,yp) = _
  rw [coarseOp_comp]
  have hf (x : V → F) : dualLabel P 0 (stopHideAnswer P V x) =
      (0, CLChecks.dualReadout P 0 0 (insertRegister V x)) := by
    simp only [dualLabel, stopHideAnswer, firstHideAnswer, dualReadout_first_supported]
  simp only [coarseOp, Function.comp_apply, hf, Finset.sum_filter, Prod.mk.injEq]
  by_cases hy : y = 0
  · subst y
    simp [synOf, Finset.sum_filter]
  · simp [hy, Ne.symm hy]

theorem coarseOp_registerOp {I J A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : I ≃ J) (f : A → B)
    (M : A → Matrix J J ℂ) (b : B) :
    coarseOp f (fun a => registerOp e (M a)) b = registerOp e (coarseOp f M b) := by
  ext i j
  simp only [coarseOp, Matrix.sum_apply, registerOp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Summing out the earlier dual coordinate leaves precisely its Z readout;
the retained prefix still selects the actual continuation. -/
theorem dualRegister_cons_succ {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ) (y yp : ι → F) :
    dualRegister (.cons S L next) (k + 1) V h (y,yp) =
      registerOp (coordinateSplit S V h.1)
        (synOf wZ (coordinateLinear L) (coordinateRestrict S y) ⊗ₖ
          dualRegister (next (CL.proj S y)) k (V \ S) (h.2 _) (CL.proj Sᶜ y,yp)) := by
  change coarseOp (dualLabel (.cons S L next) (k+1))
    (fun a => registerOp (coordinateSplit S V h.1)
      (coarseOp (joinHide S) (adaptiveTensor (localRead L)
        (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S) (h.2 _))) a)) (y,yp) = _
  rw [coarseOp_registerOp, coarseOp_comp]
  apply congrArg (registerOp (coordinateSplit S V h.1))
  have hm : coarseOp (dualLabel (.cons S L next) (k+1) ∘ joinHide S)
      (adaptiveTensor (localRead L)
        (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S) (h.2 _))) (y,yp) =
      ∑ b, localRead L (coordinateRestrict S y,b) ⊗ₖ
        dualRegister (next (CL.proj S y)) k (V \ S) (h.2 _) (CL.proj Sᶜ y,yp) := by
    ext x x'
    simp only [coarseOp, dualRegister, fibSum, Matrix.sum_apply, Finset.sum_filter,
      Fintype.sum_prod_type, adaptiveTensor, Matrix.kroneckerMap_apply, Function.comp_apply,
      matrix_ite_entry_dual, Matrix.zero_apply]
    have ht (a b : Fin (Fintype.card S) → F) (u : HideLabel F ι) :
        (if dualLabel (.cons S L next) (k+1) (joinHide S ((a,b),u)) = (y,yp) then
          localRead L (a,b) x.1 x'.1 *
            hideRegister (next (coordinateInsert S a)) k (V \ S) (h.2 _) u x.2 x'.2 else 0) =
        (if a = coordinateRestrict S y then localRead L (a,b) x.1 x'.1 *
          (if dualLabel (next (coordinateInsert S a)) k u = (CL.proj Sᶜ y,yp) then
            hideRegister (next (coordinateInsert S a)) k (V \ S) (h.2 _) u x.2 x'.2 else 0) else 0) := by
      by_cases hz : hideRegister (next (coordinateInsert S a)) k (V \ S) (h.2 _) u x.2 x'.2 = 0
      · simp [hz]
      · have hu := (hideRegister_entry_supported (next (coordinateInsert S a)) k
          (V \ S) (h.2 _) u x.2 x'.2 hz).1
        simp only [dualLabel_join_eq_iff L next h k (a,b) u hu]
        by_cases ha : a = coordinateRestrict S y <;>
          by_cases hb : dualLabel (next (coordinateInsert S a)) k u = (CL.proj Sᶜ y,yp) <;>
          simp [ha, hb]
    simp_rw [ht]
    simp [Finset.mul_sum, mul_ite, coordinateInsert_restrict]
  rw [hm, ← sum_kronecker_left, localRead_sum_dual]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HidingBaseTests -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual Pauli-X/first-hiding test

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the agreement estimate takes
a model `Ψ` with `‖Ψ.ψ‖ = 1` and measurements `POVMIn _ 𝒜`, `POVMIn _ ℬ`, and is the model
instance of `pauli_aux_agreement_estimate`. The two acceptance statements concern answers only
and are unchanged.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical

set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

theorem hidingCoarse_zero_hide (P : CL.CLFun F ι ℓ) (y yp x : ι → F) :
    hidingCoarse (A := A) (PauliAnswer := PauliAnswer) P 0 (.hide y yp x) =
      some (0, CL.proj (P.factorOfPrefix 0 0) yp, CL.proj (P.factorOfPrefix 0 0)ᶜ x) := by
  have hr : CLChecks.prefixRegister P 1 y = P.factorOfPrefix 0 0 := by
    cases P <;> simp [CLChecks.prefixRegister]
  simp only [hidingCoarse, CL.CLFun.outputPrefix_zero, hr]

/-- This implication is over the complete parsed alphabet; acceptance excludes
every malformed constructor before the Pauli-X comparison is used. -/
theorem hiding_first_accepts
    (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (hab : TypedPredicate.check L X Z projectPauli D DP (.inl X)
      (.inr (.hide k, w)) a b = true) :
    Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a) =
      hidingCoarse (L w) 0 b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP hab
  cases a <;> cases b <;> simp only [TypedPredicate.fits, Bool.false_eq_true, and_false,
    false_and] at hf
  rename_i a y yp x
  have hc := TypedPredicate.check_hiding_pauli L X Z projectPauli D DP w k hk hab
  rw [pauliProjection, Option.map_some, hidingCoarse_zero_hide]
  exact congrArg some (Prod.ext rfl (Prod.ext hc.1.symm hc.2))

/-- Actual game failure controls the first hiding coarse family against the
tested coarse Pauli-X family, on either player's full local carrier. -/
theorem hiding_first_agreement_estimate
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (qX : κ → ZMod 2) (hqX : ∀ z, (P X).eval z = qX) :
    (∑ z, Ψ.xSqNorm
      (((MA (.inl X, qX)).map (fun a =>
        Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a))).op z)
      (((MB (QuestionType.hide w k, 0)).map (hidingCoarse (L w) 0)).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hℓ : 0 < ℓ := by simpa only [hk] using k.isLt
  have heq : k = ⟨0, hℓ⟩ := Fin.ext hk
  have hedge : TypeGraph.Adj E X Z (.inl X) (.inr (.hide k, w)) := by
    subst k
    exact TypeGraph.adj_pauliX_hide_first E X Z hℓ w
  exact pauli_aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail X qX hqX (.hide k) w hedge
    (fun a => Option.map (Honest.firstHideAnswer (L w)) (pauliProjection projectPauli a))
    (hidingCoarse (L w) 0)
    (hiding_first_accepts L X Z projectPauli D (fun p r => DP p r qX 0) w k hk)

end MIPRE.Introspection.TypedEstimates

end
end

/- MIPRE.Foundations.Introspection.GuardedAuxiliaryProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Auxiliary decision with both local prefix guards

The guards are applied to all hiding and Read endpoints, including consistency
loops. This is the executable counterpart of `PrefixGuard.guarded` and makes
its completeness and soundness transports available to the final verifier.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryProgram
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P]

/-- Validate the image condition for the left endpoint's required prefix. -/
def prefixGuard (U : ClockedUniversalMachine) : PolyTimeFun (Input P 7) Bool :=
  (AuxiliaryPrefixGuard.program U).comp (context.pair (width.pair (leftType.pair leftBits)))

/-- The complete auxiliary kernel, including the local image conditions. -/
def guarded (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) : PolyTimeFun (Input P 7) Bool :=
  andCheck (prefixGuard U) (andCheck ((prefixGuard U).comp swap) (check U X Z project))

theorem guarded_iff (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) (x : Input P 7) :
    guarded U X Z project x = true ↔
      prefixGuard U x = true ∧ prefixGuard U (swap x) = true ∧ check U X Z project x = true := by
  simp only [guarded, andCheck_iff, comp_apply]

/-- Guarding only removes accepting tuples. -/
theorem check_of_guarded (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P 7) BitStr) (x : Input P 7)
    (h : guarded U X Z project x = true) : check U X Z project x = true :=
  ((guarded_iff U X Z project x).mp h).2.2

end MIPRE.Introspection.AuxiliaryDecision
end

end

/- MIPRE.Foundations.Introspection.ProductStageZTests -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Actual sampling tests imply coarse Z commutation

The common joint measurement is the actual Sample measurement: one marginal
records its evaluated question and original answer, while the other records
an arbitrary function of its seed. Both marginal estimates are obtained from
the parsed game and the extracted Pauli-Z estimate before applying the joint
commutation theorem. Malformed answers retain a dummy outcome throughout.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the EPR seed beside an
arbitrary auxiliary state is the register model `Ξ.reg (ι → F)` of a normalized model `Ξ`, the
strategy is a pair of POVM families of matrices over `ι → F` with entries in `Ξ`'s algebras, and
the honest computational readouts, complex register matrices, act as `smulKron 1 _` for either
player; the readout of a seed function is a projective measurement of the model
(`IsPVMIn.toPOVMIn`). Coarse-graining a POVM is `POVMIn.map`, and coarse-graining an embedded
register family is `fibSumIn` (`fibSumIn_smulKron_one`). The exact mirror of a readout is the
vector identity `π (πA _) ψ = π (πB _) ψ` of `BipartiteModel.reg_mirror`, and Bob's commutator is
Alice's in the exchanged model `(Ξ.reg (ι → F)).swap`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical Honest
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A C : Type*}
  [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The complete question/answer pair reported at Introspect. -/
def introspectPair : ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × A)
  | .pair y a => some (y, a)
  | _ => none

/-- The full Introspect outcome predicted by an actual Sample answer. -/
def evaluatedSamplePair (P : CL.CLFun F ι ℓ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × A)
  | .pair z a => some (P.eval z, a)
  | _ => none

/-- Any selected seed readout, with a dummy malformed outcome. -/
def sampledCoarseZ (g : (ι → F) → C) (a : ParsedAnswer (ι → F) A PauliAnswer) :
    Option C := (sampleSeed a).map g

/-- A single Sample measurement jointly predicts the full Introspect answer
and the selected computational readout. -/
def sampleJointZ (P : CL.CLFun F ι ℓ) (g : (ι → F) → C)
    (a : ParsedAnswer (ι → F) A PauliAnswer) : Option ((ι → F) × A) × Option C :=
  (evaluatedSamplePair P a, sampledCoarseZ g a)

theorem check_sample_introspect_pair
    (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (w : Bool) {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.sample w) (QuestionType.introspect w) a b = true) :
    evaluatedSamplePair (L w) a = introspectPair b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i z a y b
  have hd := TypedPredicate.check_directed_reversed L X Z projectPauli D DP h
  simp only [TypedPredicate.directed, ↓reduceIte] at hd
  have he : y = (L w).eval z ∧ b = a :=
    @of_decide_eq_true _ (Classical.propDecidable _) hd
  simp only [evaluatedSamplePair, introspectPair, he.1, he.2]

variable [Fintype F] [DecidableEq F] [Fintype A] [Fintype PauliAnswer]
  [Fintype C] [DecidableEq C]

/-- The first marginal of the joint Sample measurement, for a POVM in any ordered `⋆`-ring. -/
theorem sampleJointZ_left (P : CL.CLFun F ι ℓ) (g : (ι → F) → C)
    {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (y : Option ((ι → F) × A)) :
    (∑ c, (M.map (sampleJointZ P g)).op (y, c)) = (M.map (evaluatedSamplePair P)).op y :=
  POVMIn.sum_op_map_prod M (evaluatedSamplePair P) (sampledCoarseZ g) y

/-- The second marginal of the joint Sample measurement, for a POVM in any ordered `⋆`-ring. -/
theorem sampleJointZ_right (P : CL.CLFun F ι ℓ) (g : (ι → F) → C)
    {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (c : Option C) :
    (∑ y, (M.map (sampleJointZ P g)).op (y, c)) = (M.map (sampledCoarseZ g)).op c :=
  POVMIn.sum_op_map_prod' M (evaluatedSamplePair P) (sampledCoarseZ g) c

/-- Processing the actual sampled seed produces the selected seed readout, for a POVM in any
ordered `⋆`-ring. -/
theorem sampledCoarseZ_mapped (g : (ι → F) → C)
    {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (c : Option C) :
    fibSumIn (M.map sampleSeed).op (Option.map g) c = (M.map (sampledCoarseZ g)).op c := by
  rw [fibSumIn, ← POVMIn.map_op, POVMIn.map_map]
  rfl

/-- Ideal Z followed by any classical seed processing is the corresponding
computational readout on the same register. Both are honest register operators, embedded as
`smulKron 1` in the matrices over any algebra. -/
theorem idealZ_coarse_fibSum {R : Type*} [Ring R] [Algebra ℂ R] (g : (ι → F) → C)
    (c : Option C) :
    fibSumIn (fun z => smulKron (1 : R) (readout (some : (ι → F) → Option (ι → F)) z))
      (Option.map g) c = smulKron 1 (readout (fun z => some (g z)) c) := by
  rw [fibSumIn_smulKron_one, ← fibSum_eq_fibSumIn, fibSum_readout]
  rfl

variable [Fintype PauliType] [DecidableEq PauliType] [Fintype κ] [DecidableEq κ]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The actual Introspect operators almost commute with every chosen coarse
Z readout. Its joint witness and both marginal bounds come from actual Sample
measurements and tested game edges; no commutator or marginal estimate is an
extra hypothesis. -/
theorem introspect_coarseZ_commutator_bob [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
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
    (hS : IsPVMIn (MA (QuestionType.sample w, 0)).op)
    (hZ : ∑ z, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))) ^ 2 ≤ η)
    (g : (ι → F) → C) :
    (∑ a, ∑ c, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.introspect w, 0)).map introspectPair).op a *
        smulKron 1 (readout (fun z => some (g z)) c) -
       smulKron 1 (readout (fun z => some (g z)) c) *
        ((MB (QuestionType.introspect w, 0)).map introspectPair).op a)) ^ 2) ≤
      32 * η + 96 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hψ : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hsample := aux_pauli_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .sample w Z q hq
    (TypeGraph.symmetric E X Z _ _ (TypeGraph.adj_pauliZ_sample E X Z w))
    sampleSeed (pauliProjection projectPauli)
    (fun a b hab => check_sample_pauliZ_seed L X Z projectPauli D
      (fun p s => DP p s 0 q) w hab)
  have hseed := sampling_replace_bob (Ξ.reg (ι → F))
    (fun z => ((MA (QuestionType.sample w, 0)).map sampleSeed).op z)
    (fun z => ((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z)
    (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) hsample hZ
  have hcoarse := (Ξ.reg (ι → F)).sum_xSqNorm_fibSum_le hψ
    (POVMIn.isPVMIn_map hS sampleSeed)
    (readout_isPVM (some : (ι → F) → Option (ι → F))).toIn.smulKron_one (Option.map g)
  simp only [sampledCoarseZ_mapped, idealZ_coarse_fibSum] at hcoarse
  have hright := hcoarse.trans hseed
  have hleft := aux_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .sample .introspect w w (TypeGraph.adj_sample_introspect E X Z w)
    (evaluatedSamplePair (L w)) introspectPair
    (fun a b hab => check_sample_introspect_pair L X Z projectPauli D
      (fun p s => DP p s 0 0) w hab)
  let N : POVMIn (Option C) (Matrix (ι → F) (ι → F) ℬ) :=
    (readout_isPVM (fun z : ι → F => some (g z))).toIn.smulKron_one.toPOVMIn
  have ht := coarse_joint_commutator_bound (Ξ.reg (ι → F)).swap
    ((MB (QuestionType.introspect w, 0)).map introspectPair) N
    (MA (QuestionType.sample w, 0)) hS (sampleJointZ (L w) g)
  simp only [coarseJointLeftError, coarseJointRightError, sampleJointZ_left,
    sampleJointZ_right, N, IsPVMIn.toPOVMIn_op, BipartiteModel.xSqNorm_swap,
    BipartiteModel.stateSqNorm, BipartiteModel.stateNorm, BipartiteModel.swap_toStateModel,
    BipartiteModel.swap_πA] at ht
  linarith only [ht, hleft, hright]

/-- Every computational seed readout has an exact mirror on the register model of any bipartite
auxiliary model. -/
theorem coarseZ_registerState_mirror (g : (ι → F) → C) (c : C) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) :
    (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πA (smulKron 1 (readout g c))) (Ξ.reg (ι → F)).ψ =
      (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πB (smulKron 1 (readout g c))) (Ξ.reg (ι → F)).ψ := by
  have he := Ξ.reg_mirror (readout g c)
  rwa [show (readout g c)ᵀ = readout g c from Matrix.diagonal_transpose _] at he

/-- Alice's coarse Z commutator from the same primitive Bob-Z guarantee.
The actual Sample consistency loop transfers the fine seed estimate before
any coarse-graining. There is no additional Alice extraction hypothesis. -/
theorem introspect_coarseZ_commutator_alice [StarModule ℂ 𝒜] [PartialOrder 𝒜]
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
    (g : (ι → F) → C) :
    (∑ a, ∑ c, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.introspect w, 0)).map introspectPair).op a *
        smulKron 1 (readout (fun z => some (g z)) c) -
       smulKron 1 (readout (fun z => some (g z)) c) *
        ((MA (QuestionType.introspect w, 0)).map introspectPair).op a)) ≤
      64 * η + 224 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hψ : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hsample := aux_pauli_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .sample w Z q hq
    (TypeGraph.symmetric E X Z _ _ (TypeGraph.adj_pauliZ_sample E X Z w))
    sampleSeed (pauliProjection projectPauli)
    (fun a b hab => check_sample_pauliZ_seed L X Z projectPauli D
      (fun p s => DP p s 0 q) w hab)
  have hseed := sampling_replace_bob (Ξ.reg (ι → F))
    (fun z => ((MA (QuestionType.sample w, 0)).map sampleSeed).op z)
    (fun z => ((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z)
    (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) hsample hZ
  have hdist := hseed
  simp only [xSqNorm_eq_stateSqNorm_of_mirror _ _ _ _
    (coarseZ_registerState_mirror (some : (ι → F) → Option (ι → F)) _ Ξ)] at hdist
  have hloop := aux_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .sample .sample w w (TypeGraph.adj_self E X Z (QuestionType.sample w))
    sampleSeed sampleSeed (fun a b hab => congrArg sampleSeed
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have hseedB := (Ξ.reg (ι → F)).sum_xSqNorm_le_of_two_step
    (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))
    (fun z => ((MA (QuestionType.sample w, 0)).map sampleSeed).op z)
    (fun z => ((MB (QuestionType.sample w, 0)).map sampleSeed).op z) hdist hloop
  have hcoarse := (Ξ.reg (ι → F)).sum_xSqNorm_fibSum_le hψ
    (readout_isPVM (some : (ι → F) → Option (ι → F))).toIn.smulKron_one
    (POVMIn.isPVMIn_map hS sampleSeed) (Option.map g)
  simp only [sampledCoarseZ_mapped, idealZ_coarse_fibSum] at hcoarse
  have hright := hcoarse.trans hseedB
  have hleft := aux_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    .introspect .sample w w
    (TypeGraph.symmetric E X Z _ _ (TypeGraph.adj_sample_introspect E X Z w))
    introspectPair (evaluatedSamplePair (L w)) (fun a b hab => by
      have hf := TypedPredicate.check_formats L X Z projectPauli D (fun p s => DP p s 0 0) hab
      cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
      rename_i y a z b
      have he := TypedPredicate.check_sampling L X Z projectPauli D
        (fun p s => DP p s 0 0) w hab
      exact congrArg some (Prod.ext he.1 he.2))
  let N : POVMIn (Option C) (Matrix (ι → F) (ι → F) 𝒜) :=
    (readout_isPVM (fun z : ι → F => some (g z))).toIn.smulKron_one.toPOVMIn
  have ht := coarse_joint_commutator_bound (Ξ.reg (ι → F))
    ((MA (QuestionType.introspect w, 0)).map introspectPair) N
    (MB (QuestionType.sample w, 0)) hS (sampleJointZ (L w) g)
  simp only [coarseJointLeftError, coarseJointRightError, sampleJointZ_left,
    sampleJointZ_right, N, IsPVMIn.toPOVMIn_op] at ht
  linarith only [ht, hleft, hright]

end MIPRE.Introspection.TypedEstimates

end

end


