-- Prove2me | Definitions.hex_6a.hex_c9.Def_NCTBatch217
-- name    : NCTBatch217
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:48:41.55456+00:00
-- url     : https://prove2.me/theorems/6ac91f7b-fabb-5e91-ac56-950c62f8ecf8
-- title:
--   Extending an adaptive prefix
-- statement:
--   The register and reindexing maps transport the current answer to the next question. The replacement inequalities and correctness of the sampling programs permit the measured prefix to advance by one stage.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AuxiliarySourceScan.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.TypedQuotientReindex, MIPRE.Foundations.Introspection.SamplingRegister, MIPRE.Foundations.Introspection.AuxiliaryHidingNextProgram, MIPRE.Foundations.Introspection.ClockedSourceChecks, MIPRE.Foundations.Introspection.AdaptivePrefixExtension.

import Definitions.hex_1c.hex_96.Def_NCTBatch214
import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_ce.hex_12.Def_NCTBatch208
import Definitions.hex_02.hex_4b.Def_NCTBatch182
import Definitions.hex_c0.hex_92.Def_NCTBatch174
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_75.hex_95.Def_NCTBatch124
import Definitions.hex_4e.hex_6c.Def_NCTBatch053
import Definitions.hex_c3.hex_75.Def_NCTBatch051

/- MIPRE.Foundations.Introspection.TypedQuotientReindex -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exact game and PCC transport of quotient answers between coordinate types

The strategy transport of the soundness direction, `reindexedStrategy`, is stated in a bipartite
model (Phase 4 of `planning/mipco-track.md`): it relabels the answers of a projective strategy of
the quotient game along the answer equivalence (`BipartiteModel.ProjStrat.relabel`), in the same
model, and keeps its value (`reindexedStrategy_value`). Each of its effects is the original effect
at the pulled-back answer (`reindexedStrategy_PA_op`, `reindexedStrategy_PB_op`), through
`POVMIn.map_equiv_op` and `BipartiteModel.ProjStrat.relabel_PA_op`/`relabel_PB_op`.
-/

noncomputable section

namespace MIPRE

/-! ## Effects of a relabelled strategy

These belong with `POVMIn.map` (`MIPRE/Foundations/Measurement.lean`) and `ProjStrat.relabel`
(`MIPRE/Foundations/ModelStrategy.lean`), and are here until those modules are next rebuilt. -/

/-- **Relabelling a POVM along an equivalence of its outcomes**: the effect of an outcome is the
original effect of its preimage. -/
theorem POVMIn.map_equiv_op {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (M : POVMIn X R) (y : Y) : (M.map e).op y = M.op (e.symm y) := by
  have h : Finset.univ.filter (fun x => e x = y) = {e.symm y} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Equiv.eq_symm_apply]
  rw [POVMIn.map_op, h, Finset.sum_singleton]

namespace BipartiteModel.ProjStrat

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {X Y A B X' Y' A' B' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
  {G : Game X Y A B}

/-- A relabelled first-player effect is the original effect at the relabelled question and
answer. -/
theorem relabel_PA_op (S : M.ProjStrat G) (G' : Game X' Y' A' B') (eX : X' ≃ X) (eY : Y' ≃ Y)
    (eA : A' ≃ A) (eB : B' ≃ B) (x' : X') (a' : A') :
    ((S.relabel G' eX eY eA eB).PA x').op a' = (S.PA (eX x')).op (eA a') :=
  POVMIn.map_equiv_op eA.symm (S.PA (eX x')) a'

/-- A relabelled second-player effect is the original effect at the relabelled question and
answer. -/
theorem relabel_PB_op (S : M.ProjStrat G) (G' : Game X' Y' A' B') (eX : X' ≃ X) (eY : Y' ≃ Y)
    (eA : A' ≃ A) (eB : B' ≃ B) (y' : Y') (b' : B') :
    ((S.relabel G' eX eY eA eB).PB y').op b' = (S.PB (eY y')).op (eB b') :=
  POVMIn.map_equiv_op eB.symm (S.PB (eY y')) b'

end BipartiteModel.ProjStrat

end MIPRE

namespace MIPRE.Introspection.AuxiliaryQuotient
open Finset CL CLChecks Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
variable {F ι κ A PA PT Q : Type*} [Field F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ℓ : ℕ}

theorem prefix_attained_reindex (e : ι ≃ κ) (P : CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    (∃ x, ((P.reindex e).truncate k).eval x =
      (P.reindex e).outputPrefix k (reindexEquiv e y)) ↔
      ∃ x, (P.truncate k).eval x = P.outputPrefix k y := by
  rw [CLFun.truncate_reindex, outputPrefix_reindex]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨(reindexEquiv e).symm x, ?_⟩
    rw [CLFun.eval_reindex'] at hx
    exact (reindexEquiv e).injective hx
  · rintro ⟨x,hx⟩
    exact ⟨reindexEquiv e x, by rw [CLFun.eval_reindex, hx]⟩

theorem prefixGuard_reindex (e : ι ≃ κ) (L : Bool → CLFun F ι ℓ)
    (t : QuestionType PT ℓ) (a : ParsedAnswer (ι → F) A PA) :
    PrefixGuard.holds (fun w => (L w).reindex e) t (answerEquiv e a) ↔
      PrefixGuard.holds L t a := by
  rcases t with p | ⟨t,w⟩
  · cases a <;> rfl
  · cases t <;> cases a <;> try rfl
    all_goals exact prefix_attained_reindex e _ _ _

variable [Fintype F] [DecidableEq F] [Fintype A] [Fintype PA]
  [Fintype PT] [DecidableEq PT] [Fintype Q] [DecidableEq Q]
  (e : ι ≃ κ) (E : PT → PT → Bool) (X Z : PT)
  (P : PT → CLFun (ZMod 2) Q 3) (L : Bool → CLFun F ι ℓ)
  (project : PA → ι → F) (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PT → PT → (Q → ZMod 2) → (Q → ZMod 2) → PA → PA → Bool)

abbrev reindexedGame := game E X Z P (fun w => (L w).reindex e)
  (fun a => reindexEquiv e (project a))
  (fun x y => D ((reindexEquiv e).symm x) ((reindexEquiv e).symm y)) DP

theorem reindexedGame_D (q r : CL.Detyping.Question (QuestionType PT ℓ) Q)
    (a b : ParsedAnswer (ι → F) A PA) :
    (reindexedGame e E X Z P L project D DP).D q r (answerEquiv e a) (answerEquiv e b) =
      (game E X Z P L project D DP).D q r a b :=
  check_reindex e L X Z project D _ _ _ _ _

section Model

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {Ψ : BipartiteModel 𝒞 𝒜 ℬ}

/-- Carry a projective strategy to the concrete coordinate numbering, in the same model: its
answers relabelled along the answer equivalence. -/
abbrev reindexedStrategy (S : Ψ.ProjStrat (game E X Z P L project D DP)) :
    Ψ.ProjStrat (reindexedGame e E X Z P L project D DP) :=
  S.relabel _ (Equiv.refl _) (Equiv.refl _) (answerEquiv e).symm (answerEquiv e).symm

theorem reindexedStrategy_value (S : Ψ.ProjStrat (game E X Z P L project D DP)) :
    (reindexedStrategy e E X Z P L project D DP S).value = S.value := by
  apply S.value_relabel _ (Equiv.refl _) (Equiv.refl _) (answerEquiv e).symm (answerEquiv e).symm
    (fun _ _ => rfl)
  intro q r a b
  obtain ⟨a,rfl⟩ := (answerEquiv (F := F) (A := A) (PA := PA) e).surjective a
  obtain ⟨b,rfl⟩ := (answerEquiv (F := F) (A := A) (PA := PA) e).surjective b
  simpa only [Equiv.refl_apply, Equiv.symm_apply_apply] using
    reindexedGame_D e E X Z P L project D DP q r a b

/-- A reindexed first-player effect is the original effect at the pulled-back answer. -/
theorem reindexedStrategy_PA_op (S : Ψ.ProjStrat (game E X Z P L project D DP))
    (q : CL.Detyping.Question (QuestionType PT ℓ) Q) (a : ParsedAnswer (κ → F) A PA) :
    ((reindexedStrategy e E X Z P L project D DP S).PA q).op a =
      (S.PA q).op ((answerEquiv e).symm a) :=
  S.relabel_PA_op _ _ _ _ _ q a

/-- A reindexed second-player effect is the original effect at the pulled-back answer. -/
theorem reindexedStrategy_PB_op (S : Ψ.ProjStrat (game E X Z P L project D DP))
    (q : CL.Detyping.Question (QuestionType PT ℓ) Q) (a : ParsedAnswer (κ → F) A PA) :
    ((reindexedStrategy e E X Z P L project D DP S).PB q).op a =
      (S.PB q).op ((answerEquiv e).symm a) :=
  S.relabel_PB_op _ _ _ _ _ q a

end Model

variable [DecidableEq A] [DecidableEq PA]

abbrev originalPCC (S : SyncStrategy (reindexedGame e E X Z P L project D DP).doubled) :
    SyncStrategy (game E X Z P L project D DP).doubled :=
  S.relabel _ (Equiv.refl _) (answerEquiv e)

theorem originalPCC_isPCC
    (S : SyncStrategy (reindexedGame e E X Z P L project D DP).doubled) (hS : S.IsPCC) :
    (originalPCC e E X Z P L project D DP S).IsPCC :=
  SyncStrategy.isPCC_relabel hS _ _ _ (fun _ _ => rfl)

theorem originalPCC_value
    (S : SyncStrategy (reindexedGame e E X Z P L project D DP).doubled) :
    (originalPCC e E X Z P L project D DP S).value = S.value := by
  apply S.value_relabel _ (Equiv.refl _) (answerEquiv e) (fun _ _ => rfl)
  intro q r a b
  simp only [Game.doubled_D, Equiv.refl_apply, reindexedGame_D]

@[simp] theorem originalPCC_dimension
    (S : SyncStrategy (reindexedGame e E X Z P L project D DP).doubled) :
    (originalPCC e E X Z P L project D DP S).d = S.d := rfl

theorem originalPCC_prefixGuard
    (S : SyncStrategy (reindexedGame e E X Z P L project D DP).doubled)
    (hS : ∀ q a, S.P.M q a ≠ 0 →
      PrefixGuard.holds (fun w => (L w).reindex e) q.2.1 a)
    (q : Bool × CL.Detyping.Question (QuestionType PT ℓ) Q)
    (a : ParsedAnswer (ι → F) A PA)
    (ha : (originalPCC e E X Z P L project D DP S).P.M q a ≠ 0) :
    PrefixGuard.holds L q.2.1 a :=
  (prefixGuard_reindex e L q.2.1 a).mp (hS q (answerEquiv e a) ha)

/-- Carry the same honest operators to the concrete coordinate numbering. -/
abbrev reindexedPCC (S : SyncStrategy (game E X Z P L project D DP).doubled) :
    SyncStrategy (reindexedGame e E X Z P L project D DP).doubled :=
  S.relabel _ (Equiv.refl _) (answerEquiv e).symm

@[simp] theorem reindexedPCC_dimension
    (S : SyncStrategy (game E X Z P L project D DP).doubled) :
    (reindexedPCC e E X Z P L project D DP S).d = S.d := rfl

end MIPRE.Introspection.AuxiliaryQuotient
end

end

/- MIPRE.Foundations.Introspection.SamplingRegister -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The actual sampling outcomes and their ideal prefix readouts

All maps retain a dummy outcome for malformed answers. Coarse-graining the
ideal computational-basis measurement gives exactly the prefix measurement
used by the hiding induction, on the full ambient outcome alphabet.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): nothing here involves a state,
so the translation is of the operators. A measurement is a POVM in any ordered `⋆`-ring (a
player's algebra; in the register model `Ξ.reg (ι → F)`, the matrices over `ι → F` with entries in
`Ξ`'s algebras), coarse-graining is `fibSumIn`, and the ideal Z readout and the hiding prefix,
honest register operators over `ℂ`, stay concrete and enter the matrices over any algebra as
`smulKron 1`, through which coarse-graining passes (`fibSumIn_smulKron_one`). The coarse-graining
of a readout (`fibSum_readout`) is an identity of complex register matrices and is unchanged.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

/-- Coarse-graining a computational readout reads the composite function. -/
theorem fibSum_readout {I Y Z : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (f : I → Y) (g : Y → Z) (z : Z) :
    fibSum (readout f) g z = readout (g ∘ f) z := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [fibSum, readout, Matrix.sum_apply, eq_comm]
  · simp [fibSum, readout, Matrix.sum_apply, hij]

namespace TypedEstimates

variable {PauliType PauliAnswer F ι A : Type*}
  [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The seed reported by a Sample answer. -/
def sampleSeed : ParsedAnswer (ι → F) A PauliAnswer → Option (ι → F)
  | .pair z _ => some z
  | _ => none

/-- The actual sampled question prefix, rather than the reported Introspect prefix. -/
def sampledQuestionPrefix (P : CL.CLFun F ι ℓ) (j : ℕ)
    (a : ParsedAnswer (ι → F) A PauliAnswer) : Option (ι → F) :=
  (sampleSeed a).map (P.truncate j).eval

variable (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)

/-- The actual reversed Z/Sample edge compares the sampled seed with Bob's
projected Pauli answer; wrong constructors cannot be accepted. -/
theorem check_sample_pauliZ_seed (w : Bool)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.sample w) (QuestionType.pauli Z) a b = true) :
    sampleSeed a = pauliProjection projectPauli b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i z a b
  have hd := TypedPredicate.check_directed_reversed L X Z projectPauli D DP h
  simp only [TypedPredicate.directed, ↓reduceIte] at hd
  have he : projectPauli b = z := of_decide_eq_true hd
  exact congrArg some he.symm

/-- The actual Sample/Introspect edge preserves every CL prefix, with no
assumption that the claimed question is already in the CL image. -/
theorem check_sample_introspect_prefix (w : Bool) (hL : (L w).SupportedOn univ)
    (j : ℕ) {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.sample w) (QuestionType.introspect w) a b = true) :
    sampledQuestionPrefix (L w) j a = reportedPrefix (L w) j .introspect b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i z a y b
  have hd := TypedPredicate.check_directed_reversed L X Z projectPauli D DP h
  simp only [TypedPredicate.directed, ↓reduceIte] at hd
  have he : y = (L w).eval z ∧ b = a :=
    @of_decide_eq_true _ (Classical.propDecidable _) hd
  simp only [sampledQuestionPrefix, sampleSeed, Option.map_some, reportedPrefix, he.1,
    hL.outputPrefix_eval]

variable [Fintype F] [DecidableEq F] [Fintype A] [Fintype PauliAnswer]

/-- Processing the actual sampled seed produces the actual sampled-prefix POVM, for a POVM in any
ordered `⋆`-ring. -/
theorem sampledQuestionPrefix_mapped (P : CL.CLFun F ι ℓ) (j : ℕ)
    {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (y : Option (ι → F)) :
    fibSumIn (M.map sampleSeed).op (Option.map (P.truncate j).eval) y =
      (M.map (sampledQuestionPrefix P j)).op y := by
  rw [fibSumIn, ← POVMIn.map_op, POVMIn.map_map]
  rfl

/-- The same processing of ideal Z projectors is precisely the hiding prefix,
including its zero malformed outcome and every impossible ambient prefix. Both are honest
register operators, embedded as `smulKron 1` in the matrices over any algebra. -/
theorem idealZ_prefix_fibSum {R : Type*} [Ring R] [Algebra ℂ R] (P : CL.CLFun F ι ℓ) (j : ℕ)
    (y : Option (ι → F)) :
    fibSumIn (fun z => smulKron (1 : R) (readout (some : (ι → F) → Option (ι → F)) z))
      (Option.map (P.truncate j).eval) y = smulKron 1 (Honest.hidingPrefixOp P j y) := by
  rw [fibSumIn_smulKron_one, ← fibSum_eq_fibSumIn, fibSum_readout]
  rfl

end TypedEstimates
end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryHidingNextProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The complete executable interior hiding edge

Only the prefixes needed by the edge are scanned. On successful scans, all
factor and matrix queries are legal and the core inputs are exact. Acceptance
is precisely prefix attainability together with the quotient hiding predicate.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryHiding
open Cost Cost.PolyTimeFun CLChecks AuxiliaryScan LowDegree.BinaryLinear
open AuxiliaryProgram (andCheck andCheck_iff)

abbrev Input := AuxiliarySource.Context × Triple × Triple

def sourceContext : PolyTimeFun Input AuxiliarySource.Context := fst
def leftAnswer : PolyTimeFun Input Triple := fst.comp snd
def rightAnswer : PolyTimeFun Input Triple := snd.comp snd
def leftInput : PolyTimeFun Input AuxiliaryScan.Input := sourceContext.pair (fst.comp leftAnswer)
def rightInput : PolyTimeFun Input AuxiliaryScan.Input := sourceContext.pair (fst.comp rightAnswer)
def leftScan (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ) : PolyTimeFun Input State :=
  (program f m k).comp leftInput
def rightScan (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ) : PolyTimeFun Input State :=
  (program f m k).comp rightInput

def prepare (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ) : PolyTimeFun Input CoreInput :=
  let lpre := fst.comp (snd.comp (leftScan f m k))
  let rpre := fst.comp (snd.comp (rightScan f m k))
  let old := (registers f m (k + 1)).comp rightInput
  let next := (registers f m (k + 2)).comp rightInput
  let fresh := (factorAt f m (k + 1)).comp rightInput
  let mat := m.comp ((nextContext (k + 1)).comp (rightInput.pair (rightScan f m (k + 1))))
  (lpre.pair rpre).pair ((leftAnswer.pair rightAnswer).pair
    (old.pair (next.pair (fresh.pair mat))))

def check (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ) : PolyTimeFun Input Bool :=
  andCheck (fst.comp (leftScan f m k)) <|
    andCheck (fst.comp (rightScan f m (k + 1))) (core.comp (prepare f m k))

theorem prepare_correct (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (k : ℕ) (y yp x z zp t : Fin n → CL.𝔽₂)
    (hq : ∀ j ≤ k + 1, QueriesCorrectAt f m ctx P j)
    (hy : ∃ a, (P.truncate k).eval a = P.outputPrefix k y)
    (hz : ∃ a, (P.truncate (k + 1)).eval a = P.outputPrefix (k + 1) z) :
    prepare f m k (ctx, (CL.toBits y, CL.toBits yp, CL.toBits x),
        (CL.toBits z, CL.toBits zp, CL.toBits t)) =
      ((CL.toBits (P.outputPrefix k y), CL.toBits (P.outputPrefix k z)),
       ((CL.toBits y, CL.toBits yp, CL.toBits x), (CL.toBits z, CL.toBits zp, CL.toBits t)),
       (CL.indicatorBits (prefixRegister P (k + 1) z),
        CL.indicatorBits (prefixRegister P (k + 2) z),
        CL.indicatorBits (P.factorOfPrefix (k + 1) z),
        matrixBits (LinearMap.toMatrix' (P.mapOfPrefix (k + 1) z)))) := by
  have hz0 : ∃ a, (P.truncate k).eval a = P.outputPrefix k z := by
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, earlier_attained hP (by omega) z a ha⟩
  obtain ⟨a, hls, _⟩ := program_sound f m ctx hP y k
    (fun j hj => hq j (by omega))
    (program_complete f m ctx hP y k (fun j hj => hq j (by omega)) hy)
  obtain ⟨b, hrs, _⟩ := program_sound f m ctx hP z k
    (fun j hj => hq j (by omega))
    (program_complete f m ctx hP z k (fun j hj => hq j (by omega)) hz0)
  obtain ⟨c, hrn, hc⟩ := program_sound f m ctx hP z (k + 1)
    (fun j hj => hq j (by omega))
    (program_complete f m ctx hP z (k + 1) (fun j hj => hq j (by omega)) hz)
  have hro := registers_correct f m ctx hP z (k + 1)
    (fun j hj => hq j (by omega)) (by simpa using hz0)
  have hrnew := registers_correct f m ctx hP z (k + 2)
    (fun j hj => hq j (by omega)) (by simpa using hz)
  have hrf := factorAt_correct f m ctx hP z (k + 1) hq hz
  have hrm := (hq (k + 1) le_rfl _ ⟨c, hc⟩).2
  rw [AuxiliaryPrefix.mapOfPrefix_outputPrefix hP] at hrm
  simp only [prepare, leftScan, rightScan, leftInput, rightInput, sourceContext,
    leftAnswer, rightAnswer, comp_apply, pair_apply, fst_apply, snd_apply,
    hls, hrs, hrn, hro, hrnew, hrf]
  change (_, _, _, _, _, m (contextAt ctx (k + 2) (CL.toBits (P.outputPrefix (k + 1) z)))) = _
  rw [hrm]

theorem check_correct (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    {n ℓ : ℕ} {P : CL.CLFun CL.𝔽₂ (Fin n) ℓ} {T : Finset (Fin n)} (hP : P.SupportedOn T)
    (k : ℕ) (y yp x z zp t : Fin n → CL.𝔽₂)
    (hq : ∀ j ≤ k + 1, QueriesCorrectAt f m ctx P j) :
    check f m k (ctx, (CL.toBits y, CL.toBits yp, CL.toBits x),
      (CL.toBits z, CL.toBits zp, CL.toBits t)) = true ↔
      (∃ a, (P.truncate k).eval a = P.outputPrefix k y) ∧
      (∃ a, (P.truncate (k + 1)).eval a = P.outputPrefix (k + 1) z) ∧
      AuxiliaryQuotient.hidingNext P k (y, yp, x) (z, zp, t) := by
  simp only [check, andCheck_iff, comp_apply, leftScan, rightScan, leftInput, rightInput,
    sourceContext, leftAnswer, rightAnswer, pair_apply, fst_apply, snd_apply]
  constructor
  · rintro ⟨hl, hr, hc⟩
    obtain ⟨a, _, ha⟩ := program_sound f m ctx hP y k (fun j hj => hq j (by omega)) hl
    obtain ⟨b, _, hb⟩ := program_sound f m ctx hP z (k + 1) (fun j hj => hq j (by omega)) hr
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    rw [prepare_correct f m ctx hP k y yp x z zp t hq ⟨a, ha⟩ ⟨b, hb⟩,
      core_correct] at hc
    exact hc
  · rintro ⟨hy, hz, hc⟩
    refine ⟨program_complete f m ctx hP y k (fun j hj => hq j (by omega)) hy,
      program_complete f m ctx hP z (k + 1) (fun j hj => hq j (by omega)) hz, ?_⟩
    rw [prepare_correct f m ctx hP k y yp x z zp t hq hy hz, core_correct]
    exact hc

end MIPRE.Introspection.AuxiliaryHiding
end

end

/- MIPRE.Foundations.Introspection.ClockedSourceChecks -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Source-game checks using the shared explicit clock

The final decision kernel receives the exponential index and unary clock
once. These polynomial-time checks reuse that resource for Sample and
cross-Introspect, with precisely the guards of the earlier source compiler.
-/

noncomputable section
namespace MIPRE.Introspection.ClockedSourceChecks
open Cost Cost.PolyTimeFun CL.Detyping.Program AuxiliaryProgram SourceCompiler

abbrev SampleInput := Unary × Prog × SamplingInput
abbrev CrossInput := Unary × Prog × GuardInput

/-- The sampling query uses the already reindexed source input. -/
def sampling (U : ClockedUniversalMachine) : PolyTimeFun SampleInput Bool :=
  let fields : PolyTimeFun SampleInput SamplingInput := snd.comp snd
  let run := (ClockedQuery.run U).comp
    (fst.pair ((fst.comp snd).pair (samplingCall.comp fields)))
  andCheck (samplingReady.comp fields) (equal run (samplingExpected.comp fields))

theorem sampling_iff (U : ClockedUniversalMachine) (b : Unary) (S : Prog)
    (x : SamplingInput) :
    sampling U (b, S, x) = true ↔ SamplingReady x ∧
      clockedResult S (samplingCall x) b.length = samplingExpected x := by
  simp only [sampling, andCheck_iff, equal_iff, comp_apply, pair_apply,
    fst_apply, snd_apply, ClockedQuery.run_apply, samplingReady_iff]

/-- A source decision call checks both canonical padded questions and all
original answer cutoffs before evaluating the bounded source program. -/
def cross (U : ClockedUniversalMachine) : PolyTimeFun CrossInput Bool :=
  let fields : PolyTimeFun CrossInput GuardInput := snd.comp snd
  let run := (ClockedQuery.run U).comp
    (fst.pair ((fst.comp snd).pair (projectedCall.comp fields)))
  andCheck (guardCheck.comp fields) (equal run (const (.cons (encode true) (encode true))))

theorem cross_iff (U : ClockedUniversalMachine) (b : Unary) (D : Prog)
    (x : GuardInput) :
    cross U (b, D, x) = true ↔ GuardReady x ∧
      clockedResult D (projectedCall x) b.length = .cons (encode true) (encode true) := by
  simp only [cross, andCheck_iff, equal_iff, comp_apply, pair_apply,
    fst_apply, snd_apply, const_apply, ClockedQuery.run_apply, guardCheck_iff]

/-- The shared-clock sampling check is exactly the previously verified
clock-computing program, after moving index preparation outside the kernel. -/
theorem sampling_eq_program (U : ClockedUniversalMachine) (k lam n j Q R s : ℕ)
    (S : Prog) (w : Bool) (a b : BitStr) :
    sampling U (unary (ansBound k lam n), S, j, w, 2 ^ n, Q, R, s, a, b) = true ↔
      ∃ t, (samplingProg k lam U S).Runs (encode (j,w,n,Q,R,s,a,b)) (encode true) t := by
  rw [sampling_iff, samplingProg_accepts_iff]
  simp only [SamplingRawReady, readSamplingInput_encode, true_and, length_unary]
  have hr : SamplingReady (j,w,2 ^ n,Q,R,s,a,b) = SamplingReady (j,w,n,Q,R,s,a,b) := rfl
  rw [hr]
  apply and_congr_right
  intro _
  rw [samplingResult, samplingCall_apply, samplingCall_apply]
  have hi : ClockSimulation.indexReader
      (encode (n,CL.Sampler.Query.marginal (Player.ofBool w) j
        ((rightParts (n,Q,R,s,a,b)).1.take s))) = n := readNat_encode n
  change clockedResult S (encode (2 ^ n,CL.Sampler.Query.marginal (Player.ofBool w) j
      ((rightParts (n,Q,R,s,a,b)).1.take s))) (ansBound k lam n) = _ ↔ _
  simp only [inputIndex, inputDim, comp_apply, fst_apply, snd_apply]
  have he : ClockSimulation.reindexed (encode (n,CL.Sampler.Query.marginal (Player.ofBool w) j
      ((rightParts (n,Q,R,s,a,b)).1.take s))) = encode (2 ^ n,
      CL.Sampler.Query.marginal (Player.ofBool w) j ((rightParts (n,Q,R,s,a,b)).1.take s)) :=
    ClockSimulation.reindexed_cons n _
  rw [hi, he]
  rfl

/-- Exact full-register Sample semantics for the actual padded source. -/
theorem sampling_depthFamily {ℓ lam n Q R : ℕ} (U : ClockedUniversalMachine)
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓR : Nat.size ℓ ≤ (2 ^ n) ^ lam) (hs : V.sampler.dim (2 ^ n) ≤ Q)
    (hQ : 4 ≤ Q) (hR : 3 * R ≤ Q) (w : Bool)
    (y z : Fin Q → CL.𝔽₂) (a b : BitStr) :
    sampling U (unary (ansBound 5 lam n), V.sampler.prog, ℓ, w, 2 ^ n, Q, R,
      V.sampler.dim (2 ^ n), AnswerParser.pairBits (CL.toBits y) a,
      AnswerParser.pairBits (CL.toBits z) b) = true ↔
      a.length ≤ R ∧ b.length ≤ R ∧
      CLChecks.sampling (SourcePadding.depthFamily (firstEmbedding hs)
        (fun w => V.sampler.cl (2 ^ n) (Player.ofBool w)) w) (y,a) (z,b) := by
  rw [sampling_eq_program]
  exact samplingProg_depthFamily U V hV hn hℓ hℓR hs hQ hR w y z a b

/-- Exact source-game acceptance on the original legal alphabet. -/
theorem cross_original {ℓ lam n Q : ℕ} (U : ClockedUniversalMachine)
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n) (s : ℕ) (a b : BitStr) :
    let x : GuardInput := (2 ^ n,Q,(2 ^ n)^lam,s,a,b)
    cross U (unary (ansBound 5 lam n), V.decider.prog, x) = true ↔
      GuardReady x ∧ V.decider.Accepts (2 ^ n)
        ((leftParts x).1.take s) ((rightParts x).1.take s)
        (leftParts x).2 (rightParts x).2 := by
  dsimp only
  rw [cross_iff, length_unary, projectedCall_apply, CL.Detyping.ClockProgram.clockedResult_eq_iff]
  constructor
  · rintro ⟨hg,t,_,hr⟩
    exact ⟨hg,t,hr⟩
  · rintro ⟨hg,t,hr⟩
    obtain ⟨hx,hy,ha,hb⟩ := GuardReady_cutoffs hg
    obtain ⟨r,time,ht,hout⟩ := original_decider_haltsWithin V hV hn _ _ _ _ hx hy ha hb
    exact ⟨hg,t,(hout.deterministic hr).2 ▸ ht,hr⟩

end MIPRE.Introspection.ClockedSourceChecks
end

end

/- MIPRE.Foundations.Introspection.AdaptivePrefixExtension -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Prefix reassembly commutes with adjoining a fixed ancillary register

Both sides use explicit reassociations of the actual computational registers.
The identity identifies the globally extended old measurement with the local
extensions compared by conditional Naimark dilation.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): adjoining the ancilla to a block
matrix over a register is `registeredExtendOp` (`M ↦ M ⊗ 1`, then the exchange of the layers), and
reassembly behind the prefix projector is `prefixResidualOp` with entries in any algebra.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] {T : Type*} [Fintype T] [DecidableEq T]

/-- Splitting a register commutes with adjoining a fixed ancilla to the entries. -/
theorem registerParty_extend {I J R : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
    (e : I ≃ J × R) (Q : Matrix J J ℂ) (M : Matrix R R 𝒜) :
    regSplitHom e (smulKron (registeredExtendOp (T := T) M) Q) =
      registeredExtendOp (T := T) (regSplitHom e (smulKron M Q)) := by
  ext i i' t t'
  simp only [regSplitHom_apply, smulKron_apply, registeredExtendOp_apply, Matrix.smul_apply]
  by_cases h : t = t'
  · subst h
    simp only [diagonal_apply_eq, regSplitHom_apply, smulKron_apply]
  · simp only [diagonal_apply_ne _ h, smul_zero]

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Extending the local residual measurement by a fixed ancilla and then
reassembling is identical to extending the reassembled ambient measurement. -/
theorem prefixResidualOp_extend (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y (registeredExtendOp (T := T) M) =
      registeredExtendOp (T := T) (prefixResidualOp P k y M) :=
  registerParty_extend _ _ _

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.SourcePaddingQueryCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Legal source calls implement the padded query interface

An attained padded prefix restricts to an attained source prefix. The common
exponent-five clock therefore answers every source call used to construct
the padded factor and matrix, including the runtime dimension call.
-/

noncomputable section
namespace MIPRE.Introspection.SourcePadding.Program
open Cost LowDegree.BinaryLinear AuxiliaryProgram

def sourceFamily {ℓ : ℕ} (V : Verifier ℓ) (n : ℕ) (w : Bool) :=
  V.sampler.cl (2 ^ n) (Player.ofBool w)

def queryContext {ℓ : ℕ} (V : Verifier ℓ) (lam n : ℕ) (w : Bool) (j : ℕ)
    {Q : ℕ} (u : Fin Q → CL.𝔽₂) : AuxiliarySource.Context :=
  (unary (ansBound 5 lam n), V.sampler.prog, 2 ^ n, w, j + 1, CL.toBits u)

theorem queryContext_dimension (U : ClockedUniversalMachine) {ℓ lam n : ℕ}
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (w : Bool) (j : ℕ) {Q : ℕ} (u : Fin Q → CL.𝔽₂) :
    dimension U (queryContext V lam n w j u) = V.sampler.dim (2 ^ n) := by
  apply dimension_correct
  simpa only [queryContext, AuxiliarySource.source, AuxiliarySource.index,
    AuxiliarySource.budget, Cost.PolyTimeFun.comp_apply, Cost.PolyTimeFun.fst_apply,
    Cost.PolyTimeFun.snd_apply, length_unary, SourceCompiler.dimensionResult] using
      SourceCompiler.bounded_dimensionResult V hV hn

theorem source_prefix_attained {ℓ n Q : ℕ} (V : Verifier ℓ)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (j : ℕ) (u : Fin Q → CL.𝔽₂)
    (hu : ∃ x, u = ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).truncate j).eval x) :
    ∃ x, (CL.toBits u).take (V.sampler.dim (2 ^ n)) =
      CL.toBits (((V.sampler.cl (2 ^ n) (Player.ofBool w)).truncate j).eval x) := by
  obtain ⟨x, hx⟩ := pull_attained_prefix (firstEmbedding hQ) (sourceFamily V n) w j u hu
  refine ⟨x, ?_⟩
  rw [← toBits_pull_first hQ, hx]
  rfl

theorem factorFromContext_legal (U : ClockedUniversalMachine) {ℓ lam n Q : ℕ}
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (j : ℕ) (hj : j < ℓ)
    (hjR : Nat.size (j + 1) ≤ (2 ^ n) ^ lam) (u : Fin Q → CL.𝔽₂)
    (hu : ∃ x, u = ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).truncate j).eval x) :
    factorFromContext U (queryContext V lam n w j u) =
      CL.indicatorBits ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).factorOfPrefix j u) := by
  rw [factorFromContext_correct U _ _ (by simpa [queryContext, AuxiliarySource.inputPrefix] using hQ)
    (queryContext_dimension U V hV hn w j u)]
  apply factor_correct U hQ (sourceFamily V n) (by omega) w j _ u rfl rfl
  have hc := AuxiliarySource.bounded_factor_result V hV hn (Player.ofBool w) (j + 1)
    ((CL.toBits u).take (V.sampler.dim (2 ^ n))) (by omega) (by omega) hjR
    (by simpa using source_prefix_attained V hQ w j u hu)
  have hr := AuxiliarySource.factor_correct U _ (unary (ansBound 5 lam n))
    V.sampler.prog (2 ^ n) w (j + 1) ((CL.toBits u).take (V.sampler.dim (2 ^ n)))
    (by simpa only [length_unary] using hc)
  simpa only [queryContext, sourceContext_apply, length_unary, Nat.add_sub_cancel,
    ofBits_take_first hQ, sourceFamily] using hr

theorem linear_legal (U : ClockedUniversalMachine) {ℓ lam n Q : ℕ}
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (j : ℕ) (hj : j < ℓ)
    (hjR : Nat.size (j + 1) ≤ (2 ^ n) ^ lam) (u y : Fin Q → CL.𝔽₂)
    (hu : ∃ x, u = ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).truncate j).eval x) :
    linear U (CL.toBits y, unary (V.sampler.dim (2 ^ n)), queryContext V lam n w j u) =
      CL.toBits ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).mapOfPrefix j u y) := by
  rw [depthFamily_mapOfPrefix]
  apply linear_correct U hQ _ u y _ rfl
  have hc := AuxiliarySource.bounded_linear_result V hV hn (Player.ofBool w) (j + 1)
    ((CL.toBits u).take (V.sampler.dim (2 ^ n)))
    ((CL.toBits y).take (V.sampler.dim (2 ^ n))) (by omega) (by omega) hjR
    (by simpa using source_prefix_attained V hQ w j u hu)
    (by simp [CL.length_toBits, Nat.min_eq_left hQ])
  have hr := AuxiliarySource.linear_correct U _ _ (unary (ansBound 5 lam n))
    V.sampler.prog (2 ^ n) w (j + 1) ((CL.toBits u).take (V.sampler.dim (2 ^ n)))
    (by simpa only [length_unary] using hc)
  simpa only [queryContext, sourceContext_apply, length_unary, toBits_pull_first,
    Nat.add_sub_cancel, ofBits_take_first hQ, sourceFamily] using hr

theorem matrixFromContext_legal (U : ClockedUniversalMachine) {ℓ lam n Q : ℕ}
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool) (j : ℕ) (hj : j < ℓ)
    (hjR : Nat.size (j + 1) ≤ (2 ^ n) ^ lam) (u : Fin Q → CL.𝔽₂)
    (hu : ∃ x, u = ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).truncate j).eval x) :
    matrixFromContext U (queryContext V lam n w j u) =
      matrixBits (LinearMap.toMatrix'
        ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).mapOfPrefix j u)) := by
  rw [matrixFromContext_correct U _ _ (by simpa [queryContext, AuxiliarySource.inputPrefix] using hQ)
    (queryContext_dimension U V hV hn w j u)]
  apply matrix_correct U (unary (V.sampler.dim (2 ^ n)), queryContext V lam n w j u)
    _ (CL.length_toBits u)
  intro y
  exact linear_legal U V hV hn hQ w j hj hjR u y hu

end MIPRE.Introspection.SourcePadding.Program
end

end

/- MIPRE.Foundations.Introspection.ReadRigidity -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Read rigidity from the full hiding family

First discard the unused X tail across the two players, using projective
consistency. Then transport the resulting fixed dual readout along the actual
hiding-to-Read chain. No same-party coarse-distance contraction is used.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the EPR seed beside an
arbitrary auxiliary state is the register model `Ξ.reg (ι → F)` of a normalized model `Ξ`, the
strategy is a pair of POVM families of matrices over `ι → F` with entries in `Ξ`'s algebras, and
the honest dual readout `readDualOp`, a complex register matrix, acts as `smulKron 1 _` for either
player. Its exact mirror is the vector identity `π (πA _) ψ = π (πB _) ψ`, coarse-grained from the
mirror of the hiding family by `fibSum_mirror`; coarse-graining a POVM of the model is
`POVMIn.map`, and of an embedded register family `fibSumIn_smulKron_one`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

namespace Honest

variable {F ι : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The ideal joint prefix/dual measurement, with the unused X tail summed out. -/
def readDualOp (P : CL.CLFun F ι ℓ) (k : ℕ) (h : P.SupportedOn univ) :=
  fibSum (hideCoarseOp P k h) TypedEstimates.hidingForgetTail

theorem readDualOp_isPVM (P : CL.CLFun F ι ℓ) (k : ℕ) (h : P.SupportedOn univ) :
    IsPVM (readDualOp P k h) :=
  isPVM_fibSum (hideCoarseOp_isPVM P k h) TypedEstimates.hidingForgetTail

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The ideal dual readout is an exact mirror of itself on the register model of any bipartite
auxiliary model. -/
theorem readDualOp_registerState_mirror (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (i : Option ((ι → F) × (ι → F))) :
    (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πA (smulKron 1 (readDualOp P k h i)))
        (Ξ.reg (ι → F)).ψ =
      (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πB (smulKron 1 (readDualOp P k h i)))
        (Ξ.reg (ι → F)).ψ := by
  simpa only [fibSumIn_smulKron_one, readDualOp, fibSum_eq_fibSumIn] using
    fibSum_mirror (Ξ.reg (ι → F)) (fun i => smulKron 1 (hideCoarseOp P k h i))
      (fun i => smulKron 1 (hideCoarseOp P k h i))
      (hideCoarseOp_registerState_mirror P k h Ξ) TypedEstimates.hidingForgetTail i

end Honest

namespace TypedEstimates

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}

/-- Forgetting the unused X tail of the coarse Hide measurement leaves its reported dual readout,
for a POVM in any ordered `⋆`-ring. -/
theorem hidingForgetTail_mapped (P : CL.CLFun F ι ℓ) (j : Fin ℓ)
    {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (M : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (z : Option ((ι → F) × (ι → F))) :
    fibSumIn (M.map (hidingCoarse P j.val)).op hidingForgetTail z =
      (M.map (reportedDual P j.val (.hide j))).op z := by
  rw [fibSumIn, ← POVMIn.map_op, POVMIn.map_map]
  simp only [hidingForgetTail_coarse]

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
  {ε : ℝ}
  (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΞ hfail

/-- Every Read dual marginal is rigid once the corresponding hiding level is
rigid. All intervening comparisons are supplied by the actual game. -/
theorem read_register_rigidity_alice (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ)
    (hMA : IsPVMIn (MA (QuestionType.hide w j, 0)).op) {δ : ℝ}
    (hfine : ∑ i, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
      (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i)) ≤ δ) :
    (∑ z, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)).op z)
      (smulKron 1 (Honest.readDualOp (L w) j.val hL z))) ≤
      16 * ((ℓ - j.val : ℕ) : ℝ) ^ 2 * (TypeGraph.edges E X Z ℓ).card * ε + 2 * δ := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hc := (Ξ.reg (ι → F)).sum_xSqNorm_fibSum_le hunit
    (POVMIn.isPVMIn_map hMA (hidingCoarse (L w) j.val))
    (Honest.hideCoarseOp_isPVM (L w) j.val hL).toIn.smulKron_one hidingForgetTail
  have hc' := hc.trans hfine
  simp only [hidingForgetTail_mapped, fibSumIn_smulKron_one, ← fibSum_eq_fibSumIn] at hc'
  change (∑ z, (Ξ.reg (ι → F)).xSqNorm
    (((MA (QuestionType.hide w j, 0)).map (reportedDual (L w) j.val (.hide j))).op z)
    (smulKron 1 (Honest.readDualOp (L w) j.val hL z))) ≤ δ at hc'
  have hchain := hiding_read_dual_chain_estimate E X Z P L projectPauli D DP
    (Ξ.reg (ι → F)) hunit MA MB hfail w hL j
  let R := (MA (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)
  let N := (MA (QuestionType.hide w j, 0)).map (reportedDual (L w) j.val (.hide j))
  have ht := (Ξ.reg (ι → F)).sum_snorm_sq_triangle univ
    (fun z => (Ξ.reg (ι → F)).πA (R.op z)) (fun z => (Ξ.reg (ι → F)).πA (N.op z))
    (fun z => (Ξ.reg (ι → F)).πB (smulKron 1 (Honest.readDualOp (L w) j.val hL z)))
  have hchain' : (∑ z, (Ξ.reg (ι → F)).snorm
      ((Ξ.reg (ι → F)).πA (R.op z) - (Ξ.reg (ι → F)).πA (N.op z)) ^ 2) ≤
      ((ℓ - j.val : ℕ) : ℝ) ^ 2 * (8 * (TypeGraph.edges E X Z ℓ).card * ε) := by
    refine (Finset.sum_congr rfl fun z _ => ?_).trans_le hchain
    rw [BipartiteModel.stateSqNorm_sub_comm, BipartiteModel.stateSqNorm,
      BipartiteModel.stateNorm, map_sub]
  simp only [BipartiteModel.xSqNorm, BipartiteModel.xNorm] at hc' ⊢
  dsimp only [R, N] at ht hchain'
  linarith only [ht, hc', hchain']

/-- The actual Read consistency loop supplies rigidity on Bob's side too. -/
theorem read_register_rigidity_bob (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ)
    (hMA : IsPVMIn (MA (QuestionType.hide w j, 0)).op) {δ : ℝ}
    (hfine : ∑ i, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op i)
      (smulKron 1 (Honest.hideCoarseOp (L w) j.val hL i)) ≤ δ) :
    (∑ z, (Ξ.reg (ι → F)).xSqNorm (smulKron 1 (Honest.readDualOp (L w) j.val hL z))
      (((MB (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)).op z)) ≤
      (32 * ((ℓ - j.val : ℕ) : ℝ) ^ 2 + 4) * (TypeGraph.edges E X Z ℓ).card * ε + 4 * δ := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have ha := read_register_rigidity_alice E X Z P L projectPauli D DP Ξ hΞ MA MB hfail
    w hL j hMA hfine
  let R := (MA (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)
  let N := (MB (QuestionType.read w, 0)).map (reportedDual (L w) j.val .read)
  have hloop := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    (Ξ.reg (ι → F)) hunit MA MB hfail .read .read w w
    (TypeGraph.adj_self E X Z (QuestionType.read w))
    (reportedDual (L w) j.val .read) (reportedDual (L w) j.val .read)
    (fun a b hab => congrArg (reportedDual (L w) j.val .read)
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have he z : (Ξ.reg (ι → F)).snorm
      ((Ξ.reg (ι → F)).πA (smulKron 1 (Honest.readDualOp (L w) j.val hL z)) -
        (Ξ.reg (ι → F)).πA (R.op z)) ^ 2 =
      (Ξ.reg (ι → F)).xSqNorm (R.op z) (smulKron 1 (Honest.readDualOp (L w) j.val hL z)) := by
    rw [BipartiteModel.xSqNorm, BipartiteModel.xNorm, StateModel.snorm_sub_comm]
    simp only [StateModel.snorm, Op.snorm, map_sub, _root_.sub_apply,
      Honest.readDualOp_registerState_mirror (L w) j.val hL Ξ z]
  have ht := (Ξ.reg (ι → F)).sum_snorm_sq_triangle univ
    (fun z => (Ξ.reg (ι → F)).πA (smulKron 1 (Honest.readDualOp (L w) j.val hL z)))
    (fun z => (Ξ.reg (ι → F)).πA (R.op z)) (fun z => (Ξ.reg (ι → F)).πB (N.op z))
  simp only [he] at ht
  simp only [BipartiteModel.xSqNorm, BipartiteModel.xNorm] at ht ha hloop ⊢
  dsimp only [R, N] at ht
  linarith only [ht, ha, hloop]

end TypedEstimates
end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.HidingBaseOperators -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The ideal first hiding family is the full Pauli-X coarsening

The two statements about a state are made in a bipartite model (Phase 4 of
`planning/mipco-track.md`): an ideal mirror is a vector identity, and the register mirror is
`BipartiteModel.reg_mirror`. The honest register operators stay concrete.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical Weyl

set_option linter.unusedSectionVars false

/-- An ideal mirror identifies same-side replacement error with fine
cross-party consistency, before any coarse-graining is performed. -/
theorem xSqNorm_eq_stateSqNorm_of_mirror
    {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (M P : 𝒜) (Q : ℬ) (hmirror : Ψ.π (Ψ.πA P) Ψ.ψ = Ψ.π (Ψ.πB Q) Ψ.ψ) :
    Ψ.xSqNorm M Q = Ψ.stateSqNorm (P - M) := by
  unfold BipartiteModel.xSqNorm BipartiteModel.xNorm BipartiteModel.stateSqNorm
    BipartiteModel.stateNorm
  rw [Ψ.snorm_sub_comm]
  congr 1
  simp only [StateModel.snorm, Op.snorm, map_sub, ContinuousLinearMap.sub_apply, hmirror]

namespace Honest

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The complete Pauli-X family, including zero at the malformed outcome. -/
def pauliXReadout : Option (ι → F) → Matrix (ι → F) (ι → F) ℂ := synOf wX some

theorem pauliXReadout_isPVM : IsPVM (pauliXReadout (F := F) (ι := ι)) :=
  isPVM_synOf isWeylFamily_wX some

@[simp] theorem pauliXReadout_none : pauliXReadout (F := F) (ι := ι) none = 0 := by
  simp [pauliXReadout, synOf]

@[simp] theorem pauliXReadout_some (x : ι → F) : pauliXReadout (some x) = proj wX x := by
  simp [pauliXReadout, synOf, Finset.sum_filter]

theorem hideLabelCoarse_firstHideAnswer (P : CL.CLFun F ι ℓ) (x : ι → F) :
    hideLabelCoarse P 0 (firstHideAnswer P x) = some (firstHideAnswer P x) := by
  have hd := dualReadout_first_supported P x
  have hr : CLChecks.prefixRegister P 1 (0 : ι → F) = P.factorOfPrefix 0 0 := by
    cases P <;> simp [CLChecks.prefixRegister]
  simp only [hideLabelCoarse, hideLabelAnswer, TypedEstimates.hidingCoarse, firstHideAnswer,
    CL.CLFun.outputPrefix_zero, hr, hd, CL.proj_proj_self]

/-- The ideal full-register first Hide family equals the tested coarsening
of ideal Pauli-X, with a complete dummy outcome. -/
theorem pauliXReadout_firstHide (P : CL.CLFun F ι ℓ) (h : P.SupportedOn univ)
    (z : Option (HideLabel F ι)) :
    fibSum (pauliXReadout (F := F) (ι := ι)) (Option.map (firstHideAnswer P)) z =
      hideCoarseOp P 0 h z := by
  have hfirst : hideOp P 0 h = fibSum (proj wX) (firstHideAnswer P) := by
    funext a
    exact hideOp_zero_eq_firstHideOp P h a
  have hf : hideLabelCoarse P 0 ∘ firstHideAnswer P =
      fun x => some (firstHideAnswer P x) := funext (hideLabelCoarse_firstHideAnswer P)
  calc
    _ = fibSum (proj wX) (fun x => some (firstHideAnswer P x)) z :=
      coarseOp_comp some (Option.map (firstHideAnswer P)) (proj wX) z
    _ = fibSum (fibSum (proj wX) (firstHideAnswer P)) (hideLabelCoarse P 0) z := by
      rw [← hf]
      exact (coarseOp_comp (firstHideAnswer P) (hideLabelCoarse P 0) (proj wX) z).symm
    _ = _ := by rw [hideCoarseOp, hfirst]

theorem pauliXReadout_registerState_mirror
    {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (x : Option (ι → F)) :
    (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πA (smulKron 1 (pauliXReadout x))) (Ξ.reg (ι → F)).ψ =
      (Ξ.reg (ι → F)).π ((Ξ.reg (ι → F)).πB (smulKron 1 (pauliXReadout x)))
        (Ξ.reg (ι → F)).ψ := by
  have he := Ξ.reg_mirror (pauliXReadout x)
  rwa [pauliXReadout, synOf_transpose_of_symmetric _ wX_transpose] at he

end Honest

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerStepGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # A concrete adjacent hiding rigidity step in the actual parsed game

The state has the extracted EPR seed and an arbitrary normalized auxiliary
state. Only the preceding fine estimate and the Introspect-prefix estimate
are induction inputs. The actual game supplies the conditional relation and
propagates the required normalizer through its hiding/Read/Introspect chain.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the state is the register
model `Ξ.reg (ι → F)` of a normalized auxiliary model, and the honest operators enter as
`smulKron 1 _`.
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

/-- The actual next Hide measurement is rigid with no dimension or answer
alphabet factor. All ideal commutation, mirror, and accepted-answer facts are
proved from the construction. The remaining inputs are the preceding fine
rigidity and the Introspect-prefix estimate from sampling/Pauli extraction. -/
theorem hiding_next_register_rigidity [StarModule ℂ 𝒜] [PartialOrder 𝒜]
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
    {ε δ εfine : ℝ}
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ)
    (hMA : IsPVMIn (MA (QuestionType.hide w k, 0)).op)
    (hMB : IsPVMIn (MB (QuestionType.hide w j, 0)).op)
    (hfine : ∑ i, (Ξ.reg (ι → F)).xSqNorm
      (((MA (QuestionType.hide w k, 0)).map (hidingCoarse (L w) k.val)).op i)
      (smulKron 1 (hideCoarseOp (L w) k.val hL i)) ≤ εfine)
    (hintro : ∑ y, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.introspect w, 0)).map
        (reportedPrefix (L w) j.val .introspect)).op y -
          smulKron 1 (hidingPrefixOp (L w) j.val y))) ^ 2 ≤ δ) :
    (∑ z, (Ξ.reg (ι → F)).xSqNorm (smulKron 1 (hideCoarseOp (L w) j.val hL z))
      (((MB (QuestionType.hide w j, 0)).map (hidingCoarse (L w) j.val)).op z)) ≤
        (6 + 48 * ((ℓ - j.val + 1 : ℕ) : ℝ) ^ 2) * (TypeGraph.edges E X Z ℓ).card * ε +
          6 * δ + 3 * εfine := by
  have hunit : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  let Q (y : Option (ι → F)) : Matrix (ι → F) (ι → F) ℬ :=
    smulKron 1 (hidingPrefixOp (L w) (k.val + 1) y)
  have hi : ∑ y, (Ξ.reg (ι → F)).snorm ((Ξ.reg (ι → F)).πB
      (((MB (QuestionType.introspect w, 0)).map
        (reportedPrefix (L w) (k.val + 1) .introspect)).op y - Q y)) ^ 2 ≤ δ := by
    simpa only [Q, hk] using hintro
  have hn := hidingNormalizer_estimate E X Z P L projectPauli D DP
    (Ξ.reg (ι → F)) hunit MA MB hfail w k j hk hL Q hi
  have hp := hiding_next_normalizer_estimate E X Z P L projectPauli D DP
    (Ξ.reg (ι → F)) hunit MA MB hfail w k j hk hL hMA hMB
    (fun i => smulKron 1 (hideCoarseOp (L w) k.val hL i)) Q
    (hideCoarseOp_isPVM (L w) k.val hL).toIn.smulKron_one
    (hidingPrefixOp_isPVM (L w) (k.val + 1)).toIn.smulKron_one
    (hidingPrefixOp_aux_commute (L w) k.val hL) hfine hn
  have hs := hideCoarseOp_aux_step_of_normalizer (L w) k.val (by omega) hL Ξ hΞ
    (MB (QuestionType.hide w j, 0)) hMB hp
  rw [hk] at hs
  exact hs.trans_eq (by ring)

end MIPRE.Introspection.TypedEstimates

end
end

/- MIPRE.Foundations.Introspection.AdaptivePrefixReplacement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Actual adaptive residual projectors after mixing

Every conditioned prefix uses its actual remaining coordinates. Naimark
produces projective residual measurements with the single ancilla alphabet
`A` and fixed state `a₀`. The original prefix and the next Z readout remain
explicit tensor factors, and the error is averaged with the actual CL law.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the residual measurements are
block matrices over the remaining register with entries in the auxiliary algebra, the dilation is
the Kraus–Halmos one against the fixed ancilla state `inl (a₀, 0)` of `DilationAncilla A K`, with
one `K` for every prefix (`exists_pvm_dilation_ge`), and the reassociation is `regExchange`.
-/

noncomputable section

namespace MIPRE

open Finset Matrix Classical

namespace Introspection

open Weyl
set_option linter.unusedSectionVars false

variable {ι F A : Type*} [Fintype ι] [DecidableEq ι]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Joint outcomes retain the actual prefix and the next factor's outcome. -/
abbrev AdaptiveStageAnswer (P : CL.CLFun F ι ℓ) (k : ℕ) (A : Type*) :=
  (y : ι → F) × ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)

/-- The dilated residual measurements: for each prefix and new Z outcome, block matrices over the
ancilla whose entries are block matrices over the coordinates after the new factor. -/
abbrev AdaptiveDilationFamily (P : CL.CLFun F ι ℓ) (k : ℕ) (𝒜 T A : Type*) :=
  (y : ι → F) → (Fin (Fintype.card (P.factorOfPrefix k y)) → F) → A →
    Matrix T T (Matrix (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F)
      (↥(stageRemaining P k y \ P.factorOfPrefix k y) → F) 𝒜)

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- The actual old joint PVM, with dependent local outcome spaces. -/
def adaptiveOldJointPOVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜)) :
    POVMIn (AdaptiveStageAnswer P k A) (Matrix (ι → F) (ι → F) 𝒜) :=
  prefixResidualPOVM P hP k M

theorem adaptiveOldJointPOVM_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (hM : ∀ y, IsPVMIn (M y).op) :
    IsPVMIn (adaptiveOldJointPOVM P hP k M).op :=
  prefixResidualPOVM_isPVM P hP k M hM

/-- The next joint PVM on one ambient register, retaining both the old
prefix and the new Z factor explicitly. -/
def adaptiveReplacementJointOp (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A) (p : AdaptiveStageAnswer P k A) :
    Matrix (ι → F) (ι → F) (Matrix T T 𝒜) :=
  prefixResidualOp P k p.1 (reassociatedConditionalDilation (stageSplit P hP k p.1)
    (synOf wZ (coordinateLinear (CLChecks.stageLinear P k p.1))) (D p.1) p.2)

set_option maxHeartbeats 800000 in
theorem adaptiveReplacementJointOp_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) :
    IsPVMIn (adaptiveReplacementJointOp P hP k D) :=
  prefixResidual_isPVM P hP k
    (fun y => reassociatedConditionalDilation (stageSplit P hP k y)
      (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y))) (D y))
    (fun y => reassociatedConditionalDilation_isPVM (stageSplit P hP k y)
      (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y)))
      (isPVM_synOf isWeylFamily_wZ _) (D y) (hD y))

omit [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] in
theorem layerSwap_layerSwap {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I (Matrix T T 𝒜)) :
    BipartiteModel.layerSwap (BipartiteModel.layerSwap (T := I) (α := T) X) = X := by
  ext i i' t t'
  rfl

/-- The same actual joint PVM, in the extension ordering used by the
replacement-strategy constructor. -/
def adaptiveReplacementPOVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) :
    POVMIn (AdaptiveStageAnswer P k A) (Matrix T T (Matrix (ι → F) (ι → F) 𝒜)) :=
  ((adaptiveReplacementJointOp_isPVM P hP k D hD).pushforward
    (f := BipartiteModel.layerSwap (T := ι → F) (α := T))
    BipartiteModel.layerSwap_one).toPOVMIn

theorem adaptiveReplacementPOVM_op (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z))
    (p : AdaptiveStageAnswer P k A) :
    (adaptiveReplacementPOVM P hP k D hD).op p =
      BipartiteModel.layerSwap (T := ι → F) (α := T) (adaptiveReplacementJointOp P hP k D p) :=
  rfl

theorem adaptiveReplacementPOVM_isPVM (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) :
    IsPVMIn (adaptiveReplacementPOVM P hP k D hD).op :=
  (adaptiveReplacementJointOp_isPVM P hP k D hD).pushforward
    (f := BipartiteModel.layerSwap (T := ι → F) (α := T)) BipartiteModel.layerSwap_one

variable [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ ℬ] [StarProper ℬ]
  (Ξ : BipartiteModel 𝒞 𝒜 ℬ)

/-- The local weighted dilation error is the squared error of the actual
global replacement PVM. No number-of-prefixes loss is introduced. -/
theorem adaptiveReplacement_distance (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (t₀ : T)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (D : AdaptiveDilationFamily P k 𝒜 T A) (hD : ∀ y z, IsPVMIn (D y z)) {δ : ℝ}
    (hd : (∑ y, prefixWeight P k y * ∑ p,
      ((Ξ.reg (stageRemaining P k y → F)).expandA t₀).stateSqNorm
        ((diagonal fun _ => (M y).op p) - transportedConditionalDilation (stageSplit P hP k y)
          (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y))) (D y) p)) ≤ δ) :
    (∑ p, ((Ξ.reg (ι → F)).expandA t₀).stateSqNorm
      ((diagonal fun _ => (adaptiveOldJointPOVM P hP k M).op p) -
        (adaptiveReplacementPOVM P hP k D hD).op p)) ≤ δ := by
  have he (y : ι → F) (p : (Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A) :
      ((Ξ.reg (ι → F)).expandA t₀).stateSqNorm
        ((diagonal fun _ => (adaptiveOldJointPOVM P hP k M).op ⟨y, p⟩) -
          (adaptiveReplacementPOVM P hP k D hD).op ⟨y, p⟩) =
      prefixWeight P k y * ((Ξ.reg (stageRemaining P k y → F)).expandA t₀).stateSqNorm
        ((diagonal fun _ => (M y).op p) - transportedConditionalDilation (stageSplit P hP k y)
          (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y))) (D y) p) := by
    rw [adaptiveReplacementPOVM_op, adaptiveOldJointPOVM, prefixResidualPOVM_op,
      ← stateSqNorm_reassociated_extVecA Ξ t₀, map_sub, layerSwap_layerSwap]
    change ((Ξ.expandA t₀).reg (ι → F)).stateSqNorm
      (registeredExtendOp (prefixResidualOp P k y ((M y).op p)) -
        adaptiveReplacementJointOp P hP k D ⟨y, p⟩) = _
    rw [← prefixResidualOp_extend P k y ((M y).op p), adaptiveReplacementJointOp,
      prefixResidual_distance (Ξ.expandA t₀) P hP, reassociatedConditionalDilation,
      registeredExtendOp, ← map_sub, stateSqNorm_reassociated_extVecA]
  rw [Fintype.sum_sigma]
  simp_rw [he]
  simpa only [Finset.mul_sum] using hd

/-- The one shared answer ancilla suffices although the remaining coordinate
space and the next factor dimension depend on the prefix. -/
theorem exists_adaptive_prefix_dilation (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (hΞ : ‖Ξ.ψ‖ = 1) (a₀ : A)
    (M : (y : ι → F) → POVMIn ((Fin (Fintype.card (P.factorOfPrefix k y)) → F) × A)
      (Matrix (stageRemaining P k y → F) (stageRemaining P k y → F) 𝒜))
    (hM : ∀ y, IsPVMIn (M y).op)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmarg : prefixStageMarginalError P hP k Ξ (fun y => (M y).op) ≤ ε)
    (hZ : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wZ) (fun _ => LinearMap.id) ≤ ε)
    (hX : prefixStageCommutatorError P hP k Ξ (fun y => (M y).op)
      (fun _ => wX) (fun y => CL.lperp (coordinateLinear (CLChecks.stageLinear P k y))) ≤ ε) :
    ∃ K : ℕ, ∃ D : AdaptiveDilationFamily P k 𝒜 (DilationAncilla A K) A,
      (∀ y z, IsPVMIn (D y z)) ∧
      (∑ y, prefixWeight P k y * ∑ p,
        ((Ξ.reg (stageRemaining P k y → F)).expandA
            (Sum.inl (a₀, 0) : DilationAncilla A K)).stateSqNorm
          ((diagonal fun _ => (M y).op p) - transportedConditionalDilation (stageSplit P hP k y)
            (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y))) (D y) p)) ≤
        2*Real.sqrt (56*Real.sqrt ε) := by
  obtain ⟨Q, hQ⟩ := exists_adaptive_prefix_mixing P hP k Ξ hΞ M hM hε0 hε1 hmarg hZ hX
  choose K₀ hK₀ using fun y => exists_pvm_dilation_ge (Q y) a₀
  let K := Finset.univ.sup K₀
  have hlocal y := hK₀ y K (Finset.le_sup (f := K₀) (mem_univ y))
  choose D hD hk using hlocal
  refine ⟨K, D, hD, ?_⟩
  let err y := ∑ p, (Ξ.reg (stageRemaining P k y → F)).stateSqNorm
    ((M y).op p - regSplitHom (stageSplit P hP k y)
      (smulKron ((Q y p.1).op p.2)
        (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y)) p.1)))
  have herr y : 0 ≤ err y := Finset.sum_nonneg fun _ _ => BipartiteModel.stateSqNorm_nonneg _ _
  have havg : ∑ y, prefixWeight P k y * err y ≤ 56*Real.sqrt ε := by
    simpa only [prefixResidual_distance Ξ P hP, Finset.mul_sum, err] using hQ
  have hpoint y := dilated_pvm_distance (Ξ.reg (stageRemaining P k y → F))
    (by rw [BipartiteModel.norm_reg_ψ, hΞ]) (Sum.inl (a₀, 0) : DilationAncilla A K)
    (fun p => (M y).op p)
    (fun p => regSplitHom (stageSplit P hP k y)
      (smulKron ((Q y p.1).op p.2)
        (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y)) p.1)))
    (transportedConditionalDilation (stageSplit P hP k y)
      (synOf wZ (coordinateLinear (CLChecks.stageLinear P k y))) (D y))
    (hM y) (transportedConditionalDilation_isPVM _ _ (isPVM_synOf isWeylFamily_wZ _) _ (hD y))
    (transportedConditionalDilation_compress _ _ _ _ (fun z a => (Q y z).op a) (hk y))
    (δ := err y) le_rfl
  calc
    _ ≤ ∑ y, prefixWeight P k y * (2*Real.sqrt (err y)) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpoint y) (prefixWeight_nonneg P k y)
    _ = 2*∑ y, prefixWeight P k y * Real.sqrt (err y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ 2*Real.sqrt (56*Real.sqrt ε) := mul_le_mul_of_nonneg_left
      ((sum_weighted_sqrt_le (prefixWeight P k) err (prefixWeight_nonneg P k)
        (sum_prefixWeight P k) herr).trans (Real.sqrt_le_sqrt havg)) (by norm_num)

end Introspection

end MIPRE
end

end

/- MIPRE.Foundations.Introspection.AdaptivePrefixAdvance -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Advancing actual adaptive prefix labels

Adding the next selected-coordinate answer preserves the preceding claimed
prefix and the next remaining register. For attainable old prefixes, the
old label and the new coordinate answer are both recovered exactly. The
actual next sampler output is the advance by its selected linear readout.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the last two identities are
between the register operators embedded, as `smulKron 1 _`, in the matrices over any algebra `𝒜`,
the first player's algebra of a register model; coarse-graining is `fibSumIn`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Add a current-coordinate answer to the preceding ambient prefix label. -/
def advancePrefix (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) : ι → F :=
  y + coordinateInsert (P.factorOfPrefix k y) z

namespace CLChecks

/-- Reading the claimed prefix only uses its selected prefix coordinates. -/
theorem outputPrefix_eq_of_agree (P : CL.CLFun F ι ℓ) (k : ℕ) (y x : ι → F)
    (hag : ∀ i ∈ prefixRegister P k y, x i = y i) :
    P.outputPrefix k x = P.outputPrefix k y := by
  induction P generalizing k y x with
  | zero => cases k <;> rfl
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have he : CL.proj S x = CL.proj S y := by
        ext i
        by_cases hi : i ∈ S
        · simp only [CL.proj_apply, if_pos hi]
          exact hag i (mem_union_left _ hi)
        · simp [CL.proj_apply, hi]
      rw [CL.CLFun.outputPrefix_cons, CL.CLFun.outputPrefix_cons, he]
      congr 1
      apply ih
      intro i hi
      by_cases hiS : i ∈ S
      · simp [CL.proj_apply, hiS]
      · simpa only [CL.proj_apply, mem_compl, hiS, not_false_eq_true, if_true] using
          hag i (mem_union_right S hi)

end CLChecks

theorem advancePrefix_old_prefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    P.outputPrefix k (advancePrefix P k y z) = P.outputPrefix k y := by
  apply CLChecks.outputPrefix_eq_of_agree
  intro i hi
  have hn : i ∉ P.factorOfPrefix k y := by
    intro hu
    exact (mem_sdiff.mp (CLChecks.stageFactor_subset_residual hP k y hu)).2 hi
  simp [advancePrefix, coordinateInsert, hn]

/-- The next support depends on the old prefix, and is unchanged by inserting
an arbitrary answer on the current selected factor. -/
theorem advancePrefix_register {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    CLChecks.prefixRegister P (k + 1) (advancePrefix P k y z) =
      CLChecks.prefixRegister P (k + 1) y :=
  CLChecks.prefixRegister_congr hP k (advancePrefix_old_prefix hP k y z)

theorem advancePrefix_remaining {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    stageRemaining P (k + 1) (advancePrefix P k y z) = stageRemaining P (k + 1) y := by
  exact congrArg (fun S : Finset ι => Sᶜ) (advancePrefix_register hP k y z)

/-- The actual next sampler output is the advanced old label and selected
linear result in its concrete finite coordinate presentation. -/
theorem advancePrefix_eval {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x : ι → F) :
    advancePrefix P k ((P.truncate k).eval x)
      (coordinateLinear (CLChecks.stageLinear P k ((P.truncate k).eval x))
        (coordinateRestrict (P.factorOfPrefix k ((P.truncate k).eval x)) x)) =
      (P.truncate (k + 1)).eval x := by
  rw [advancePrefix, coordinateLinear_restrict, coordinateInsert_restrict,
    CL.RegLinear.proj_apply]
  exact (CLChecks.truncate_eval_step hP k x).symm

variable [Fintype F] [DecidableEq F]

theorem outputPrefix_of_mem_prefixOutcomes {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (hy : y ∈ prefixOutcomes P k) :
    P.outputPrefix k y = y := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  rw [← hP.outputPrefix_eval k x, CLChecks.outputPrefix_outputPrefix hP _ (le_refl k)]

theorem advancePrefix_recover_prefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (hy : y ∈ prefixOutcomes P k)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    P.outputPrefix k (advancePrefix P k y z) = y := by
  rw [advancePrefix_old_prefix hP, outputPrefix_of_mem_prefixOutcomes hP k y hy]

theorem coordinateRestrict_old_prefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (hy : y ∈ prefixOutcomes P k) :
    coordinateRestrict (P.factorOfPrefix k y) y = 0 := by
  have hp : CL.proj (CLChecks.prefixRegister P k y) y = y :=
    (CLChecks.proj_prefixRegister hP k y).trans (outputPrefix_of_mem_prefixOutcomes hP k y hy)
  ext j
  have hn : ((Fintype.equivFin (P.factorOfPrefix k y)).symm j).val ∉
      CLChecks.prefixRegister P k y :=
    (mem_sdiff.mp (CLChecks.stageFactor_subset_residual hP k y
      ((Fintype.equivFin (P.factorOfPrefix k y)).symm j).property)).2
  have hz := congrFun hp ((Fintype.equivFin (P.factorOfPrefix k y)).symm j)
  change y ((Fintype.equivFin (P.factorOfPrefix k y)).symm j) = 0
  exact (by simpa only [CL.proj_apply, if_neg hn] using hz.symm)

theorem advancePrefix_recover_coordinate {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) (hy : y ∈ prefixOutcomes P k)
    (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    coordinateRestrict (P.factorOfPrefix k y) (advancePrefix P k y z) = z := by
  rw [advancePrefix, map_add, coordinateRestrict_old_prefix hP k y hy,
    coordinateRestrict_insert, zero_add]

/-- On attainable old prefixes the advanced label uniquely determines both
the preceding prefix and the new selected-coordinate answer. -/
theorem advancePrefix_injective {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) :
    Function.Injective (fun p : (y : ↥(prefixOutcomes P k)) ×
        (Fin (Fintype.card (P.factorOfPrefix k y)) → F) => advancePrefix P k p.1 p.2) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ he
  have hy : y = y' := by
    apply Subtype.ext
    have hh := congrArg (P.outputPrefix k) he
    simpa only [advancePrefix_recover_prefix hP k y y.property,
      advancePrefix_recover_prefix hP k y' y'.property] using hh
  cases hy
  have hz := congrArg (coordinateRestrict (P.factorOfPrefix k y)) he
  have hzz : z = z' := by
    simpa only [advancePrefix_recover_coordinate hP k y y.property] using hz
  cases hzz
  rfl

/-- The old sampled prefix together with the next selected linear outcome. -/
def adaptiveLinearOutcome (P : CL.CLFun F ι ℓ) (k : ℕ) (x : ι → F) :
    (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F) :=
  ⟨(P.truncate k).eval x,
    coordinateLinear (CLChecks.stageLinear P k ((P.truncate k).eval x))
      (coordinateRestrict (P.factorOfPrefix k ((P.truncate k).eval x)) x)⟩

theorem advancePrefix_adaptiveLinearOutcome {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x : ι → F) :
    advancePrefix P k (adaptiveLinearOutcome P k x).1 (adaptiveLinearOutcome P k x).2 =
      (P.truncate (k + 1)).eval x := advancePrefix_eval hP k x

/-- The next prefix readout is exactly the coarse-graining of the old prefix
and current linear readout under the concrete next-label map. -/
theorem advancePrefix_readout {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (v : ι → F) :
    readout (P.truncate (k + 1)).eval v =
      fibSum (readout (adaptiveLinearOutcome P k))
        (fun p => advancePrefix P k p.1 p.2) v := by
  rw [fibSum_readout]
  congr 1
  funext x
  exact (advancePrefix_adaptiveLinearOutcome hP k x).symm

variable [Algebra (ZMod 2) F] {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- The actual selected linear outcome factors into the old prefix projector
and the local current-stage spectral readout. -/
theorem adaptiveLinear_readout_factor (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (z : Fin (Fintype.card (P.factorOfPrefix k y)) → F) :
    smulKron (1 : 𝒜) (readout (adaptiveLinearOutcome P k) ⟨y, z⟩) =
      prefixResidualOp P k y (registerReadout (stageSplit P hP k y) wZ
        (coordinateLinear (CLChecks.stageLinear P k y)) z) := by
  rw [registerReadout_wZ, prefixResidualOp_readout P hP]
  congr 1
  ext x x'
  simp only [readout, Matrix.diagonal_apply]
  by_cases hxx : x = x'
  · subst x'
    simp only [ite_true]
    apply if_congr _ rfl rfl
    by_cases hy : (P.truncate k).eval x = y
    · subst y
      simp only [adaptiveLinearOutcome, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
      rfl
    · have hn : adaptiveLinearOutcome P k x ≠ ⟨y, z⟩ := by
        intro he
        exact hy (congrArg Sigma.fst he)
      simp [hn, hy]
  · simp [hxx]

/-- Reassembling old-prefix/current-linear projectors by the advanced label
gives exactly the next honest prefix measurement. -/
theorem advancePrefix_projector_assembly (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (v : ι → F) :
    smulKron (1 : 𝒜) (Honest.hidingPrefixOp P (k + 1) (some v)) =
      fibSumIn
        (fun p : (y : ι → F) × (Fin (Fintype.card (P.factorOfPrefix k y)) → F) =>
          prefixResidualOp P k p.1 (registerReadout (stageSplit P hP k p.1) wZ
            (coordinateLinear (CLChecks.stageLinear P k p.1)) p.2))
        (fun p => advancePrefix P k p.1 p.2) v := by
  rw [Honest.hidingPrefixOp_some, advancePrefix_readout hP, fibSum_eq_fibSumIn, fibSumIn,
    fibSumIn, smulKron_sum_right]
  apply Finset.sum_congr rfl
  intro p _
  exact adaptiveLinear_readout_factor P hP k p.1 p.2

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryDecisionProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/








section

/-! # The uniform auxiliary decision kernel

The finite type labels choose programs, including the fixed-depth hiding
scans. Source descriptions, the shared unary clock, dimensions and answer
bytes remain runtime data. Pauli arithmetic and conversion are supplied by
their separately verified uniform programs.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryProgram CL.Detyping.Program
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P] {ℓ : ℕ}

abbrev Endpoint (P : Type*) (ℓ : ℕ) := QuestionType P ℓ × BitStr
abbrev Parameters := Unary × Unary × Unary
abbrev Bounds := (ℕ × ℕ × ℕ × Prog) × Parameters
abbrev Input (P : Type*) (ℓ : ℕ) :=
  (AuxiliarySource.Context × Bounds) × Endpoint P ℓ × Endpoint P ℓ

def context : PolyTimeFun (Input P ℓ) AuxiliarySource.Context := fst.comp fst
def bounds : PolyTimeFun (Input P ℓ) (ℕ × ℕ × ℕ × Prog) := fst.comp (snd.comp fst)
def pauliParameters : PolyTimeFun (Input P ℓ) Parameters := snd.comp (snd.comp fst)
def width : PolyTimeFun (Input P ℓ) ℕ := fst.comp bounds
def originalBound : PolyTimeFun (Input P ℓ) ℕ := fst.comp (snd.comp bounds)
def sourceDim : PolyTimeFun (Input P ℓ) ℕ := fst.comp (snd.comp (snd.comp bounds))
def sourceDecider : PolyTimeFun (Input P ℓ) Prog := snd.comp (snd.comp (snd.comp bounds))
def left : PolyTimeFun (Input P ℓ) (Endpoint P ℓ) := fst.comp snd
def right : PolyTimeFun (Input P ℓ) (Endpoint P ℓ) := snd.comp snd
def leftType : PolyTimeFun (Input P ℓ) (QuestionType P ℓ) := fst.comp left
def rightType : PolyTimeFun (Input P ℓ) (QuestionType P ℓ) := fst.comp right
def leftBits : PolyTimeFun (Input P ℓ) BitStr := snd.comp left
def rightBits : PolyTimeFun (Input P ℓ) BitStr := snd.comp right
def swap : PolyTimeFun (Input P ℓ) (Input P ℓ) := fst.pair (right.pair left)

omit [Fintype P] [DecidableEq P] in
@[simp] theorem swap_apply (ctx : AuxiliarySource.Context) (b : Bounds)
    (a d : Endpoint P ℓ) : swap ((ctx,b),a,d) = ((ctx,b),d,a) := rfl

def rightPair : PolyTimeFun (Input P ℓ) (BitStr × BitStr) :=
  DynamicParser.pairParts.comp (rightBits.pair width)
def leftTriple : PolyTimeFun (Input P ℓ) (BitStr × BitStr × BitStr) :=
  DynamicParser.tripleParts.comp (leftBits.pair width)
def rightTriple : PolyTimeFun (Input P ℓ) (BitStr × BitStr × BitStr) :=
  DynamicParser.tripleParts.comp (rightBits.pair width)

/-- Pauli format validation is delegated to its field-aware parser. -/
def formatKind : QuestionType P ℓ → Fin 4
  | .inl _ => 0
  | .inr (.introspect, _) | .inr (.sample, _) => 1
  | .inr (.read, _) => 2
  | .inr (.hide _, _) => 3

def formatBranch (tag : Fin 4) : PolyTimeFun (Input P ℓ) Bool :=
  match tag.val with
  | 0 => const true
  | 1 => DynamicParser.pairCheck.comp (leftBits.pair (width.pair originalBound))
  | 2 => (DynamicParser.tripleCheck false).comp (leftBits.pair (width.pair originalBound))
  | _ => (DynamicParser.tripleCheck true).comp (leftBits.pair (width.pair width))

def format : PolyTimeFun (Input P ℓ) Bool :=
  choose ((finiteFunction formatKind).comp leftType) formatBranch (const false)

omit [DecidableEq P] in
theorem format_apply (x : Input P ℓ) :
    format x = match leftType x with
      | .inl _ => true
      | .inr (.introspect, _) | .inr (.sample, _) =>
          decide (AnswerParser.pairValid (width x) (originalBound x) (leftBits x))
      | .inr (.read, _) =>
          decide (AnswerParser.tripleValid (width x) (originalBound x) false (leftBits x))
      | .inr (.hide _, _) =>
          decide (AnswerParser.tripleValid (width x) (width x) true (leftBits x)) := by
  simp only [format, choose_apply, comp_apply, finiteFunction_apply]
  rcases ht : leftType x with p | ⟨t,w⟩
  · rfl
  · cases t <;> simp [formatKind, formatBranch, DynamicParser.pairCheck_apply,
      DynamicParser.tripleCheck_apply]

/-- Replace the player's role while retaining the common clock and source. -/
def contextWith (role : PolyTimeFun (Input P ℓ) Bool) :
    PolyTimeFun (Input P ℓ) AuxiliarySource.Context :=
  (AuxiliarySource.budget.comp context).pair ((AuxiliarySource.source.comp context).pair
    ((AuxiliarySource.index.comp context).pair (role.pair
      ((AuxiliarySource.level.comp context).pair (AuxiliarySource.inputPrefix.comp context)))))

def guardFields : PolyTimeFun (Input P ℓ) SourceCompiler.GuardInput :=
  (AuxiliarySource.index.comp context).pair (width.pair (originalBound.pair
    (sourceDim.pair (leftBits.pair rightBits))))

/-- Each directed auxiliary edge has one rule, a role and an optional hiding level. -/
def route (X Z : P) : QuestionType P ℓ × QuestionType P ℓ → Fin 8 × Bool × Option (Fin ℓ)
  | (.inl p, .inr (.sample, w)) => if p = Z then (0,w,none) else (7,w,none)
  | (.inr (.introspect,w), .inr (.sample,v)) => if w = v then (1,w,none) else (7,w,none)
  | (.inr (.introspect,w), .inr (.read,v)) => if w = v then (2,w,none) else (7,w,none)
  | (.inr (.hide k,w), .inr (.read,v)) =>
      if w = v ∧ k.val + 1 = ℓ then (3,w,none) else (7,w,none)
  | (.inr (.hide k,w), .inr (.hide j,v)) =>
      if w = v ∧ k.val + 1 = j.val then (4,w,some k) else (7,w,none)
  | (.inl p, .inr (.hide k,w)) => if p = X ∧ k.val = 0 then (5,w,none) else (7,w,none)
  | (.inr (.introspect,false), .inr (.introspect,true)) => (6,false,none)
  | _ => (7,false,none)

def metadata (X Z : P) : PolyTimeFun (Input P ℓ) (Fin 8 × Bool × Option (Fin ℓ)) :=
  (finiteFunction (route X Z)).comp (leftType.pair rightType)

def sourceContext (X Z : P) : PolyTimeFun (Input P ℓ) AuxiliarySource.Context :=
  contextWith (fst.comp (snd.comp (metadata X Z)))

def nextBranch (U : ClockedUniversalMachine) (X Z : P) (k : Option (Fin ℓ)) :
    PolyTimeFun (Input P ℓ) Bool :=
  match k with
  | none => const true
  | some k => (AuxiliaryHiding.check (SourcePadding.Program.factorFromContext U)
      (SourcePadding.Program.matrixFromContext U) k.val).comp
        ((sourceContext X Z).pair (leftTriple.pair rightTriple))

def branch (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) (tag : Fin 8) : PolyTimeFun (Input P ℓ) Bool :=
  match tag.val with
  | 0 => equal project (fst.comp rightPair)
  | 1 => (ClockedSourceChecks.sampling U).comp
      ((AuxiliarySource.budget.comp context).pair ((AuxiliarySource.source.comp context).pair
        ((const ℓ).pair ((fst.comp (snd.comp (metadata X Z))).pair guardFields))))
  | 2 => readingCheck.comp guardFields
  | 3 => (AuxiliaryBoundary.last (SourcePadding.Program.factorFromContext U)
      (SourcePadding.Program.matrixFromContext U) ℓ).comp
        ((sourceContext X Z).pair (leftTriple.pair
          ((fst.comp rightTriple).pair (fst.comp (snd.comp rightTriple)))))
  | 4 => choose (snd.comp (snd.comp (metadata X Z))) (nextBranch U X Z) (const true)
  | 5 => (AuxiliaryBoundary.first (SourcePadding.Program.factorFromContext U)
      (SourcePadding.Program.matrixFromContext U)).comp
        ((sourceContext X Z).pair (project.pair rightTriple))
  | 6 => (ClockedSourceChecks.cross U).comp
      ((AuxiliarySource.budget.comp context).pair (sourceDecider.pair guardFields))
  | _ => const true

/-- The complete directed auxiliary program, including the source game call. -/
def directed (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) : PolyTimeFun (Input P ℓ) Bool :=
  choose (fst.comp (metadata X Z)) (branch U X Z project) (const true)

theorem directed_apply (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) (x : Input P ℓ) :
    directed U X Z project x = branch U X Z project (route X Z (leftType x,rightType x)).1 x := by
  simp only [directed, choose_apply, comp_apply, fst_apply, metadata, finiteFunction_apply,
    pair_apply]

/-- Both orientations and exact same-type byte consistency are checked.
The Pauli predicate and its format checks are conjoined by the caller. -/
def check (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) : PolyTimeFun (Input P ℓ) Bool :=
  andCheck format (andCheck (format.comp swap)
    (andCheck (ite (equal leftType rightType) (equal leftBits rightBits) (const true))
      (andCheck (directed U X Z project) ((directed U X Z project).comp swap))))

theorem check_iff (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) (x : Input P ℓ) :
    check U X Z project x = true ↔ format x = true ∧ format (swap x) = true ∧
      (leftType x = rightType x → leftBits x = rightBits x) ∧
      directed U X Z project x = true ∧ directed U X Z project (swap x) = true := by
  simp only [check, andCheck_iff, comp_apply, PolyTimeFun.ite_apply, const_apply]
  simp only [equal, ap₂_apply, comp_apply, encoded_apply, treeEq_apply,
    encode_injective.eq_iff, decide_eq_true_eq]
  by_cases h : leftType x = rightType x <;> simp [h]

end MIPRE.Introspection.AuxiliaryDecision
end

end

/- MIPRE.Foundations.Introspection.AuxiliarySourceScan -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual bounded source supplies every hiding-scan query

The seven source levels have three-bit indices. The common source clock
therefore covers all matrix and factor queries at every attained prefix.
This instantiates the generic scan interface with the executable padded
source programs, without assuming any source-query oracle.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliarySourceScan
open Cost SourcePadding SourcePadding.Program AuxiliaryProgram

theorem level_size_le {lam n j : ℕ} (hlam : 2 ≤ lam) (hn : 1 ≤ n) (hj : j < 7) :
    Nat.size (j + 1) ≤ (2 ^ n) ^ lam := by
  have hs : Nat.size (j + 1) ≤ 3 := Nat.size_le.mpr (by norm_num; omega)
  have htwo : 2 ≤ 2 ^ n := (two_le_exp_index_iff n).mpr hn
  have hfour : 4 ≤ (2 ^ n) ^ lam := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left htwo 2
      _ ≤ (2 ^ n) ^ lam := Nat.pow_le_pow_right (by omega) hlam
  omega

/-- Any initial context prefix and level are replaced before the queried
stage. Only its fixed source, clock, index and player matter. -/
theorem queriesCorrectAt (U : ClockedUniversalMachine) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool)
    (initialLevel : ℕ) (initial : Fin Q → CL.𝔽₂) (j : ℕ) (hj : j < 7) :
    AuxiliaryScan.QueriesCorrectAt (factorFromContext U) (matrixFromContext U)
      (queryContext V lam n w initialLevel initial)
      (depthFamily (firstEmbedding hQ) (sourceFamily V n) w) j := by
  intro u hu
  have ha : ∃ x, u = ((depthFamily (firstEmbedding hQ) (sourceFamily V n) w).truncate j).eval x := by
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, hx.symm⟩
  have hjR := level_size_le hV.two_le hn hj
  change factorFromContext U (queryContext V lam n w j u) = _ ∧
    matrixFromContext U (queryContext V lam n w j u) = _
  exact ⟨factorFromContext_legal U V hV hn hQ w j hj hjR u ha,
    matrixFromContext_legal U V hV hn hQ w j hj hjR u ha⟩

theorem queriesCorrectBelow (U : ClockedUniversalMachine) {lam n Q : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hQ : V.sampler.dim (2 ^ n) ≤ Q) (w : Bool)
    (initialLevel : ℕ) (initial : Fin Q → CL.𝔽₂) (k : ℕ) (hk : k ≤ 7) :
    ∀ j < k, AuxiliaryScan.QueriesCorrectAt (factorFromContext U) (matrixFromContext U)
      (queryContext V lam n w initialLevel initial)
      (depthFamily (firstEmbedding hQ) (sourceFamily V n) w) j := by
  intro j hj
  exact queriesCorrectAt U V hV hn hQ w initialLevel initial j (by omega)

end MIPRE.Introspection.AuxiliarySourceScan
end

end


