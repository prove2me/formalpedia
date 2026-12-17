-- Prove2me | Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
-- name    : CVQC_StatePreparation_92f6f44c01
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:46:30.695942+00:00
-- url     : https://prove2.me/theorems/8f66a0a2-a592-54ec-bd3e-cfe45fe50d71
-- title:
--   RSP Honest Tag Paths
-- statement:
--   - **RSP Honest Tag Paths.** Expand only the tape-determined prefix, retaining the adaptive continuation at each literal projected transcript and state.
--   - **RSP Honest Tag Slices.** Separate an indexed array into the entries of an embedded subset and all remaining entries, preserving each original index.
--   - **RSP Tag Preparation Test.** Identify the iterated tensor-product coordinates with an ordered array.
--   - **HN Native Source Kraus.** The first-response Kraus operator, including the exact physically implemented extraction and the fixed answer-independent chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPHonestTagPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagPaths.lean), [Lem_QSampVerif_RSPHonestTagSlices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagSlices.lean), [Lem_QSampVerif_RSPTagPreparationTest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPTagPreparationTest.lean), [Lem_QSampVerif_HNNativeSourceKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSourceKraus.lean), [Lem_QSampVerif_RSPHonestRetainedExperiment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestRetainedExperiment.lean), [Lem_QSampVerif_RSPHonestTagPhysicalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagPhysicalMass.lean), [Lem_QSampVerif_HNNativeIdealTwirlKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeIdealTwirlKraus.lean), [Lem_QSampVerif_RSPHonestAttemptPreparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestAttemptPreparation.lean), [Lem_QSampVerif_RSPHonestTagConditioning](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagConditioning.lean), [Lem_QSampVerif_HNNativeIdealSourceKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeIdealSourceKraus.lean), [Lem_QSampVerif_RSPHonestSelectedBranches](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestSelectedBranches.lean), [Lem_QSampVerif_RSPHonestSelectedTagMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestSelectedTagMass.lean), [Lem_QSampVerif_RSPOrientedPreparationInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPOrientedPreparationInput.lean), [Lem_QSampVerif_RSPRetainedHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestTagPaths.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagPaths


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

private theorem cvqcPrivate1_zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

/-- Expand only the tape-determined prefix, retaining the adaptive continuation
at each literal projected transcript and state. -/
theorem runFrom_prefix_paths (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (cutoff : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (i k remaining : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i + k ≤ cutoff)
    (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i (k + remaining) tr ψ =
      ∑ a : Path P i k, runFrom (party next accept) P (some [true]) (i + k) remaining
        (tr ++ pathTranscript P message i k a) (pathState P message i k a ψ) := by
  induction k generalizing i tr ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (party next accept) P (some [true]) (i + 0) remaining (tr ++ []) ψ
    simp
  | succ k ih =>
    have hNext : next tr = message i := (hFixed tr (by omega)).trans (congrArg message hLen)
    rw [show k + 1 + remaining = (k + remaining) + 1 by omega]
    let f (msg raw : Str) (φ : QState P.n) :=
      runFrom (party next accept) P (some [true]) (i + 1) (k + remaining) (tr ++ [(msg, raw)]) φ
    change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
      | none => f (next tr) [] ψ
      | some s => ∑ a : Qubits s.outW.length, f (next tr) (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, cvqcPrivate1_zero_coin_sum, hNext]
    trans (∑ a : Outcome P.steps[i]?, f (message i) (reply P.steps[i]? a) (response P.steps[i]? (message i) ψ a))
    · generalize h : P.steps[i]? = s
      cases s with
      | none => change f (message i) [] ψ = ∑ _ : Unit, f (message i) [] ψ; simp
      | some s => rfl
    change _ = ∑ a : Outcome P.steps[i]? × Path P (i + 1) k,
      runFrom (party next accept) P (some [true]) (i + (k + 1)) remaining
        (tr ++ ((message i, reply P.steps[i]? a.1) :: pathTranscript P message (i + 1) k a.2))
        (pathState P message (i + 1) k a.2 (response P.steps[i]? (message i) ψ a.1))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have hLen' : (tr ++ [(message i, reply P.steps[i]? a)]).length = i + 1 := by simp [hLen]
    have hs := ih (i + 1) (tr ++ [(message i, reply P.steps[i]? a)]) hLen'
      (by omega) (response P.steps[i]? (message i) ψ a)
    simpa only [f, List.append_assoc, List.singleton_append, show i + 1 + k = i + (k + 1) by omega] using hs

/-- Summing all projected paths preserves the mass of the incoming state. -/
theorem pathState_sum_mass (P : Prover) (message : ℕ → Str) (i k : ℕ) (ψ : QState P.n) :
    (∑ a : Path P i k, bornWeight (pathState P message i k a ψ)) = bornWeight ψ := by
  induction k generalizing i ψ with
  | zero => change (∑ _ : Unit, bornWeight ψ) = _; simp
  | succ k ih =>
    change (∑ a : Outcome P.steps[i]? × Path P (i + 1) k,
      bornWeight (pathState P message (i + 1) k a.2 (response P.steps[i]? (message i) ψ a.1))) = _
    rw [Fintype.sum_prod_type]
    simp only [ih]
    have hRound (s : Option (RoundStep P.n)) :
        (∑ a : Outcome s, bornWeight (response s (message i) ψ a)) = bornWeight ψ := by
      cases s with
      | none =>
        change (∑ _ : Unit, bornWeight ψ) = _
        simp
      | some s =>
        change (∑ a : Qubits s.outW.length,
          bornWeight (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (message i)) ψ)))) =
          bornWeight ψ
        rw [bornWeight_sum_project]
        exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
    exact hRound P.steps[i]?

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)

/-- Fixed-tape instance of the literal source verifier including its final
adaptive tag round. -/
def rspTagTapeParty (S : QFHEScheme) (κ L bits C₀ depth r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) : ClassicalParty :=
  NativeFixedTranscript.party
    (fun tr => rspVerifierNext S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd))
    (fun tr => rspVerifierAccepted S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd))

private theorem cvqcPrivate1_rspTag_accept_prefix (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (tag : Str)
    (hRaw : raw.length = 2 * rspAttemptCount C₀ modes.length depth) :
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
    rspVerifierAccepted S κ L bits C₀ depth r modes decode tape (raw ++ [tag]) =
      (rspAttemptChecks C₀ depth modes.length log && rspTagReplyAccepted r log tag) := by
  unfold rspVerifierAccepted
  have hTake : (raw ++ [tag]).take (2 * rspAttemptCount C₀ modes.length depth) = raw := by
    rw [← hRaw]
    simp
  have hGet : (raw ++ [tag]).getD (2 * rspAttemptCount C₀ modes.length depth) [] = tag := by
    rw [← hRaw, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  dsimp only
  rw [hTake, hGet]
  simp [List.length_append, hRaw]

omit [NeZero r] in
private theorem cvqcPrivate1_honestTag_lookup :
    (d.prover A).steps[2 * d.attempts]? = some (d.tag.step A) := by
  change (d.sourceSteps A ++ [d.tag.step A])[2 * d.attempts]? = _
  have hLength := d.sourceSteps_length A
  rw [List.getElem?_append_right (by omega)]
  simp [hLength]

/-- For each fixed tape, the actual honest protocol is a sum over the
physical source paths that pass the counters followed by their actual tag effects. -/
theorem HonestRSPSchedule.fixedTape_tag_acceptance (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth) :
    let message := rspIndexedMessage S κ L bits C₀ depth modes tape
    let party := rspTagTapeParty S κ L bits C₀ depth r modes decode tape
    runParty party (d.prover A) (2 * d.attempts + 1) (some [true]) =
      ∑ a : Path (d.prover A) 0 (2 * d.attempts),
        let raw := (pathTranscript (d.prover A) message 0 (2 * d.attempts) a).map Prod.snd
        let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
        if rspAttemptChecks C₀ depth modes.length log then
          (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log))
            (pathState (d.prover A) message 0 (2 * d.attempts) a (zeroState (d.prover A).n))).re else 0 := by
  let P := d.prover A
  let N := d.attempts
  let message := rspIndexedMessage S κ L bits C₀ depth modes tape
  let next (tr : Transcript) := rspVerifierNext S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd)
  let accept (tr : Transcript) := rspVerifierAccepted S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd)
  let C := NativeFixedTranscript.party next accept
  have hFixed (tr : Transcript) (h : tr.length < 2 * N) : next tr = message tr.length := by
    have hRaw : (tr.map Prod.snd).length < 2 * rspAttemptCount C₀ modes.length depth := by
      simpa only [List.length_map, ← hAttempts] using h
    simpa only [next, message, List.length_map] using
      rspVerifierNext_eq_indexedMessage S κ L bits C₀ depth r modes decode tape (tr.map Prod.snd) hRaw
  change runFrom C P (some [true]) 0 (2 * N + 1) [] (zeroState P.n) = _
  rw [show runFrom C P (some [true]) 0 (2 * N + 1) [] (zeroState P.n) = _ from
    runFrom_prefix_paths P next accept message (2 * N) hFixed 0 (2 * N) 1 [] rfl (by simp) (zeroState P.n)]
  apply Finset.sum_congr rfl
  intro a _
  let tr := pathTranscript P message 0 (2 * N) a
  let raw := tr.map Prod.snd
  let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
  let ψ : QState (d.tag.width A) := pathState P message 0 (2 * N) a (zeroState P.n)
  let tag := d.tag.step A
  have hRaw : raw.length = 2 * rspAttemptCount C₀ modes.length depth := by
    simp only [raw, List.length_map, tr, pathTranscript_length, N, hAttempts]
  have hAccept (msg final : Str) : accept (tr ++ [(msg, final)]) =
      (rspAttemptChecks C₀ depth modes.length log && rspTagReplyAccepted r log final) := by
    unfold accept
    rw [List.map_append, List.map_cons, List.map_nil]
    exact cvqcPrivate1_rspTag_accept_prefix S κ L bits C₀ depth modes decode tape raw final hRaw
  have hNext : next tr =
      if rspAttemptChecks C₀ depth modes.length log then rspVerifierTagMessage r log else [] :=
    rspVerifierNext_tag S κ L bits C₀ depth r modes decode tape raw hRaw
  simp only [Nat.zero_add, List.nil_append]
  change runFrom C P (some [true]) (2 * N) 1 tr ψ =
    if rspAttemptChecks C₀ depth modes.length log then
      (quad (nativeRoundEffect tag (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re else 0
  simp only [runFrom, C, NativeFixedTranscript.party, pow_zero, inv_one, one_mul,
    show P.steps[2 * N]? = some tag from cvqcPrivate1_honestTag_lookup A d, hAccept, hNext]
  let m := if rspAttemptChecks C₀ depth modes.length log then rspVerifierTagMessage r log else []
  let outcomeMass (q : Qubits tag.outW.length) :=
    bornWeight (project tag.outW q (runLayered tag.circ (loadX tag.inW (padEnc m) ψ)))
  change (∑ _ : Qubits 0, ∑ q : Qubits tag.outW.length, outcomeMass q *
    (if (some [rspAttemptChecks C₀ depth modes.length log && rspTagReplyAccepted r log (List.ofFn q)] : Option Str)
      = some [true] then 1 else 0)) = _
  rw [NativeFixedTranscript.cvqcPrivate1_zero_coin_sum]
  cases h : rspAttemptChecks C₀ depth modes.length log
  · simp
  · simp only [Bool.true_and, Option.some.injEq, List.cons.injEq, and_true, if_true]
    rw [nativeRoundEffect_evaluate tag (rspVerifierTagMessage r log) (rspTagReplyAccepted r log) ψ]
    apply Finset.sum_congr rfl
    intro q _
    cases rspTagReplyAccepted r log (List.ofFn q) <;> simp [outcomeMass, m, h]

/-- The original prefix event and its Boolean complement exhaust the actual
fixed-tape experiment, including every physical report branch. -/
theorem rspPrefixTapeParty_complement (S : QFHEScheme) (κ L bits C₀ depth r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (P : Prover) (rounds : ℕ) (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length depth)
    (event : RSPAttemptLog → Bool) :
    runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape event) P rounds (some [true]) +
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape (fun log => !(event log))) P rounds
        (some [true]) = 1 := by
  rw [rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape event P rounds hRounds,
    rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape _ P rounds hRounds]
  rw [← Finset.sum_add_distrib]
  trans ∑ a : Path P 0 rounds, bornWeight (pathState P (rspIndexedMessage S κ L bits C₀ depth modes tape)
    0 rounds a (zeroState P.n))
  · apply Finset.sum_congr rfl
    intro a _
    cases event (rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
      ((pathTranscript P (rspIndexedMessage S κ L bits C₀ depth modes tape) 0 rounds a).map Prod.snd)) <;> simp
  · exact (pathState_sum_mass P _ 0 rounds _).trans (bornWeight_zeroState _)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagSlices


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

abbrev Outside {I J : Type*} (e : J ↪ I) := {i : I // i ∉ Set.range e}

/-- Separate an indexed array into the entries of an embedded subset and
all remaining entries, preserving each original index. -/
def splitAlong {I J X : Type*} (e : J ↪ I) :
    (I → X) ≃ (J → X) × (Outside e → X) where
  toFun f := (f ∘ e, fun j => f j.val)
  invFun p i := if h : i ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    change (if h : i ∈ Set.range e then f (e (Classical.choose h)) else f i) = f i
    split
    · exact congrArg f (Classical.choose_spec ‹i ∈ Set.range e›)
    · rfl
  right_inv p := by
    apply Prod.ext <;> funext i
    · have h : e i ∈ Set.range e := ⟨i, rfl⟩
      change (if h : e i ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨e i, h⟩) = p.1 i
      rw [dif_pos h]
      exact congrArg p.1 (e.injective (Classical.choose_spec h))
    · change (if h : i.val ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨i.val, h⟩) = p.2 i
      rw [dif_neg i.2]

theorem splitAlong_selected {I J X : Type*} (e : J ↪ I)
    (a : (J → X) × (Outside e → X)) (i : J) :
    (splitAlong e).symm a (e i) = a.1 i :=
  congrFun (congrArg Prod.fst ((splitAlong e).apply_symm_apply a)) i

theorem splitAlong_unselected {I J X : Type*} (e : J ↪ I)
    (a : (J → X) × (Outside e → X)) (i : Outside e) :
    (splitAlong e).symm a i.val = a.2 i :=
  congrFun (congrArg Prod.snd ((splitAlong e).apply_symm_apply a)) i

/-- Sum over the retained and unselected coordinates independently once the
acceptance predicate and local apparatus weights have been factored. -/
theorem sum_splitAlong {I J X : Type*} [Fintype I] [Fintype J] [Fintype X] (e : J ↪ I)
    (unselected : (Outside e → X) → ℝ) (retained : (J → X) → ℝ) :
    (∑ a : I → X, unselected (fun i => a i.val) * retained (a ∘ e)) =
      (∑ a, unselected a) * ∑ a, retained a := by
  let split : (I → X) ≃ (J → X) × (Outside e → X) := splitAlong e
  let w (a : (J → X) × (Outside e → X)) := unselected a.2 * retained a.1
  change (∑ a, w (split a)) = _
  rw [split.sum_comp, Fintype.sum_prod_type]
  simp_rw [w, ← Finset.sum_mul, ← Finset.mul_sum]

private def cvqcPrivate2_splitBanks {J Y Z V : Type*} (e : Y ≃ Z × V) :
    (J → Y) ≃ (J → Z) × (J → V) where
  toFun a := (fun i => (e (a i)).1, fun i => (e (a i)).2)
  invFun p i := e.symm (p.1 i, p.2 i)
  left_inv f := funext fun i => e.symm_apply_apply (f i)
  right_inv p := Prod.ext (funext fun i => congrArg Prod.fst (e.apply_symm_apply (p.1 i, p.2 i)))
    (funext fun i => congrArg Prod.snd (e.apply_symm_apply (p.1 i, p.2 i)))

/-- Splittings of the same embedded register identify spectator assignments
in a way that is independent of the live register contents. -/
def wireSubsetSpectatorEquiv {m n : ℕ} {R : Type*} (e : Fin n ↪ Fin m)
    (split : Qubits m ≃ Qubits n × R) (hFirst : ∀ x, (split x).1 = x ∘ e) :
    (Outside e → Bool) ≃ R where
  toFun s := (split ((wireSubsetBasisEquiv e).symm (fun _ => false, s))).2
  invFun s := ((wireSubsetBasisEquiv e) (split.symm (fun _ => false, s))).2
  left_inv s := by
    let old := wireSubsetBasisEquiv e
    let z : Qubits n := fun _ => false
    let x := old.symm (z, s)
    have h : split x = (z, (split x).2) := Prod.ext
      ((hFirst x).trans (congrArg Prod.fst (old.apply_symm_apply (z, s)))) rfl
    change (old (split.symm (z, (split x).2))).2 = s
    rw [← h, Equiv.symm_apply_apply]
    exact congrArg Prod.snd (old.apply_symm_apply (z, s))
  right_inv s := by
    let old := wireSubsetBasisEquiv e
    let z : Qubits n := fun _ => false
    let x := split.symm (z, s)
    have h : old x = (z, (old x).2) := Prod.ext
      ((hFirst x).symm.trans (congrArg Prod.fst (split.apply_symm_apply (z, s)))) rfl
    change (split (old.symm (z, (old x).2))).2 = s
    rw [← h, Equiv.symm_apply_apply]
    exact congrArg Prod.snd (split.apply_symm_apply (z, s))

theorem wireSubsetSpectatorEquiv_slice {m n : ℕ} {R : Type*} (e : Fin n ↪ Fin m)
    (split : Qubits m ≃ Qubits n × R) (hFirst : ∀ x, (split x).1 = x ∘ e)
    (hReplace : ∀ x u, (split (Steane.replaceBits e x u)).2 = (split x).2) (u : Qubits n)
    (s : Outside e → Bool) :
    (wireSubsetBasisEquiv e).symm (u, s) = split.symm (u, wireSubsetSpectatorEquiv e split hFirst s) := by
  let old := wireSubsetBasisEquiv e
  let x := old.symm (fun _ => false, s)
  have hNew : Steane.replaceBits e x u = old.symm (u, s) := by
    apply old.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact funext fun j => Steane.replaceBits_inside _ _ _ _
    · funext j
      exact (Steane.replaceBits_outside _ _ _ _ j.2).trans
        (congrFun (congrArg Prod.snd (old.apply_symm_apply (fun _ => false, s))) j)
  rw [← hNew]
  apply split.injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (by rw [hFirst]; exact funext fun j => Steane.replaceBits_inside _ _ _ _)
    (hReplace x u)

private theorem cvqcPrivate2_nativeRoundEffect_customSlice {m n : ℕ} {R : Type*} [Fintype R]
    (e : Fin n ↪ Fin m) (c : Layered n) (report : List (Fin n)) (accept : Str → Bool) (ψ : QState m)
    (split : Qubits m ≃ Qubits n × R)
    (hFirst : ∀ x, (split x).1 = x ∘ e)
    (hReplace : ∀ x u, (split (Steane.replaceBits e x u)).2 = (split x).2) :
    (quad (nativeRoundEffect ⟨[], Steane.embedCircuit e c, report.map e⟩ [] accept) ψ).re =
      ∑ s : R, (quad (nativeRoundEffect ⟨[], c, report⟩ [] accept) (fun u => ψ (split.symm (u, s)))).re := by
  simp_rw [nativeRoundEffect_evaluate, project_summed_reports]
  have hEmpty {w : ℕ} (ζ : QState w) : loadX ([] : List (Fin w)) (padEnc []) ζ = ζ := by
    funext x
    change ζ (fun j => xor (x j) (xmask [] (padEnc []) j)) = ζ x
    exact congrArg ζ (funext fun j => by simp [xmask])
  simp only [hEmpty, List.map_map]
  rw [← split.symm.sum_comp (fun x => if accept (report.map (x ∘ e)) then
    ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  let x := split.symm (u, s)
  have hData : x ∘ e = u := (hFirst x).symm.trans (congrArg Prod.fst (split.apply_symm_apply (u, s)))
  have hRest (v : Qubits n) : Steane.replaceBits e x v = split.symm (v, s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · rw [hFirst]
      exact funext fun i => Steane.replaceBits_inside _ _ _ _
    · rw [hReplace]
      have h := split.apply_symm_apply (u, s)
      have hTail := congrArg (fun p : Qubits n × R => p.2) h
      exact hTail
  change (if accept (report.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0) = _
  rw [Steane.runEmbedded_apply, hData]
  simp only [hRest]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)

/-- The bank slices outside the nine retained source coordinates. -/
abbrev HonestRSPSchedule.AttemptSpectator := Outside d.reference → Bool

abbrev HonestRSPSchedule.TagSpectators (keep : RSPTagVertex r ↪ Fin d.attempts) :=
  (RSPTagVertex r → d.AttemptSpectator) ×
    (Outside keep → Qubits d.attempt.n) × (Outside (d.allAttemptWires A) → Bool)

private def cvqcPrivate2_referenceCoordinates : (RSPTagVertex r → Qubits 9) ≃ Qubits (r * r * 9) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr (rspTagReferenceOrder r) (Equiv.refl Bool))

/-- All physical source reference wires, before choosing the kept attempts. -/
def HonestRSPSchedule.attemptReferences : (Fin d.attempts × Fin 9) ↪ Fin (d.tag.width A) where
  toFun p := d.attemptWire A p.1 (d.reference p.2)
  inj' p q h := by
    have hBank : p.1 = q.1 := by
      by_contra hn
      exact d.attemptWire_disjoint A p.1 q.1 hn (d.reference p.2) (d.reference q.2) h
    apply Prod.ext hBank
    apply d.reference.injective
    apply (d.attemptWire A p.1).injective
    exact h.trans (congrArg (fun i => d.attemptWire A i (d.reference q.2)) hBank).symm

/-- Separate the retained reference qubits and all discarded basis variables
in the full honest prover register. -/
def HonestRSPSchedule.tagBasis (keep : RSPTagVertex r ↪ Fin d.attempts) :
    Qubits (d.tag.width A) ≃ Qubits (r * r * 9) × d.TagSpectators A keep :=
  let e₀ := d.attemptBasis A
  let e₁ := (splitAlong keep).prodCongr (Equiv.refl _)
  let e₂ := ((cvqcPrivate2_splitBanks (J := RSPTagVertex r) (wireSubsetBasisEquiv d.reference)).prodCongr (Equiv.refl _)).prodCongr
    (Equiv.refl _)
  let e₃ := Equiv.prodAssoc _ _ _
  let e₄ := Equiv.prodAssoc _ _ _
  let e₅ := (cvqcPrivate2_referenceCoordinates (r := r)).prodCongr (Equiv.refl _)
  e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))))

private theorem cvqcPrivate2_tagBasis_first (keep : RSPTagVertex r ↪ Fin d.attempts) (x : Qubits (d.tag.width A)) :
    (d.tagBasis A keep x).1 = x ∘ rspTagReferenceBank r (d.attemptReferences A) keep := by
  funext j
  obtain ⟨⟨v, i⟩, rfl⟩ := (rspTagReferenceOrder r).surjective j
  change (cvqcPrivate2_referenceCoordinates (r := r)
      (fun v j => (d.attemptBasis A x).1 (keep v) (d.reference j))) (rspTagReferenceOrder r (v, i)) =
      x (rspTagReferenceBank r (d.attemptReferences A) keep (rspTagReferenceOrder r (v, i)))
  rw [rspTagReferenceBank_at]
  unfold cvqcPrivate2_referenceCoordinates
  change (fun p : RSPTagVertex r × Fin 9 => (d.attemptBasis A x).1 (keep p.1) (d.reference p.2))
    ((rspTagReferenceOrder r).symm (rspTagReferenceOrder r (v, i))) = _
  rw [Equiv.symm_apply_apply, HonestRSPSchedule.attemptBasis_apply A d x]
  rfl

private theorem cvqcPrivate2_tagBasis_second (keep : RSPTagVertex r ↪ Fin d.attempts) (x : Qubits (d.tag.width A)) :
    (d.tagBasis A keep x).2 =
      ((fun v j => x (d.attemptWire A (keep v) j.val)),
        (fun i j => x (d.attemptWire A i.val j)),
        (fun j => x j.val)) := by
  change ((fun v (j : Outside d.reference) => (d.attemptBasis A x).1 (keep v) j.val),
    (fun (i : Outside keep) j => (d.attemptBasis A x).1 i.val j),
    (fun (j : Outside (d.allAttemptWires A)) => x j.val)) = _
  rw [HonestRSPSchedule.attemptBasis_apply A d x]
  rfl

private theorem cvqcPrivate2_tagBasis_replace (keep : RSPTagVertex r ↪ Fin d.attempts) (x : Qubits (d.tag.width A))
    (u : Qubits (r * r * 9)) :
    let e := rspTagReferenceBank r (d.attemptReferences A) keep
    (d.tagBasis A keep (Steane.replaceBits e x u)).2 = (d.tagBasis A keep x).2 := by
  let e := rspTagReferenceBank r (d.attemptReferences A) keep
  have hMem (q : Fin (d.tag.width A)) (h : q ∈ Set.range e) :
      ∃ (v : RSPTagVertex r) (j : Fin 9), d.attemptWire A (keep v) (d.reference j) = q := by
    obtain ⟨k, hk⟩ := h
    obtain ⟨⟨v, j⟩, rfl⟩ := (rspTagReferenceOrder r).surjective k
    rw [rspTagReferenceBank_at] at hk
    exact ⟨v, j, hk⟩
  change (d.tagBasis A keep (Steane.replaceBits e x u)).2 = (d.tagBasis A keep x).2
  rw [cvqcPrivate2_tagBasis_second, cvqcPrivate2_tagBasis_second]
  refine Prod.ext (funext fun v => funext fun j => ?_) (Prod.ext (funext fun i => funext fun j => ?_)
    (funext fun j => ?_))
  · apply Steane.replaceBits_outside
    rintro h
    obtain ⟨w, k, hk⟩ := hMem _ h
    have hV : keep w = keep v := by
      by_contra hn
      exact d.attemptWire_disjoint A (keep w) (keep v) hn (d.reference k) j.val hk
    exact j.2 ⟨k, (d.attemptWire A (keep v)).injective (hV ▸ hk)⟩
  · apply Steane.replaceBits_outside
    rintro h
    obtain ⟨v, k, hk⟩ := hMem _ h
    have hV : keep v = i.val := by
      by_contra hn
      exact d.attemptWire_disjoint A (keep v) i.val hn (d.reference k) j hk
    exact i.2 ⟨v, hV⟩
  · apply Steane.replaceBits_outside
    rintro h
    obtain ⟨v, k, hk⟩ := hMem _ h
    apply j.2
    refine ⟨finProdFinEquiv (keep v, d.reference k), ?_⟩
    simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply]
    exact hk

/-- The reference vector is the product of the chosen, separately sliced
attempt states in chronological order. -/
def HonestRSPSchedule.retainedProduct (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n) (s : RSPTagVertex r → d.AttemptSpectator) :
    QState (r * r * 9) := fun u => ∏ v : RSPTagVertex r,
      states (keep v) ((wireSubsetBasisEquiv d.reference).symm (fun j => u (rspTagReferenceOrder r (v, j)), s v))

private theorem cvqcPrivate2_bankState_tagBasis (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n) (s : d.TagSpectators A keep)
    (u : Qubits (r * r * 9)) :
    d.bankState A states ((d.tagBasis A keep).symm (u, s)) =
      if s.2.2 = (fun _ => false)
      then (∏ i : Outside keep, states i.val (s.2.1 i)) * d.retainedProduct keep states s.1 u else 0 := by
  let split := d.tagBasis A keep
  let x := split.symm (u, s)
  let e := rspTagReferenceBank r (d.attemptReferences A) keep
  have hFirst : x ∘ e = u := (cvqcPrivate2_tagBasis_first A d keep x).symm.trans
    (congrArg Prod.fst (split.apply_symm_apply (u, s)))
  have hSecond : ((fun v j => x (d.attemptWire A (keep v) j.val)),
      (fun i j => x (d.attemptWire A i.val j)), (fun j => x j.val)) = s :=
    (cvqcPrivate2_tagBasis_second A d keep x).symm.trans (congrArg Prod.snd (split.apply_symm_apply (u, s)))
  have hChosen (v : RSPTagVertex r) :
      x ∘ d.attemptWire A (keep v) =
        (wireSubsetBasisEquiv d.reference).symm (fun j => u (rspTagReferenceOrder r (v, j)), s.1 v) := by
    apply (wireSubsetBasisEquiv d.reference).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j
      have h := congrFun hFirst (rspTagReferenceOrder r (v, j))
      change x (e (rspTagReferenceOrder r (v, j))) = _ at h
      rw [show e = rspTagReferenceBank r (d.attemptReferences A) keep from rfl, rspTagReferenceBank_at] at h
      exact h
    · exact congrFun (congrArg Prod.fst hSecond) v
  have hUnchosen (i : Outside keep) : x ∘ d.attemptWire A i.val = s.2.1 i :=
    congrFun (congrArg (fun y => y.2.1) hSecond) i
  have hElsewhere : (∀ j, (¬∃ i k, d.attemptWire A i k = j) → x j = false) ↔ s.2.2 = (fun _ => false) := by
    have hOutside (j : Fin (d.tag.width A)) :
        j ∈ Set.range (d.allAttemptWires A) ↔ ∃ i k, d.attemptWire A i k = j := by
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective u
        refine ⟨i, k, ?_⟩
        simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.symm_apply_apply] at hu
        exact hu
      · rintro ⟨i, k, hk⟩
        refine ⟨finProdFinEquiv (i, k), ?_⟩
        simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.symm_apply_apply]
        exact hk
    have hLast := congrArg (fun y => y.2.2) hSecond
    constructor
    · intro h
      funext j
      rw [← hLast]
      exact h j.val (fun hn => j.2 ((hOutside j.val).mpr hn))
    · intro h j hj
      let q : Outside (d.allAttemptWires A) := ⟨j, fun hm => hj ((hOutside j).mp hm)⟩
      exact (congrFun hLast q).trans (congrFun h q)
  have hSplit (f : Fin d.attempts → ℂ) :
      ∏ i, f i = (∏ i : Outside keep, f i.val) * ∏ v : RSPTagVertex r, f (keep v) := by
    let _ : Fintype (Set.range keep) := Subtype.fintype (· ∈ Set.range keep)
    let reindex := Equiv.ofInjective keep keep.injective
    have hChosenProd : (∏ v : RSPTagVertex r, f (keep v)) = ∏ i : Set.range keep, f i.val :=
      reindex.prod_comp (fun i => f i.val)
    rw [mul_comm, hChosenProd]
    exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range keep) f).symm
  change d.bankState A states x = _
  unfold HonestRSPSchedule.bankState
  rw [if_congr hElsewhere rfl rfl]
  split
  · rw [hSplit (fun i => states i (x ∘ d.attemptWire A i))]
    simp only [hChosen, hUnchosen, HonestRSPSchedule.retainedProduct, mul_one]
  · rw [mul_zero]

/-- The same exact branch factorization applies to any later effect
on the retained references, including the routed Bell and MBQC tail. -/
theorem HonestRSPSchedule.bankState_retainedEffectSlices (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n)
    (effect : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ) :
    let ψ := d.bankState A states
    let split := d.tagBasis A keep
    (∑ s : d.TagSpectators A keep, (quad effect (fun u => ψ (split.symm (u,s)))).re) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator, (quad effect (d.retainedProduct keep states s)).re := by
  intro ψ split
  let tagMass (s : RSPTagVertex r → d.AttemptSpectator) := (quad effect (d.retainedProduct keep states s)).re
  have hSlice (s : d.TagSpectators A keep) :
      (quad effect (fun u => ψ (split.symm (u, s)))).re =
      if s.2.2 = (fun _ => false) then (∏ i : Outside keep, ‖states i.val (s.2.1 i)‖ ^ 2) * tagMass s.1 else 0 := by
    by_cases h : s.2.2 = (fun _ => false)
    · have hF : (fun u => ψ (split.symm (u, s))) =
          (∏ i : Outside keep, states i.val (s.2.1 i)) • d.retainedProduct keep states s.1 := by
        funext u
        exact (cvqcPrivate2_bankState_tagBasis A d keep states s u).trans (if_pos h)
      rw [if_pos h, hF, quad_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.sq_norm, norm_prod, Finset.prod_pow]
    · have hF : (fun u => ψ (split.symm (u, s))) = 0 := by
        funext u
        exact (cvqcPrivate2_bankState_tagBasis A d keep states s u).trans (if_neg h)
      simp [hF, h, quad]
  simp only [hSlice, Fintype.sum_prod_type]
  have hOutside (s : RSPTagVertex r → d.AttemptSpectator) (u : Outside keep → Qubits d.attempt.n) :
      (∑ v : Outside (d.allAttemptWires A) → Bool,
        if v = (fun _ => false) then (∏ i : Outside keep, ‖states i.val (u i)‖ ^ 2) * tagMass s else 0) =
        (∏ i : Outside keep, ‖states i.val (u i)‖ ^ 2) * tagMass s := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  simp only [hOutside, ← Finset.sum_mul]
  have hProd : (∑ u : Outside keep → Qubits d.attempt.n, ∏ i : Outside keep, ‖states i.val (u i)‖ ^ 2) =
      ∏ i : Outside keep, bornWeight (states i.val) :=
    (Fintype.prod_sum (fun (i : Outside keep) (x : Qubits d.attempt.n) => ‖states i.val x‖ ^ 2)).symm
  simp_rw [hProd]
  simp only [bornWeight, Finset.mul_sum, tagMass]

/-- Apply the branch factorization in the standard physical wire split. -/
theorem HonestRSPSchedule.bankState_retainedEffectFibers (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n)
    (effect : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ) :
    let e := rspTagReferenceBank r (d.attemptReferences A) keep
    let ψ := d.bankState A states
    (∑ s : Outside e → Bool, (quad effect (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,s)))).re) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator, (quad effect (d.retainedProduct keep states s)).re := by
  intro e ψ
  let b := d.tagBasis A keep
  let π := wireSubsetSpectatorEquiv e b (cvqcPrivate2_tagBasis_first A d keep)
  simp_rw [wireSubsetSpectatorEquiv_slice e b (cvqcPrivate2_tagBasis_first A d keep) (cvqcPrivate2_tagBasis_replace A d keep)]
  exact (π.sum_comp (fun s => (quad effect (fun u => ψ (b.symm (u,s)))).re)).trans
    (d.bankState_retainedEffectSlices A keep states effect)

/-- Exact factorization of the physical Bell acceptance on an independent
honest attempt bank. Unselected attempts contribute their full Born mass. -/
theorem HonestRSPSchedule.bankState_tagEffect (keep : RSPTagVertex r ↪ Fin d.attempts)
    (log : RSPAttemptLog) (states : Fin d.attempts → QState d.attempt.n) :
    let ports := rspTagIncidenceWire r (d.attemptReferences A) keep
    (quad (nativeRoundEffect (rspTagNativeStep r ports) [] (rspTagReplyAccepted r log)) (d.bankState A states)).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re := by
  let e := rspTagReferenceBank r (d.attemptReferences A) keep
  let ports := rspTagReferencePorts r
  let step := rspTagNativeStep r ports
  let split := d.tagBasis A keep
  let ψ := d.bankState A states
  let effect := rspRetainedTagEffect r log
  have hEmbedded : (quad (nativeRoundEffect (rspTagNativeStep r (ports.trans e)) [] (rspTagReplyAccepted r log)) ψ).re =
      ∑ s : d.TagSpectators A keep, (quad effect (fun u => ψ (split.symm (u, s)))).re := by
    rw [rspTagNativeStep_embed]
    exact cvqcPrivate2_nativeRoundEffect_customSlice e step.circ step.outW (rspTagReplyAccepted r log) ψ split
      (cvqcPrivate2_tagBasis_first A d keep) (cvqcPrivate2_tagBasis_replace A d keep)
  change (quad (nativeRoundEffect (rspTagNativeStep r (rspTagIncidenceWire r (d.attemptReferences A) keep)) []
    (rspTagReplyAccepted r log)) ψ).re = _
  rw [← rspTagReferencePorts_placement r (d.attemptReferences A) keep, hEmbedded]
  exact d.bankState_retainedEffectSlices A keep states effect

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPTagPreparationTest


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Matrix Classical ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Identify the iterated tensor-product coordinates with an ordered array. -/
def rspPowerTuple (X : Type) : (n : ℕ) → Power X n ≃ (Fin n → X)
  | 0 => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; funext i; exact Fin.elim0 i }
  | n + 1 => ((Equiv.refl X).prodCongr (rspPowerTuple X n)).trans (Fin.consEquiv (fun _ => X))

private theorem cvqcPrivate3_rspPowerTuple_zero (X : Type) (n : ℕ) (x : Power X (n + 1)) :
    rspPowerTuple X (n + 1) x 0 = x.1 := by
  change Fin.cons (α := fun _ => X) x.1 (rspPowerTuple X n x.2) 0 = x.1
  rw [Fin.cons_zero]

private theorem cvqcPrivate3_rspPowerTuple_succ (X : Type) (n : ℕ) (x : Power X (n + 1)) (i : Fin n) :
    rspPowerTuple X (n + 1) x i.succ = rspPowerTuple X n x.2 i := by
  change Fin.cons (α := fun _ => X) x.1 (rspPowerTuple X n x.2) i.succ = _
  rw [Fin.cons_succ]

private theorem cvqcPrivate3_sequence_label_at {X A I : Type} (n : ℕ) (e : Fin n → Ensemble X A I)
    (a : Power I n) (i : Fin n) :
    rspPowerTuple A n ((Ensemble.sequence n e).label a) i = (e i).label (rspPowerTuple I n a i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [cvqcPrivate3_rspPowerTuple_zero, cvqcPrivate3_rspPowerTuple_zero]
      rfl
    · rw [cvqcPrivate3_rspPowerTuple_succ, cvqcPrivate3_rspPowerTuple_succ]
      change rspPowerTuple A n ((Ensemble.sequence n (e ∘ Fin.succ)).label a.2) j =
        (e j.succ).label (rspPowerTuple I n a.2 j)
      exact ih (e ∘ Fin.succ) a.2 j

private theorem cvqcPrivate3_sequence_vec_prod {X A I : Type} (n : ℕ) (e : Fin n → Ensemble X A I)
    (a : Power I n) (x : Power X n) :
    (Ensemble.sequence n e).vec a x = ∏ i, (e i).vec (rspPowerTuple I n a i) (rspPowerTuple X n x i) := by
  induction n with
  | zero => simp [Ensemble.sequence]
  | succ n ih =>
    simp only [Fin.prod_univ_succ, cvqcPrivate3_rspPowerTuple_zero, cvqcPrivate3_rspPowerTuple_succ]
    change (e 0).vec a.1 x.1 * (Ensemble.sequence n (e ∘ Fin.succ)).vec a.2 x.2 =
      (e 0).vec a.1 x.1 * ∏ i : Fin n, (e i.succ).vec (rspPowerTuple I n a.2 i) (rspPowerTuple X n x.2 i)
    exact congrArg (fun u => (e 0).vec a.1 x.1 * u) (ih (e ∘ Fin.succ) a.2 x.2)

variable {r : ℕ} [NeZero r]

/-- View the ordered product of nine-qubit banks as one native reference register. -/
def rspTagPowerBasis (r : ℕ) :
    Power (Qubits 9) (r * r) ≃ Qubits (r * r * 9) :=
  (rspPowerTuple (Qubits 9) (r * r)).trans ((Equiv.curry _ _ _).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

theorem rspTagPowerBasis_at (x : Power (Qubits 9) (r * r)) (v : RSPTagVertex r) (i : Fin 9) :
    rspTagPowerBasis r x (rspTagReferenceOrder r (v, i)) =
      rspPowerTuple (Qubits 9) (r * r) x (rspTagVertexOrder r v) i := by
  change rspPowerTuple (Qubits 9) (r * r) x
    (finProdFinEquiv.symm (finProdFinEquiv (rspTagVertexOrder r v, i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (rspTagVertexOrder r v, i))).2 = _
  rw [Equiv.symm_apply_apply]

/-- The chronological tag predicate uses only axes and decoded labels
at the kept vertices. This copies those entries into its exact log format. -/
def rspTagLabelLog (r : ℕ) (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str) : RSPAttemptLog :=
  ⟨r * r, 0, 0, ((List.finRange (r * r)).map fun i =>
    ⟨i.val, axes i, fun j => (labels i).getD j.val false⟩).reverse⟩

omit [NeZero r] in
theorem tagLabelLog_keep (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str) :
    r * r ≤ (rspTagLabelLog r axes labels).retained.length := by
  simp [rspTagLabelLog]

theorem tagLabelLog_entry (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str)
    (v : RSPTagVertex r) :
    keptAtTagVertex r (rspTagLabelLog r axes labels) (tagLabelLog_keep axes labels) v =
      ⟨(rspTagVertexOrder r v).val, axes (rspTagVertexOrder r v),
        fun i => (labels (rspTagVertexOrder r v)).getD i.val false⟩ := by
  unfold keptAtTagVertex rspTagLabelLog
  simp only [List.get_eq_getElem, List.reverse_reverse, List.getElem_map, List.getElem_finRange]
  rfl

private theorem cvqcPrivate3_reindexTag_quad {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (P : Matrix Y Y ℂ) (f : X → ℂ) :
    quad (P.submatrix e e) f = quad P (f ∘ e.symm) := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply]
  symm
  refine (e.sum_comp fun y => star (f (e.symm y)) * ∑ v, P y v * f (e.symm v)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.symm_apply_apply]
  congr 1
  simpa only [Equiv.symm_apply_apply] using (e.sum_comp fun v => P (e x) v * f (e.symm v)).symm

/-- Test the prepared reference banks in their chronological axis-and-label order. -/
def rspRetainedTest (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    Matrix (Power (Qubits 9) (r * r)) (Power (Qubits 9) (r * r)) ℂ :=
  (effect (rspTagLabelLog r axes (rspPowerTuple Str (r * r) a))).submatrix (rspTagPowerBasis r) (rspTagPowerBasis r)

theorem rspRetainedTest_bounded (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log))
    (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    IndependentEnsembleHybrid.IsEffect (rspRetainedTest effect axes a) := by
  let _ : DecidableEq (Qubits (r * r * 9)) := Classical.decEq _
  let _ : DecidableEq (Power (Qubits 9) (r * r)) := Classical.decEq _
  let P := effect (rspTagLabelLog r axes (rspPowerTuple Str (r * r) a))
  let e := rspTagPowerBasis r
  have h : IndependentEnsembleHybrid.IsEffect P := hEffect _
  change IndependentEnsembleHybrid.IsEffect (P.submatrix e e)
  constructor
  · exact (Matrix.posSemidef_submatrix_equiv e).mpr h.1
  · have hOne : (1 : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ).submatrix e e = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    have hDiff : ((1 : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) - P).submatrix e e =
        (1 : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ).submatrix e e - P.submatrix e e := by
      ext i j
      rfl
    rw [← hOne, ← hDiff]
    exact (Matrix.posSemidef_submatrix_equiv e).mpr h.2

/-- The native Bell check on the retained chronological axis and label table. -/
def rspTagPreparationTest (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    Matrix (Power (Qubits 9) (r * r)) (Power (Qubits 9) (r * r)) ℂ :=
  rspRetainedTest (rspRetainedTagEffect r) axes a

theorem rspTagPreparationTest_bounded (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    IndependentEnsembleHybrid.IsEffect (rspTagPreparationTest axes a) :=
  rspRetainedTest_bounded (rspRetainedTagEffect r) (rspRetainedTagEffect_bounded r) axes a

/-- The native retained effect depends only on the chronological bases and
decoded labels. These assignments can be copied from the original log. -/
theorem rspRetainedTagEffect_eq_labelLog (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str)
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hAxes : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).axes = axes (rspTagVertexOrder r v))
    (hLabel : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).label = fun j =>
      (labels (rspTagVertexOrder r v)).getD j.val false) :
    rspRetainedTagEffect r (rspTagLabelLog r axes labels) = rspRetainedTagEffect r log := by
  have hPrivate (p : RSPTagVertex r × Fin 8) :
      rspTagPrivateLabel r (rspTagLabelLog r axes labels) p = rspTagPrivateLabel r log p := by
    rw [rspTagPrivateLabel_kept r _ (tagLabelLog_keep axes labels), rspTagPrivateLabel_kept r _ hKeep,
      tagLabelLog_entry]
    rw [hAxes, hLabel]
  have hAccept : rspTagReplyAccepted r (rspTagLabelLog r axes labels) = rspTagReplyAccepted r log := by
    funext raw
    unfold rspTagReplyAccepted
    simp only [hPrivate]
  unfold rspRetainedTagEffect
  rw [hAccept]

/-- The abstract effect uses exactly the original replayed private labels. -/
theorem rspTagPreparationTest_eq (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r))
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hAxes : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).axes = axes (rspTagVertexOrder r v))
    (hLabel : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).label = fun j =>
      (rspPowerTuple Str (r * r) a (rspTagVertexOrder r v)).getD j.val false) :
    rspTagPreparationTest axes a = (rspRetainedTagEffect r log).submatrix (rspTagPowerBasis r) (rspTagPowerBasis r) := by
  unfold rspTagPreparationTest rspRetainedTest
  rw [rspRetainedTagEffect_eq_labelLog axes _ log hKeep hAxes hLabel]

/-- Expand a reference-bank test as a direct finite sum on the native tag basis. -/
theorem rspRetainedTest_evaluate {I : Type} [Fintype I]
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (axes : Fin (r * r) → Fin 9 → Axis) (e : Fin (r * r) → Ensemble (Qubits 9) Str I) :
    (Ensemble.sequence (r * r) e).evaluate (rspRetainedTest effect axes) =
      ∑ b : Fin (r * r) → I,
        let log := rspTagLabelLog r axes (fun i => (e i).label (b i))
        let ψ (u : Qubits (r * r * 9)) := ∏ v : RSPTagVertex r,
          (e (rspTagVertexOrder r v)).vec (b (rspTagVertexOrder r v))
            (fun j => u (rspTagReferenceOrder r (v, j)))
        (quad (effect log) ψ).re := by
  let E := Ensemble.sequence (r * r) e
  let bE := rspPowerTuple I (r * r)
  let qE := rspTagPowerBasis r
  let expr (a : Power I (r * r)) :=
    (quad (rspRetainedTest effect axes (E.label a)) (E.vec a)).re
  unfold Ensemble.evaluate
  rw [Complex.re_sum]
  change (∑ a, expr a) = _
  rw [← bE.symm.sum_comp expr]
  apply Finset.sum_congr rfl
  intro b _
  let a := bE.symm b
  have hBits : rspPowerTuple Str (r * r) (E.label a) = fun i => (e i).label (b i) := by
    funext i
    rw [cvqcPrivate3_sequence_label_at]
    exact congrArg (fun v : Fin (r * r) → I => (e i).label (v i)) (bE.apply_symm_apply b)
  have hVec (u : Qubits (r * r * 9)) :
      (E.vec a ∘ qE.symm) u = ∏ v : RSPTagVertex r,
        (e (rspTagVertexOrder r v)).vec (b (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v, j))) := by
    change E.vec a (qE.symm u) = _
    rw [cvqcPrivate3_sequence_vec_prod]
    symm
    refine Eq.trans ?_ ((rspTagVertexOrder r).prod_comp (fun i =>
      (e i).vec (rspPowerTuple I (r * r) a i) (rspPowerTuple (Qubits 9) (r * r) (qE.symm u) i)))
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    · exact congrFun (bE.apply_symm_apply b).symm (rspTagVertexOrder r v)
    · funext i
      rw [← rspTagPowerBasis_at]
      exact congrFun (qE.apply_symm_apply u).symm (rspTagReferenceOrder r (v, i))
  change expr a = _
  unfold expr rspRetainedTest
  rw [cvqcPrivate3_reindexTag_quad, hBits, funext hVec]

theorem rspTagPreparationTest_evaluate {I : Type} [Fintype I]
    (axes : Fin (r * r) → Fin 9 → Axis) (e : Fin (r * r) → Ensemble (Qubits 9) Str I) :
    (Ensemble.sequence (r * r) e).evaluate (rspTagPreparationTest axes) =
      ∑ b : Fin (r * r) → I,
        let log := rspTagLabelLog r axes (fun i => (e i).label (b i))
        let ψ (u : Qubits (r * r * 9)) := ∏ v : RSPTagVertex r,
          (e (rspTagVertexOrder r v)).vec (b (rspTagVertexOrder r v))
            (fun j => u (rspTagReferenceOrder r (v, j)))
        (quad (rspRetainedTagEffect r log) ψ).re :=
  rspRetainedTest_evaluate (rspRetainedTagEffect r) axes e

/-- The actual joint tag test accepts the full ideal product ensemble. -/
theorem rspTagPreparationTest_ideal (axes : Fin (r * r) → Fin 9 → Axis) :
    (Ensemble.sequence (r * r) (fun i => idealPreparationEnsemble (axes i))).evaluate
      (rspTagPreparationTest axes) = 1 := by
  let E := Ensemble.sequence (r * r) (fun i => idealPreparationEnsemble (axes i))
  let test := rspTagPreparationTest axes
  have hTotal : E.mass = 1 := sequence_mass _ _ (fun i => idealPreparationEnsemble_mass (axes i))
  have hCompare (a : Power (Qubits 9) (r * r)) :
      (quad (test (E.label a)) (E.vec a)).re = (quad 1 (E.vec a)).re := by
    let e := rspTagPowerBasis r
    let bitsAt := rspPowerTuple (Qubits 9) (r * r) a
    let labels := rspPowerTuple Str (r * r) (E.label a)
    let log := rspTagLabelLog r axes labels
    let bank : (Fin log.attempts × Fin 9) ↪ Fin (r * r * 9) := finProdFinEquiv.toEmbedding
    have hLabels (i : Fin (r * r)) : labels i = List.ofFn (bitsAt i) := by
      exact cvqcPrivate3_sequence_label_at (r * r) (fun i => idealPreparationEnsemble (axes i)) a i
    have hKeep : r * r ≤ log.retained.length := tagLabelLog_keep axes labels
    have hb : ∀ p ∈ log.retained, p.attempt < log.attempts := by
      simp only [log, rspTagLabelLog, List.mem_reverse, List.mem_map]
      rintro p ⟨i, _, rfl⟩
      exact i.isLt
    have hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
      simp only [log, rspTagLabelLog, List.map_reverse, List.nodup_reverse, List.map_map]
      exact (List.nodup_finRange _).map Fin.val_injective
    let keep := rspTagChosenAttempts r log hKeep hb hn
    have hKeepIndex (v : RSPTagVertex r) : keep v = rspTagVertexOrder r v := by
      apply Fin.ext
      change (keptAtTagVertex r log hKeep v).attempt = (rspTagVertexOrder r v).val
      rw [tagLabelLog_entry]
    have hPorts : rspTagIncidenceWire r bank keep = rspTagReferencePorts r := by
      apply Function.Embedding.ext
      intro p
      change bank (keep (rspTagPort r p).1, (rspTagPort r p).2.succ) =
        finProdFinEquiv (rspTagVertexOrder r (rspTagPort r p).1, (rspTagPort r p).2.succ)
      rw [hKeepIndex]
      rfl
    let scale : ℂ := (Real.sqrt (((2 : ℝ) ^ 9)⁻¹) : ℂ) ^ (r * r)
    let input := chronologicalBankInput r log hKeep hb hn bank (fun _ => scale)
    have hSame : E.vec a ∘ e.symm = input := by
      funext x
      have hAt (v : RSPTagVertex r) (j : Fin 9) :
          rspPowerTuple (Qubits 9) (r * r) (e.symm x) (rspTagVertexOrder r v) j = x (bank (keep v, j)) := by
        rw [hKeepIndex, ← rspTagPowerBasis_at]
        exact congrFun (e.apply_symm_apply x) (rspTagReferenceOrder r (v, j))
      unfold input chronologicalBankInput
      have hVec : E.vec a (e.symm x) = ∏ i : Fin (r * r), (idealPreparationEnsemble (axes i)).vec
          (bitsAt i) (rspPowerTuple (Qubits 9) (r * r) (e.symm x) i) :=
        cvqcPrivate3_sequence_vec_prod (r * r) (fun i => idealPreparationEnsemble (axes i)) a (e.symm x)
      change E.vec a (e.symm x) = _
      rw [hVec]
      simp only [idealPreparationEnsemble_vec, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, scale]
      rw [mul_comm]
      congr 1
      symm
      refine Eq.trans ?_ (Equiv.prod_comp (rspTagVertexOrder r)
        (fun i => sourceBankAmplitude (axes i) (bitsAt i) (rspPowerTuple (Qubits 9) (r * r) (e.symm x) i)))
      apply Finset.prod_congr rfl
      intro v _
      rw [tagLabelLog_entry]
      congr 1
      · funext j
        change (labels (rspTagVertexOrder r v)).getD j.val false = _
        rw [hLabels, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
      · exact funext fun j => (hAt v j).symm
    have hPass : (quad (rspRetainedTagEffect r log) input).re = bornWeight input := by
      have hh := rspStaticTagEffect_honest log hKeep hb hn bank (fun _ => scale) (fun _ _ _ _ => rfl)
      dsimp only at hh
      unfold rspStaticTagEffect at hh
      change (quad (nativeRoundEffect (rspTagNativeStep r (rspTagIncidenceWire r bank keep)) []
        (rspTagReplyAccepted r log)) input).re = bornWeight input at hh
      rw [hPorts] at hh
      exact hh
    change (quad ((rspRetainedTagEffect r log).submatrix e e) (E.vec a)).re = _
    rw [cvqcPrivate3_reindexTag_quad, hSame, hPass, ← hSame]
    have hOne : (quad (1 : Matrix (Power (Qubits 9) (r * r)) (Power (Qubits 9) (r * r)) ℂ) (E.vec a)).re =
        bornWeight (E.vec a) := by
      simp only [quad, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, bornWeight,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    rw [hOne]
    exact e.symm.sum_comp (fun y => ‖E.vec a y‖ ^ 2)
  change E.evaluate test = 1
  rw [← show E.evaluate (fun _ => 1) = 1 by rw [Ensemble.evaluate_one, hTotal, Complex.one_re]]
  simp only [Ensemble.evaluate, Complex.re_sum, hCompare]

/-- A bank of actual QFHE preparations passes the exact joint Bell test,
losing at most the sum of its individual QFHE correctness errors. -/
theorem rspTagPreparationTest_real {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (axes : Fin (r * r) → Fin 9 → Axis) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let real := Ensemble.sequence (r * r) (fun i => framedPreparationEnsemble S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) (axes i))
    1 - (r * r : ℕ) * ε ≤ real.evaluate (rspTagPreparationTest axes) := by
  have h := sourcePreparationSequence_correct M κ L packetSize data gates reports hFit hPackets hCompiler
    σ ε hCorrect hDepth hSize (r * r) axes (rspTagPreparationTest axes) (rspTagPreparationTest_bounded axes)
  dsimp only at h
  rw [rspTagPreparationTest_ideal] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSourceKraus


set_option autoImplicit false
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix Kronecker ComplexOrder

abbrev RetainedBasis (n : ℕ) := Qubits 9 × (Bool × RetainedMemory n)

private theorem cvqcPrivate4_gram_eq_one_of_bornWeight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) (hK : ∀ ψ : A → ℂ, bornWeight (K *ᵥ ψ) = bornWeight ψ) :
    Kᴴ * K = 1 := by
  let e := (EuclideanSpace.equiv A ℂ).toLinearEquiv
  let f := (EuclideanSpace.equiv B ℂ).toLinearEquiv
  let L := (f.symm.toLinearMap.comp K.toLin').comp e.toLinearMap
  have hNorm (ψ : EuclideanSpace ℂ A) : ‖L ψ‖ = ‖ψ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact hK ψ.ofLp
  let U : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B := ⟨L, hNorm⟩
  ext x y
  have h := U.inner_map_map (WithLp.toLp 2 (Pi.single x (1 : ℂ))) (WithLp.toLp 2 (Pi.single y (1 : ℂ)))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  change dotProduct (K *ᵥ Pi.single y 1) (star (K *ᵥ Pi.single x 1)) =
    dotProduct (Pi.single y 1) (star (Pi.single x 1)) at h
  have he (a : A) : K *ᵥ Pi.single a 1 = fun z => K z a := by
    funext z
    simp [Matrix.mulVec_single]
  simp only [he] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  change dotProduct (star (fun z => K z x)) (fun z => K z y) = _
  rw [dotProduct_comm, h, dotProduct_comm, dotProduct_single, mul_one]
  by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply, Pi.single, eq_comm]

private theorem cvqcPrivate4_krausFamily_of_bornWeight {A B I : Type*}
    [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] (K : I → Matrix B A ℂ)
    (hK : ∀ ψ : A → ℂ, ∑ i, bornWeight (K i *ᵥ ψ) = bornWeight ψ) :
    IsKrausFamily K := by
  let F : Matrix (I × B) A ℂ := Matrix.of fun p a => K p.1 p.2 a
  have hF (ψ : A → ℂ) : bornWeight (F *ᵥ ψ) = bornWeight ψ := by
    unfold bornWeight
    rw [Fintype.sum_prod_type]
    exact hK ψ
  have hh := cvqcPrivate4_gram_eq_one_of_bornWeight F hF
  have he : Fᴴ * F = ∑ i, (K i)ᴴ * K i := by
    ext a b
    simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
  exact he.symm.trans hh

/-- The first-response Kraus operator, including the exact physically
implemented extraction and the fixed answer-independent chart. -/
noncomputable def retainedRecordOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) (r : SourceRecord S κ L first) :
    Matrix (RetainedBasis n) (Qubits n) ℂ :=
  (retainedLayoutState n).toMatrix' *
    sourceSignedDilation B anchor *
    compiledFirstOperator S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) r

theorem retainedRecordOperator_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) (r : SourceRecord S κ L first) (ψ : QState n) :
    retainedRecordOperator S κ L first B anchor q r *ᵥ ψ =
      retainedLayoutState n (sourceSignedDilation B anchor *ᵥ
        compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r) := by
  simp only [retainedRecordOperator, ← Matrix.mulVec_mulVec, compiledFirstOperator_mulVec]
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

theorem retainedRecordOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (q : Question 9) :
    IsKrausFamily (retainedRecordOperator S κ L first B anchor q) := by
  apply cvqcPrivate4_krausFamily_of_bornWeight
  intro ψ
  simp only [retainedRecordOperator_mulVec, retainedLayoutState_bornWeight,
    bornWeight_isometry _ (sourceSignedDilation_isometry B anchor)]
  exact compiledCHSHFirstState_sum S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ

/-- The real source's answer-specific Kraus operator preserves the actual
branch weight of the corresponding encrypted first-response record. -/
noncomputable def nativeRealBranchOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) (r : SourceRecord S κ L first) : Matrix (RetainedBasis n) (Qubits n) ℂ :=
  if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
    retainedRecordOperator S κ L first B anchor (preparationQuestion 9 axes) r else 0

noncomputable def nativeRealSourceBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (v : Qubits 9) : Superop (Qubits n) (RetainedBasis n) :=
  krausApply (nativeRealBranchOperator S κ L first B anchor axes decode v)

theorem nativeRealBranchOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) :
    IsKrausFamily (fun p : Qubits 9 × SourceRecord S κ L first =>
      nativeRealBranchOperator S κ L first B anchor axes decode p.1 p.2) := by
  unfold IsKrausFamily
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  let K := retainedRecordOperator S κ L first B anchor (preparationQuestion 9 axes)
  have hTerm (r : SourceRecord S κ L first) :
      (∑ v : Qubits 9, (nativeRealBranchOperator S κ L first B anchor axes decode v r)ᴴ *
        nativeRealBranchOperator S κ L first B anchor axes decode v r) = (K r)ᴴ * K r := by
    let label := preparationBits (oldSourceLabel S κ L first axes decode r)
    rw [Finset.sum_eq_single label]
    · simp [nativeRealBranchOperator, label, K]
    · intro v _ hv
      simp [nativeRealBranchOperator, label, hv]
    · simp
  simp only [hTerm]
  exact retainedRecordOperator_krausFamily S κ L first B anchor _

/-- The branch operators of Section 13 reproduce the physical real source
on every pure input, with the original outcome probability already included. -/
theorem nativeRealSourceBranch_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (v : Qubits 9) :
    let ψ := runLayered prep (zeroState n)
    nativeRealSourceBranch S κ L first B anchor axes decode v (Matrix.vecMulVec ψ (star ψ)) =
      nativeLabelledSource S κ L first B prep anchor axes decode false v := by
  dsimp only
  simp only [nativeRealSourceBranch, krausApply, nativeLabelledSource]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : v = preparationBits (oldSourceLabel S κ L first axes decode r)
  · rw [nativeRealBranchOperator, if_pos h, if_pos h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec, retainedRecordOperator_mulVec]
    ext x y
    rfl
  · rw [nativeRealBranchOperator, if_neg h, if_neg h]
    simp

/-- The trace of the normalized complete preparation instrument is exactly
the input trace, before any postselection. -/
theorem nativeRealSourceBranch_sum_trace {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ v : Qubits 9, (nativeRealSourceBranch S κ L first B anchor axes decode v ρ).trace) = ρ.trace := by
  have hK := nativeRealBranchOperator_krausFamily S κ L first B anchor axes decode
  unfold IsKrausFamily at hK
  let K (v : Qubits 9) (r : SourceRecord S κ L first) := nativeRealBranchOperator S κ L first B anchor axes decode v r
  simp only [nativeRealSourceBranch, krausApply, Matrix.trace_sum]
  change (∑ v : Qubits 9, ∑ r : SourceRecord S κ L first, (K v r * ρ * (K v r)ᴴ).trace) = ρ.trace
  have hOne (v : Qubits 9) (r : SourceRecord S κ L first) :
      (K v r * ρ * (K v r)ᴴ).trace = (((K v r)ᴴ * K v r) * ρ).trace := by
    rw [Matrix.trace_mul_comm (K v r * ρ), ← Matrix.mul_assoc]
  simp only [hOne, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [Fintype.sum_prod_type] at hK
  change (∑ v : Qubits 9, ∑ r : SourceRecord S κ L first, (K v r)ᴴ * K v r) = 1 at hK
  rw [hK, Matrix.one_mul]

theorem nativeRealSourceBranch_positive {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.PosSemidef) (v : Qubits 9) :
    (nativeRealSourceBranch S κ L first B anchor axes decode v ρ).PosSemidef := by
  unfold nativeRealSourceBranch krausApply
  exact Matrix.posSemidef_sum _ fun r _ => hρ.mul_mul_conjTranspose_same _

/-- The actual collection of unnormalized answers can be evaluated by a
uniform nine-bit average and the factor 512 used in the Fourier expansion. -/
theorem nativeRealSource_uniform_answer {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ v : Qubits 9, (Matrix.single v v (1 : ℂ)) ⊗ₖ
      nativeRealSourceBranch S κ L first B anchor axes decode v ρ) =
    (512 : ℂ) • ((1 / 512 : ℂ) • ∑ v : Qubits 9, (Matrix.single v v (1 : ℂ)) ⊗ₖ
      nativeRealSourceBranch S κ L first B anchor axes decode v ρ) := by
  rw [smul_smul, show (512 : ℂ) * (1 / 512) = 1 by norm_num, one_smul]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestRetainedExperiment


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open BoundedStackExecution Turing HonestSourceEval
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def cvqcPrivate5_sourceReferenceSplit {n : ℕ} (ref : Fin 11 ↪ Fin n) :
    Qubits n ≃ Qubits 9 × (Qubits 2 × (Outside ref → Bool)) :=
  (wireSubsetBasisEquiv ref).trans ((sourceAuxSplit.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The nine useful source coordinates in the full eleven-wire reference. -/
def nineReference {n : ℕ} (ref : Fin 11 ↪ Fin n) : Fin 9 ↪ Fin n :=
  (Fin.castLEEmb (by decide : 9 ≤ 11)).trans ref

private theorem cvqcPrivate5_sourceReferenceSplit_first {n : ℕ} (ref : Fin 11 ↪ Fin n) (x : Qubits n) :
    (cvqcPrivate5_sourceReferenceSplit ref x).1 = x ∘ nineReference ref := rfl

private theorem cvqcPrivate5_sourceReferenceSplit_keep {n : ℕ} (ref : Fin 11 ↪ Fin n) (x : Qubits n) (u : Qubits 9) :
    (cvqcPrivate5_sourceReferenceSplit ref (Steane.replaceBits (nineReference ref) x u)).2 = (cvqcPrivate5_sourceReferenceSplit ref x).2 := by
  let e := nineReference ref
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change Steane.replaceBits e x u (ref (Fin.natAdd 9 i)) = x (ref (Fin.natAdd 9 i))
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val (ref.injective hj)
    have hBound := j.isLt
    change j.val = 9 + i.val at h
    omega
  · change Steane.replaceBits e x u j.val = x j.val
    apply Steane.replaceBits_outside
    rintro ⟨i, h⟩
    exact j.2 ⟨Fin.castLE (by decide) i, h⟩

/-- Reindex the discarded physical coordinates into the two auxiliary source
qubits and the remaining register. The live nine-bit basis assignment stays fixed. -/
def sourceReferenceSpectators {n : ℕ} (ref : Fin 11 ↪ Fin n) :
    (Outside (nineReference ref) → Bool) ≃ Qubits 2 × (Outside ref → Bool) :=
  wireSubsetSpectatorEquiv (nineReference ref) (cvqcPrivate5_sourceReferenceSplit ref) (cvqcPrivate5_sourceReferenceSplit_first ref)

theorem sourceReferenceSpectators_slice {n : ℕ} (ref : Fin 11 ↪ Fin n) (u : Qubits 9)
    (s : Outside (nineReference ref) → Bool) :
    let p := sourceReferenceSpectators ref s
    (wireSubsetBasisEquiv (nineReference ref)).symm (u, s) =
      (wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, p.1), p.2) :=
  wireSubsetSpectatorEquiv_slice (nineReference ref) (cvqcPrivate5_sourceReferenceSplit ref)
    (cvqcPrivate5_sourceReferenceSplit_first ref) (cvqcPrivate5_sourceReferenceSplit_keep ref) u s

variable {r : ℕ} [NeZero r]

/-- Fully expanded retained experiment: the branch records contain the
actual key and encryption tapes, first replies and discarded basis slices. -/
def rspRetainedPreparationExperimentWith {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) : ℝ :=
  let response (i : Fin (r * r)) (b : PreparationBranchAtLength S κ L first ref (Question.frameWidth 9)) :=
    let x := prepCode (axes i)
    let key := S.gen κ L (List.ofFn b.1)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b.2.1)]
    (decodeFirstReply S key.1 sourceCircuit.code packet (List.ofFn b.2.2.1),
      project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n))))
  let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  weight ^ (r * r) * ∑ b : Fin (r * r) → PreparationBranchAtLength S κ L first ref (Question.frameWidth 9),
    let log := rspTagLabelLog r axes (fun i => (response i (b i)).1)
    let ψ (u : Qubits (r * r * 9)) := ∏ v : RSPTagVertex r,
      let i := rspTagVertexOrder r v
      let s := (b i).2.2.2
      (response i (b i)).2 ((wireSubsetBasisEquiv ref).symm
        (sourceAuxSplit.symm (fun j => u (rspTagReferenceOrder r (v, j)), s.1), s.2))
    (quad (effect log) ψ).re

theorem rspRetainedPreparationExperimentWith_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) :
    rspRetainedPreparationExperimentWith S κ L first ref axes effect =
      (Ensemble.sequence (r * r) (fun i => framedPreparationEnsemble S κ L first ref (axes i))).evaluate
        (rspRetainedTest effect axes) := by
  rw [rspRetainedTest_evaluate]
  unfold rspRetainedPreparationExperimentWith
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  let amp : ℂ := (Real.sqrt weight : ℂ)
  have hData (i : Fin (r * r)) := @sourcePreparationEnsemble_reindex_data n (Question.frameWidth 9)
    S κ L first ref (prepCode (axes i)) (prepCode_length (axes i)) (b i)
  have hLabel (i : Fin (r * r)) := congrArg Prod.fst (hData i)
  have hVec (i : Fin (r * r)) := congrArg Prod.snd (hData i)
  dsimp only at hLabel hVec
  simp only [framedPreparationEnsemble, hLabel, hVec, sourcePreparationBranchData_amp, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const]
  have hCard : Fintype.card (RSPTagVertex r) = r * r := by
    rw [Fintype.card_congr (rspTagVertexOrder r), Fintype.card_fin]
  rw [Finset.card_univ, hCard]
  have hSingleAmp : star amp * amp = (weight : ℂ) := by
    change star (Real.sqrt weight : ℂ) * (Real.sqrt weight : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold weight; positivity)]
  have hAmp : (star (amp ^ (r * r)) * amp ^ (r * r)) = (weight ^ (r * r) : ℝ) := by
    rw [star_pow, ← mul_pow, hSingleAmp, Complex.ofReal_pow]
  rw [show (Real.sqrt (((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹) : ℂ) =
      amp from rfl]
  rw [show (fun u : Qubits (r * r * 9) => amp ^ (r * r) * _) = amp ^ (r * r) • (fun u => _) from rfl]
  rw [quad_smul, hAmp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

def rspRetainedPreparationExperiment {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis) : ℝ :=
  rspRetainedPreparationExperimentWith S κ L first ref axes (rspRetainedTagEffect r)

theorem rspRetainedPreparationExperiment_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis) :
    rspRetainedPreparationExperiment S κ L first ref axes =
      (Ensemble.sequence (r * r) (fun i => framedPreparationEnsemble S κ L first ref (axes i))).evaluate
        (rspTagPreparationTest axes) :=
  rspRetainedPreparationExperimentWith_eq S κ L first ref axes (rspRetainedTagEffect r)

/-- QFHE correctness controls any bounded continuation on the retained
labels and reference banks, with one loss per selected attempt. -/
theorem rspRetainedPreparationExperimentWith_lower {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (axes : Fin (r * r) → Fin 9 → Axis)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let ideal := (Ensemble.sequence (r * r) (fun i => idealPreparationEnsemble (axes i))).evaluate
      (rspRetainedTest effect axes)
    ideal - (r * r : ℕ) * ε ≤ rspRetainedPreparationExperimentWith S κ L
      (attachedFirst A d questionCap) (attachedReference A d questionCap) axes effect := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  let first := attachedFirst A d questionCap
  change _ ≤ rspRetainedPreparationExperimentWith S κ L first ref axes effect
  rw [rspRetainedPreparationExperimentWith_eq S κ L first ref axes effect]
  exact sourcePreparationSequence_correct M κ L packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize (r * r) axes (rspRetainedTest effect axes) (rspRetainedTest_bounded effect hEffect axes)

/-- With fresh independent cryptographic coins at the kept vertices, the
actual preparation branch experiment passes the checked Bell predicate. -/
theorem rspRetainedPreparationExperiment_lower {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (axes : Fin (r * r) → Fin 9 → Axis) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    1 - (r * r : ℕ) * ε ≤ rspRetainedPreparationExperiment S κ L
      (attachedFirst A d questionCap) (attachedReference A d questionCap) axes := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  let first := attachedFirst A d questionCap
  change _ ≤ rspRetainedPreparationExperiment S κ L first ref axes
  rw [rspRetainedPreparationExperiment_eq S κ L first ref axes]
  exact rspTagPreparationTest_real M κ L packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize axes

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagPhysicalMass


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open IndependentEnsembleHybrid
open BoundedStackExecution Turing E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The exact accepted raw-program interfaces of the published tag compiler. -/
def SourceTagCompilerCorrect (f : Str → Str) : Prop :=
  ∀ (r stride base width gates reports : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin width),
    (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    (rspTagEval r width ports).circ.flatten.length ≤ gates →
    (rspTagEval r width ports).outW.length ≤ reports →
    f (tagProgramHeader r stride base width gates reports ++ rspVerifierTagMessage r log) =
      rawEvalProgram width gates reports (rspTagEval r width ports) (by exact le_rfl)

theorem sourceTagCompiler_exists : ∃ f : Str → Str, PolyTimeComputable f ∧ SourceTagCompilerCorrect f :=
  rspTagRawProgram_polytime

/-- The final physical round has the literal Bell readout effect on the
selected attempt banks, even with additional data operations. -/
def TagRoundBounds.BellEffectCorrect (d : TagRoundBounds r) (A : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (A.tm.Γ k)] (N : ℕ) : Prop :=
  ∀ (log : RSPAttemptLog), log.attempts = N →
    ∀ (hStride : d.base + 9 ≤ d.stride) (hFit : log.attempts * d.stride ≤ d.pipeline.data)
      (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
      (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup),
      let ports := rspTagIncidenceWire r (d.attemptBank log.attempts hStride hFit) (rspTagChosenAttempts r log hKeep hb hn)
      let E := rspTagEval r d.pipeline.data ports
      let e := dataWire (d.pipeline.layout A)
      let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
      let packet := rspVerifierTagMessage r log
      let pass := rspTagReplyAccepted r log
      ∀ (ψ : QState (d.width A)),
        TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ →
        (quad (nativeRoundEffect (d.step A) packet pass) ψ).re =
          (quad (nativeRoundEffect direct [] pass) ψ).re

theorem TagRoundBounds.bellEffectCorrect (d : TagRoundBounds r) (N : ℕ)
    (hCompiler : SourceTagCompilerCorrect f)
    (hBounds : d = rspTagBounds M r N d.stride d.base) :
    d.BellEffectCorrect M.toTM2ComputableAux N := by
  intro log hAttempts hStride hFit hKeep hb hn
  let bank := d.attemptBank log.attempts hStride hFit
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let E := rspTagEval r d.pipeline.data ports
  let packet := rspVerifierTagMessage r log
  dsimp only
  intro ψ hReady
  have hPacket' : packet.length ≤ rspTagPacketBound r N := by
    rw [← hAttempts]
    exact rspVerifierTagMessage_length_le r log hb hn
  have hPacket : packet.length ≤ d.packetLength := by
    rw [show d.packetLength = rspTagPacketBound r N from congrArg TagRoundBounds.packetLength hBounds]
    exact hPacket'
  have hTime : M.time.eval (d.header ++ packet).length ≤ d.pipeline.time := by
    rw [hBounds]
    exact (rspTagBounds_compiler_fits M r N d.stride d.base packet hPacket').1
  have hCap : (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap := by
    rw [hBounds]
    exact (rspTagBounds_compiler_fits M r N d.stride d.base packet hPacket').2
  have hG : E.circ.flatten.length ≤ d.pipeline.gates := by
    rw [rspTagEval_gateLength]
    exact (congrArg (fun t : TagRoundBounds r => t.pipeline.gates) hBounds).ge
  have hR : E.outW.length ≤ d.pipeline.reports :=
    (rspTagNativeStep_report_length r ports).le.trans d.reportLength.ge
  have hRaw := hCompiler r d.stride d.base d.pipeline.data d.pipeline.gates d.pipeline.reports
    log hKeep hb hn bank (fun _ _ => rfl) hG hR
  exact d.effect_eq_direct M log hKeep hb hn bank hPacket hTime hCap ψ hReady hG hRaw

/-- The physical adaptive tag round has exactly the chronological retained
product effect for any fixed-tape and raw-report branch meeting the counters. -/
theorem HonestRSPSchedule.tagEffect_eq_retainedProduct_of_effect (d : HonestRSPSchedule r)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (message : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (log : RSPAttemptLog) (hAttempts : log.attempts = d.attempts)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let keep := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hAttempts.le)
    let ψ := pathState (d.prover A) message 0 (2 * d.attempts) (d.sourcePaths A reports) (zeroState (d.prover A).n)
    let states := fun i => d.attemptState message reports i (zeroState d.attempt.n)
    (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re := by
  let A := M.toTM2ComputableAux
  let keep₀ := rspTagChosenAttempts r log hKeep hb hn
  let keep := keep₀.trans (Fin.castLEEmb hAttempts.le)
  let path := d.sourcePaths A reports
  let ψ := pathState (d.prover A) message 0 (2 * d.attempts) path (zeroState (d.prover A).n)
  let states := fun i => d.attemptState message reports i (zeroState d.attempt.n)
  let packet := rspVerifierTagMessage r log
  have hFitsData : log.attempts * d.tag.stride ≤ d.tag.pipeline.data := by
    rw [hAttempts]
    exact d.dataFits
  let bank := d.tag.attemptBank log.attempts d.bankFits hFitsData
  let e := dataWire (d.tag.pipeline.layout A)
  let ports := rspTagIncidenceWire r bank keep₀
  let E := rspTagEval r d.tag.pipeline.data ports
  have hPlace : ports.trans e = rspTagIncidenceWire r (d.attemptReferences A) keep := by
    apply Function.Embedding.ext
    intro p
    let v := (rspTagPort r p).1
    let j := (rspTagPort r p).2.succ
    change e (bank (keep₀ v, j)) = d.attemptWire A (keep v) (d.reference j)
    rw [HonestRSPSchedule.attemptWire_reference A d (keep v) j]
    apply congrArg e
    apply Fin.ext
    rfl
  have hReady := d.path_tag_ready A message path
  have hDirect := hTag log hAttempts d.bankFits hFitsData hKeep hb hn ψ hReady
  have hEmbed := rspTagNativeStep_embed e ports
  change rspTagNativeStep r (ports.trans e) = ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩ at hEmbed
  change (quad (nativeRoundEffect (d.tag.step A) packet (rspTagReplyAccepted r log)) ψ).re = _
  refine hDirect.trans ?_
  rw [← hEmbed, hPlace]
  have hState : ψ = d.bankState A states := by
    have hStart : zeroState (d.prover A).n = d.bankState A (fun _ => zeroState d.attempt.n) := (d.bankState_zero A).symm
    unfold ψ
    rw [hStart]
    change pathState (d.prover A) message (2 * 0) (2 * d.attempts)
      (d.sourcePath A reports 0 d.attempts (by omega)) (d.bankState A (fun _ => zeroState d.attempt.n)) = _
    have hh := d.sourcePath_state A message reports 0 d.attempts (by omega) (fun _ => zeroState d.attempt.n)
    simpa only [Nat.zero_le, Nat.zero_add, Fin.isLt, and_self, if_true] using hh
  rw [hState]
  exact d.bankState_tagEffect A keep log states

theorem HonestRSPSchedule.tagEffect_eq_retainedProduct (d : HonestRSPSchedule r)
    (hCompiler : SourceTagCompilerCorrect f)
    (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (message : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (log : RSPAttemptLog) (hAttempts : log.attempts = d.attempts)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let keep := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hAttempts.le)
    let ψ := pathState (d.prover A) message 0 (2 * d.attempts) (d.sourcePaths A reports) (zeroState (d.prover A).n)
    let states := fun i => d.attemptState message reports i (zeroState d.attempt.n)
    (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re  :=
  d.tagEffect_eq_retainedProduct_of_effect M (d.tag.bellEffectCorrect M d.attempts hCompiler hBounds)
    message reports log hAttempts hKeep hb hn

theorem rspAttemptChecks_kept_size {C₀ depth K : ℕ} {log : RSPAttemptLog}
    (h : rspAttemptChecks C₀ depth K log = true) : K ≤ log.retained.length := by
  simp only [rspAttemptChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The fixed-tape honest acceptance is the retained product effect weighted
by the source counter predicate and the independent unretained Born masses. -/
theorem HonestRSPSchedule.fixedTape_retained_acceptance_of_effect (d : HonestRSPSchedule r)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length) :
    let A := M.toTM2ComputableAux
    let message := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode tape) (d.prover A) (2 * d.attempts + 1) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let replies := fun i => (rawAttemptReplies d a).getD i ([], [])
        let log := rspIndexedLog decode C₀ depth modes coins replies d.attempts
        if h : rspAttemptChecks C₀ depth modes.length log = true then
          have hKeep : r * r ≤ log.retained.length := hGrid.trans (rspAttemptChecks_kept_size h)
          let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies d.attempts
          let keep := rspTagChosenAttempts r log hKeep hb.1 hb.2
          let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
          (∏ i : Outside keep, bornWeight (states i.val)) *
            ∑ s : RSPTagVertex r → d.AttemptSpectator,
              (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re
        else 0 := by
  let A := M.toTM2ComputableAux
  let P := d.prover A
  let N := d.attempts
  let message := rspIndexedMessage S κ L bits C₀ depth modes tape
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let expr (a : Path P 0 (2 * N)) :=
    let raw := (pathTranscript P message 0 (2 * N) a).map Prod.snd
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
    if rspAttemptChecks C₀ depth modes.length log then
      (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log))
        (pathState P message 0 (2 * N) a (zeroState P.n))).re else 0
  dsimp only
  rw [d.fixedTape_tag_acceptance A S κ L bits C₀ depth modes decode tape hAttempts]
  change (∑ a, expr a) = _
  rw [← (d.sourcePaths A).sum_comp expr]
  apply Finset.sum_congr rfl
  intro a _
  let replies := fun i => (rawAttemptReplies d a).getD i ([], [])
  let log := rspIndexedLog decode C₀ depth modes coins replies N
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  let actual := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
    ((pathTranscript P message 0 (2 * N) (d.sourcePaths A a)).map Prod.snd)
  let ψ : QState (d.tag.width A) := pathState P message 0 (2 * N) (d.sourcePaths A a) (zeroState P.n)
  let eval (h : RSPAttemptLog) :=
    (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r h) (rspTagReplyAccepted r h)) ψ).re
  have hActual : actual = log := d.sourcePaths_log A S κ L bits C₀ depth modes decode tape message a
  let mass (h : rspAttemptChecks C₀ depth modes.length log = true) :=
    let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
    let keep := rspTagChosenAttempts r log (hGrid.trans (rspAttemptChecks_kept_size h)) hb.1 hb.2
    (∏ i : Outside keep, bornWeight (states i.val)) *
      ∑ s : RSPTagVertex r → d.AttemptSpectator,
        (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re
  change (if rspAttemptChecks C₀ depth modes.length actual then eval actual else 0) =
    if h : rspAttemptChecks C₀ depth modes.length log = true then mass h else 0
  rw [hActual]
  by_cases h : rspAttemptChecks C₀ depth modes.length log = true
  · rw [if_pos h, dif_pos h]
    have hKeep : r * r ≤ log.retained.length := hGrid.trans (rspAttemptChecks_kept_size h)
    have hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
    exact d.tagEffect_eq_retainedProduct_of_effect M hTag message a log rfl hKeep hb.1 hb.2
  · rw [if_neg h, dif_neg h]

theorem HonestRSPSchedule.fixedTape_retained_acceptance (d : HonestRSPSchedule r)
    (hCompiler : SourceTagCompilerCorrect f)
    (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length) :
    let A := M.toTM2ComputableAux
    let message := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode tape) (d.prover A) (2 * d.attempts + 1) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let replies := fun i => (rawAttemptReplies d a).getD i ([], [])
        let log := rspIndexedLog decode C₀ depth modes coins replies d.attempts
        if h : rspAttemptChecks C₀ depth modes.length log = true then
          have hKeep : r * r ≤ log.retained.length := hGrid.trans (rspAttemptChecks_kept_size h)
          let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies d.attempts
          let keep := rspTagChosenAttempts r log hKeep hb.1 hb.2
          let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
          (∏ i : Outside keep, bornWeight (states i.val)) *
            ∑ s : RSPTagVertex r → d.AttemptSpectator,
              (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re
        else 0  :=
  d.fixedTape_retained_acceptance_of_effect M (d.tag.bellEffectCorrect M d.attempts hCompiler hBounds)
    S κ L bits C₀ depth modes decode tape hAttempts hGrid

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeIdealTwirlKraus


set_option autoImplicit false
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix Kronecker

/-- The complete conjugation-aware fresh-answer measurement sums to the
identity on the retained data, flag, and arbitrary residual memory. -/
theorem sourceExtractionProjector_sum {M : Type*} [DecidableEq M] (axes : Fin 9 → Axis) :
    (∑ v : Qubits 9, sourceExtractionProjector axes v M) = 1 := by
  have hBase := sourceBankState_sum axes
  have hStar : (∑ v : Qubits 9, (sourceBankState axes v).map star) = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.map_apply, ← star_sum]
    have h := congrArg (fun X : Matrix (Qubits 9) (Qubits 9) ℂ => star (X x y)) hBase
    simpa [Matrix.sum_apply, Matrix.one_apply] using h
  have hSum (b : Bool) (A : Qubits 9 → Matrix (Qubits 9) (Qubits 9) ℂ) :
      (∑ v, A v ⊗ₖ flagProjector M b) = (∑ v, A v) ⊗ₖ flagProjector M b := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have hFlags : flagProjector M false + flagProjector M true = 1 := by
    ext ⟨b, x⟩ ⟨c, y⟩
    by_cases h : (b, x) = (c, y)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b <;> simp [flagProjector]
    · simp [flagProjector, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  unfold sourceExtractionProjector
  rw [Finset.sum_add_distrib, hSum, hSum, hBase, hStar, ← Matrix.kronecker_add, hFlags, Matrix.one_kronecker_one]

/-- The nineteen uniform private bits of the native ideal twirl choose
eighteen data Paulis and one separate flag phase. -/
abbrev IdealTwirlCoins := Bool × Qubits 18

def nativeIdealTwirlWord (n : ℕ) (r : IdealTwirlCoins) : Layered (regularTagWidth n) :=
  nativeTwirlPrefixWord n 18 r.2 ++ (if r.1 then bitPhaseWord (retainedFlagWire n) else [])

theorem nativeIdealTwirlWord_average {n : ℕ} (ρ : RetainedDensity n) :
    ((1 / 2 : ℝ)^19) • ∑ r : IdealTwirlCoins, nativeWordChannel (nativeIdealTwirlWord n r) ρ =
      nativeDephaseTwirl ρ := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, show (19 : ℕ) = 18 + 1 by decide, pow_succ', ← smul_smul]
  simp only [nativeIdealTwirlWord, nativeWordChannel_append, LinearMap.comp_apply, Bool.false_eq_true, if_true,
    if_false, nativeWordChannel_nil, LinearMap.id_apply, ← map_sum]
  rw [smul_add, ← map_smul, nativeTwirlPrefix_average]
  unfold nativeDephaseTwirl fairNativeWord
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, add_comm]

/-- The Kraus matrix of a literal native word on data, flag and the same
arbitrary memory basis used by the real preparation operators. -/
noncomputable def retainedWordOperator {n : ℕ} (c : Layered (regularTagWidth n)) :
    Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
  ((nativeCircuitLinear c).toMatrix').submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm

theorem retainedWordOperator_unitary {n : ℕ} (c : Layered (regularTagWidth n)) :
    (retainedWordOperator c)ᴴ * retainedWordOperator c = 1 := by
  let U := (nativeCircuitLinear c).toMatrix'
  have h : Uᴴ * U = 1 := (⟨[], c, []⟩ : RoundStep (regularTagWidth n)).responseMatrix_unitary []
  unfold retainedWordOperator
  change (U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm)ᴴ *
    U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem retainedWordOperator_conjugation {n : ℕ} (c : Layered (regularTagWidth n)) (ρ : RetainedDensity n) :
    retainedWordOperator c * retainedLayoutMatrix ρ * (retainedWordOperator c)ᴴ =
      retainedLayoutMatrix (nativeWordChannel c ρ) := by
  let U := (nativeCircuitLinear c).toMatrix'
  change U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm *
      ρ.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm *
      (U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm)ᴴ =
        (U * ρ * Uᴴ).submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem retainedLayoutMatrix_sum {n : ℕ} {I : Type*} [Fintype I] (ρ : I → RetainedDensity n) :
    retainedLayoutMatrix (∑ i, ρ i) = ∑ i, retainedLayoutMatrix (ρ i) := by
  ext x y
  simp only [retainedLayoutMatrix, Matrix.submatrix_apply, Matrix.sum_apply]

/-- The native twirl mixture on the physical retained layout coincides with
the same fixed reference channel operation used in the ideal formula. -/
theorem retainedIdealTwirlWord_average {n : ℕ} (ρ : RetainedDensity n) :
    ((1 / 2 : ℝ)^19) • ∑ r : IdealTwirlCoins,
      retainedWordOperator (nativeIdealTwirlWord n r) * retainedLayoutMatrix ρ *
        (retainedWordOperator (nativeIdealTwirlWord n r))ᴴ =
      dephaseDepolarizedSource (retainedLayoutMatrix ρ) := by
  simp only [retainedWordOperator_conjugation, ← retainedLayoutMatrix_sum]
  have hScalar (c : ℝ) (X : RetainedDensity n) :
      c • retainedLayoutMatrix X = retainedLayoutMatrix (c • X) := rfl
  rw [hScalar, nativeIdealTwirlWord_average]
  exact nativeDephaseTwirl_eq_ideal ρ

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestAttemptPreparation


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open BoundedStackExecution Turing HonestSourceEval
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (B : TM2ComputableAux Bool Bool) [∀ k, Fintype (B.tm.Γ k)]
variable {r : ℕ}

/-- When the original tape chooses preparation, the local honest state is
the physical first response with a deterministic zero second report. -/
theorem sourceAttempt_preparation_state (tag : TagRoundBounds r) (N : ℕ)
    (source : RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B) (hData : N * tag.stride ≤ tag.pipeline.data)
    (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (i : Fin N) (axes : Fin 9 → Axis)
    (hReq : rspIndexedRequest C₀ depth modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i.val = .prepare axes) :
    let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
    let msg := rspIndexedMessage S κ L bits C₀ depth modes tape
    let packet := rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape)
    ∀ a : Fin N → d.AttemptOutcome,
      d.attemptState msg a i (zeroState d.attempt.n) =
        if (a i).2 = (fun _ => false) then afterFirstReport B source capacity packet (a i).1 else 0 := by
  let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
  let msg := rspIndexedMessage S κ L bits C₀ depth modes tape
  let packet := rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape)
  change ∀ a : Fin N → d.AttemptOutcome,
    d.attemptState msg a i (zeroState d.attempt.n) =
      if (a i).2 = (fun _ => false) then afterFirstReport B source capacity packet (a i).1 else 0
  intro a
  have hEven : msg (2 * i.val) = packet := by
    have hMod : (2 * i.val) % 2 = 0 := by omega
    have hDiv : (2 * i.val) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, hReq, if_true, packet]
  have hOdd : msg (2 * i.val + 1) = [] := by
    have hMod : (2 * i.val + 1) % 2 = 1 := by omega
    have hDiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, hReq, one_ne_zero, if_false, RSPAttemptRequest.secondMessage]
  change d.attemptState msg a i (zeroState d.attempt.n) = _
  unfold HonestRSPSchedule.attemptState
  rw [hEven, hOdd]
  exact (attachedSecond_empty B source capacity hK packet (a i).1).2 (a i).2

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestTagConditioning


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {r : ℕ} (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

abbrev HonestRSPSchedule.AttemptDraw (S : QFHEScheme) (κ L : ℕ) :=
  RSPAttemptCipherCoins S κ L × d.AttemptOutcome

def HonestRSPSchedule.attemptDrawTape
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) : Str :=
  List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup, fun i => (a i).1))

def HonestRSPSchedule.attemptDrawCoins
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) :
    ℕ → RSPAttemptCoins S κ L bits :=
  fun i => rspAttemptCoinsAt S κ L bits i (d.attemptDrawTape (L := L) setup a)

def HonestRSPSchedule.attemptDrawReplies (a : Fin d.attempts → d.AttemptDraw S κ L) : ℕ → Str × Str :=
  fun i => (rawAttemptReplies d (fun j => (a j).2)).getD i ([], [])

theorem HonestRSPSchedule.attemptDrawCoins_at
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (i : Fin d.attempts) :
    d.attemptDrawCoins (L := L) setup a i.val = rspAttemptCoinsFromSections (setup i) (a i).1 := by
  let e := rspCoinTapeSections S κ L bits d.attempts
  let fields := (setup, fun i => (a i).1)
  have h := rspCoinTapeSections_parse S κ L bits d.attempts (e.symm fields) i
  change rspAttemptCoinsFromSections ((e (e.symm fields)).1 i) ((e (e.symm fields)).2 i) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem HonestRSPSchedule.attemptDrawReplies_at (a : Fin d.attempts → d.AttemptDraw S κ L) (i : Fin d.attempts) :
    d.attemptDrawReplies a i.val = (List.ofFn (a i).2.1, List.ofFn (a i).2.2) :=
  rawAttemptReplies_get d (fun j => (a j).2) i

def HonestRSPSchedule.attemptSetupChoice (C₀ depth K : ℕ) (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (i : ℕ) : Bool :=
  if hi : i < d.attempts then rspChoosePreparation C₀ K depth (setup ⟨i, hi⟩).1.1.1 else false

theorem HonestRSPSchedule.attemptDrawChoice_at (C₀ depth K : ℕ)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (i : Fin d.attempts) :
    rspIndexedChoice C₀ K depth (d.attemptDrawCoins (L := L) setup a) i.val =
      d.attemptSetupChoice C₀ depth K setup i.val := by
  unfold rspIndexedChoice HonestRSPSchedule.attemptSetupChoice
  rw [d.attemptDrawCoins_at setup a i, dif_pos i.isLt]
  rfl

/-- A fixed setup fixes every retained address. This remains true when all
cryptographic tapes and physical reports are resampled. -/
theorem HonestRSPSchedule.attemptDrawKeptIndices_eq (C₀ depth K : ℕ)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) :
    rspKeptIndices (rspIndexedChoice C₀ K depth (d.attemptDrawCoins (L := L) setup a)) K d.attempts =
      rspKeptIndices (d.attemptSetupChoice C₀ depth K setup) K d.attempts := by
  apply rspKeptIndices_congr
  intro i hi
  exact d.attemptDrawChoice_at C₀ depth K setup a ⟨i, hi⟩

/-- The actual source query depends on the fixed setup and its earlier
retention decisions alone. -/
theorem HonestRSPSchedule.attemptDrawRequest_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (a b : Fin d.attempts → d.AttemptDraw S κ L) (i : Fin d.attempts) :
    rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup a) i.val =
      rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup b) i.val := by
  let choose := rspIndexedChoice C₀ modes.length depth (d.attemptDrawCoins (L := L) setup a)
  let other := rspIndexedChoice C₀ modes.length depth (d.attemptDrawCoins (L := L) setup b)
  have hChoice (j : ℕ) (hj : j < i.val) : choose j = other j :=
    (d.attemptDrawChoice_at C₀ depth modes.length setup a ⟨j, hj.trans i.isLt⟩).trans
      (d.attemptDrawChoice_at C₀ depth modes.length setup b ⟨j, hj.trans i.isLt⟩).symm
  have hCount : rspKeptIndices choose modes.length i.val = rspKeptIndices other modes.length i.val :=
    rspKeptIndices_congr choose other modes.length i.val hChoice
  change rspAttemptRequestAtCount C₀ depth modes (rspKeptIndices choose modes.length i.val).length
    (d.attemptDrawCoins (L := L) setup a i.val) =
      rspAttemptRequestAtCount C₀ depth modes (rspKeptIndices other modes.length i.val).length
        (d.attemptDrawCoins (L := L) setup b i.val)
  rw [hCount, d.attemptDrawCoins_at setup a i, d.attemptDrawCoins_at setup b i]
  rfl

def HonestRSPSchedule.attemptDrawState (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (i : Fin d.attempts) : QState d.attempt.n :=
  d.attemptState (rspIndexedMessage S κ L bits C₀ depth modes (d.attemptDrawTape (L := L) setup a))
    (fun j => (a j).2) i (zeroState d.attempt.n)

/-- The actual attempt state uses only that attempt's chosen cryptographic
coins and report. Other kept or test outcomes may be varied arbitrarily. -/
theorem HonestRSPSchedule.attemptDrawState_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (a b : Fin d.attempts → d.AttemptDraw S κ L) (i : Fin d.attempts) (h : a i = b i) :
    d.attemptDrawState (L := L) C₀ depth modes setup a i = d.attemptDrawState (L := L) C₀ depth modes setup b i := by
  let req := rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup a) i.val
  let other := rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup b) i.val
  have hReq : req = other := d.attemptDrawRequest_eq C₀ depth modes setup a b i
  have hCoins : d.attemptDrawCoins (L := L) setup a i.val = d.attemptDrawCoins (L := L) setup b i.val := by
    rw [d.attemptDrawCoins_at setup a i, d.attemptDrawCoins_at setup b i, h]
  let msg (x : Fin d.attempts → d.AttemptDraw S κ L) :=
    rspIndexedMessage S κ L bits C₀ depth modes (d.attemptDrawTape (L := L) setup x)
  have hEven (x : Fin d.attempts → d.AttemptDraw S κ L) : msg x (2 * i.val) =
      rspAttemptFirstPacket (rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup x) i.val)
        (d.attemptDrawCoins (L := L) setup x i.val) := by
    have hMod : (2 * i.val) % 2 = 0 := by omega
    have hDiv : (2 * i.val) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, if_true]
    rfl
  have hOdd (x : Fin d.attempts → d.AttemptDraw S κ L) : msg x (2 * i.val + 1) =
      (rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup x) i.val).secondMessage := by
    have hMod : (2 * i.val + 1) % 2 = 1 := by omega
    have hDiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, one_ne_zero, if_false]
    rfl
  change d.attemptState (msg a) (fun j => (a j).2) i (zeroState d.attempt.n) =
    d.attemptState (msg b) (fun j => (b j).2) i (zeroState d.attempt.n)
  unfold HonestRSPSchedule.attemptState
  rw [hEven, hEven, hOdd, hOdd, show rspIndexedRequest C₀ depth modes
    (d.attemptDrawCoins (L := L) setup a) i.val = _ from hReq, hCoins]
  exact congrArg (fun x : d.AttemptDraw S κ L => response (some (d.localStep 1)) other.secondMessage
    (response (some (d.localStep 0)) (rspAttemptFirstPacket other (d.attemptDrawCoins (L := L) setup b i.val))
      (zeroState d.attempt.n) x.2.1) x.2.2) h

def HonestRSPSchedule.attemptDrawLog (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) : RSPAttemptLog :=
  rspIndexedLog decode C₀ depth modes (d.attemptDrawCoins (L := L) setup a) (d.attemptDrawReplies a) d.attempts

theorem HonestRSPSchedule.attemptDrawLog_retained_length (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) :
    (d.attemptDrawLog (L := L) C₀ depth modes decode setup a).retained.length =
      (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length := by
  simp only [HonestRSPSchedule.attemptDrawLog, rspIndexedLog, List.length_reverse, List.length_map]
  exact congrArg List.length (d.attemptDrawKeptIndices_eq C₀ depth modes.length setup a)

section Retained

variable [NeZero r]

/-- The public order of kept banks after fixing the independent setup fields. -/
def HonestRSPSchedule.setupKept (C₀ depth K : ℕ) (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth K setup) K d.attempts).length) :
    RSPTagVertex r ↪ Fin d.attempts where
  toFun v :=
    let i := rspTagVertexOrder r v
    let choice := d.attemptSetupChoice C₀ depth K setup
    let rows := rspKeptIndices choice K d.attempts
    have hi := i.isLt.trans_le hKeep
    ⟨rows[i.val]'hi, (rspKeptIndices_rank choice K d.attempts i.val hi).1⟩
  inj' v w h := by
    let i := rspTagVertexOrder r v
    let j := rspTagVertexOrder r w
    let choice := d.attemptSetupChoice C₀ depth K setup
    let rows := rspKeptIndices choice K d.attempts
    have hi := i.isLt.trans_le hKeep
    have hj := j.isLt.trans_le hKeep
    have he : rows[i.val]'hi = rows[j.val]'hj := congrArg Fin.val h
    have hn : rows.Nodup := ((List.nodup_range).filter choice).take
    have hFin := (List.nodup_iff_injective_get.mp hn) (show rows.get ⟨i.val, hi⟩ = rows.get ⟨j.val, hj⟩ from he)
    have hVals := congrArg (fun u : Fin rows.length => u.val) hFin
    exact (rspTagVertexOrder r).injective (Fin.ext hVals)

theorem HonestRSPSchedule.setupKept_isPrep (C₀ depth K : ℕ) (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth K setup) K d.attempts).length)
    (v : RSPTagVertex r) :
    d.attemptSetupChoice C₀ depth K setup (d.setupKept C₀ depth K setup hKeep v).val = true :=
  (rspKeptIndices_rank _ _ _ (rspTagVertexOrder r v).val ((rspTagVertexOrder r v).isLt.trans_le hKeep)).2.1

theorem HonestRSPSchedule.attemptDrawTagChosen_eq_setup (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    let log := d.attemptDrawLog (L := L) C₀ depth modes decode setup a
    let hl := rspIndexedLog_retained_banks C₀ depth modes decode (d.attemptDrawCoins (L := L) setup a)
      (d.attemptDrawReplies a) d.attempts
    let hLen := d.attemptDrawLog_retained_length C₀ depth modes decode setup a
    rspTagChosenAttempts r log (hLen.symm ▸ hKeep) hl.1 hl.2 = d.setupKept C₀ depth modes.length setup hKeep := by
  let log := d.attemptDrawLog (L := L) C₀ depth modes decode setup a
  have hLen := d.attemptDrawLog_retained_length C₀ depth modes decode setup a
  have hLog : r * r ≤ log.retained.length := hLen.symm ▸ hKeep
  dsimp only
  apply Function.Embedding.ext
  intro v
  apply Fin.ext
  let i := rspTagVertexOrder r v
  let rows := rspKeptIndices (rspIndexedChoice C₀ modes.length depth (d.attemptDrawCoins (L := L) setup a)) modes.length d.attempts
  let fixed := rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts
  have hi : i.val < rows.length := i.isLt.trans_le
    (by simpa only [log, HonestRSPSchedule.attemptDrawLog, rspIndexedLog, List.length_reverse, List.length_map] using hLog)
  have hj : i.val < fixed.length := i.isLt.trans_le hKeep
  change (keptAtTagVertex r log hLog v).attempt = fixed[i.val]'hj
  have hRow := congrArg RSPRetainedPreparation.attempt (rspIndexedLog_keptRow C₀ depth modes decode
    (d.attemptDrawCoins (L := L) setup a) (d.attemptDrawReplies a) d.attempts hLog v).2
  change (keptAtTagVertex r log hLog v).attempt = rows[i.val]'hi at hRow
  rw [hRow]
  have hRows : rows = fixed := d.attemptDrawKeptIndices_eq C₀ depth modes.length setup a
  let x : {l : List ℕ // i.val < l.length} := ⟨rows, hi⟩
  let y : {l : List ℕ // i.val < l.length} := ⟨fixed, hj⟩
  exact congrArg (fun t : {l : List ℕ // i.val < l.length} => t.val[i.val]'t.2) (show x = y from Subtype.ext hRows)

/-- The basis pattern at a retained vertex is determined by the chronological
rank and the two preparation fields of its setup block. -/
def HonestRSPSchedule.setupKeptAxes (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (v : RSPTagVertex r) : Fin 9 → Axis :=
  let p := setup (d.setupKept C₀ depth modes.length setup hKeep v)
  rspPreparationAxes (modes.getD (rspTagVertexOrder r v).val .computational)
    (bitsEquivFin 2 p.2) (sampleRSPTagAxes bits p.1.2)

/-- The replayed kept row is the preparation request determined by setup and
the exact native decrypted first response of that attempt. -/
theorem HonestRSPSchedule.attemptDrawKeptRow_eq_setup (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (v : RSPTagVertex r) :
    let log := d.attemptDrawLog C₀ depth modes decode setup a
    let hLen := d.attemptDrawLog_retained_length C₀ depth modes decode setup a
    let attempt := d.setupKept C₀ depth modes.length setup hKeep v
    let axes := d.setupKeptAxes C₀ depth modes setup hKeep v
    let seed : RSPAttemptCoins S κ L bits := rspAttemptCoinsFromSections (setup attempt) (a attempt).1
    let lab := rspAttemptDecode decode (.prepare axes) seed (List.ofFn (a attempt).2.1)
    rspIndexedRequest C₀ depth modes (d.attemptDrawCoins setup a) attempt.val = .prepare axes ∧
      keptAtTagVertex r log (hLen.symm ▸ hKeep) v = ⟨attempt.val, axes, fun j => lab.getD j.val false⟩ := by
  let log := d.attemptDrawLog C₀ depth modes decode setup a
  let coins := d.attemptDrawCoins setup a
  let replies := d.attemptDrawReplies a
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let axes := d.setupKeptAxes C₀ depth modes setup hKeep v
  have hKeepLog : r * r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup a).symm ▸ hKeep
  have hRow := rspIndexedLog_keptRow C₀ depth modes decode coins replies d.attempts hKeepLog v
  dsimp only at hRow
  have hChoose := d.attemptDrawTagChosen_eq_setup C₀ depth modes decode setup a hKeep
  dsimp only at hChoose
  have hVal : (keptAtTagVertex r log hKeepLog v).attempt = (keep v).val :=
    congrArg (fun e : RSPTagVertex r ↪ Fin d.attempts => (e v).val) hChoose
  have hLeft := hRow.1
  have hRight := hRow.2
  have hAttempt := (congrArg RSPRetainedPreparation.attempt hRight).symm.trans hVal
  dsimp only at hAttempt
  simp only [hAttempt] at hLeft hRight
  rw [show coins (keep v).val = _ from d.attemptDrawCoins_at setup a (keep v)] at hLeft hRight
  rw [show replies (keep v).val = _ from d.attemptDrawReplies_at a (keep v)] at hRight
  exact ⟨hLeft, hRight⟩

end Retained

/-- With setup held fixed, the checks depend only on actual test draws. -/
theorem HonestRSPSchedule.attemptDrawChecks_congr (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (a b : Fin d.attempts → d.AttemptDraw S κ L)
    (hTests : ∀ i : Fin d.attempts, d.attemptSetupChoice C₀ depth modes.length setup i.val = false → a i = b i)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) :
    rspAttemptChecks C₀ depth modes.length (d.attemptDrawLog (L := L) C₀ depth modes decode setup a) =
      rspAttemptChecks C₀ depth modes.length (d.attemptDrawLog (L := L) C₀ depth modes decode setup b) := by
  refine rspIndexedChecks_eq_of_tests C₀ depth modes decode
    (d.attemptDrawCoins (L := L) setup a) (d.attemptDrawCoins (L := L) setup b)
    (d.attemptDrawReplies a) (d.attemptDrawReplies b) d.attempts ?_ ?_ hCal
  · intro i hi
    exact (d.attemptDrawChoice_at (L := L) C₀ depth modes.length setup a ⟨i, hi⟩).trans
      (d.attemptDrawChoice_at (L := L) C₀ depth modes.length setup b ⟨i, hi⟩).symm
  · intro i hi h
    let j : Fin d.attempts := ⟨i, hi⟩
    have hCoin := (d.attemptDrawChoice_at (L := L) C₀ depth modes.length setup a j).symm.trans h
    have hDraw := hTests j hCoin
    refine ⟨?_, ?_⟩
    · exact (d.attemptDrawCoins_at (L := L) setup a j).trans
        ((congrArg (fun x : d.AttemptDraw S κ L => rspAttemptCoinsFromSections (setup j) x.1) hDraw).trans
          (d.attemptDrawCoins_at (L := L) setup b j).symm)
    · exact (d.attemptDrawReplies_at a j).trans
        ((congrArg (fun x : d.AttemptDraw S κ L => (List.ofFn x.2.1, List.ofFn x.2.2)) hDraw).trans
          (d.attemptDrawReplies_at b j).symm)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeIdealSourceKraus


set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 40000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker ComplexOrder

/-- The outcome-forgotten response to the fixed reference question, on the
same tagged data and memory register as the real source. -/
noncomputable def retainedReferenceChannel {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (reference : Question 9) :
    Superop (Qubits n) (RetainedBasis n) :=
  krausApply (retainedRecordOperator S κ L first B anchor reference)

theorem retainedReferenceChannel_isChannel {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (reference : Question 9) :
    IsChannel (retainedReferenceChannel S κ L first B anchor reference) := by
  let K := retainedRecordOperator S κ L first B anchor reference
  let e := (Fintype.equivFin (SourceRecord S κ L first)).symm
  refine ⟨Fintype.card (SourceRecord S κ L first), K ∘ e, ?_, ?_⟩
  · change (∑ r, ((K ∘ e) r)ᴴ * (K ∘ e) r) = 1
    rw [show (∑ r, ((K ∘ e) r)ᴴ * (K ∘ e) r) = ∑ r, (K r)ᴴ * K r from
      Equiv.sum_comp e (fun r => (K r)ᴴ * K r)]
    exact retainedRecordOperator_krausFamily S κ L first B anchor reference
  · intro ρ
    exact (Equiv.sum_comp e (fun r => K r * ρ * (K r)ᴴ)).symm

/-- The hidden orientation and residual memory are produced by a fixed
physical instrument before any fresh preparation labels are supplied. -/
theorem retainedReferenceChannel_memoryInstrument {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (reference : Question 9) :
    let Φ := retainedReferenceChannel S κ L first B anchor reference
    (∀ b : Bool, ∃ (m : ℕ) (K : (Qubits 9 × Fin m) → Matrix (Bool × RetainedMemory n) (Qubits n) ℂ),
      ∀ ρ, sourceMemorySector (Φ ρ) b = krausApply K ρ) ∧
    (∀ ρ, (sourceMemorySector (Φ ρ) false + sourceMemorySector (Φ ρ) true).trace = ρ.trace) := by
  let Φ := retainedReferenceChannel S κ L first B anchor reference
  have hΦ : IsChannel Φ := retainedReferenceChannel_isChannel S κ L first B anchor reference
  exact ⟨sourceMemorySector_kraus_of_channel Φ hΦ, sourceMemorySector_channel_trace Φ hΦ⟩

private noncomputable def cvqcPrivate10_twirlAmplitude : ℂ := ↑(Real.sqrt ((1 / 2 : ℝ)^19))

private theorem cvqcPrivate10_twirlAmplitude_gram : star cvqcPrivate10_twirlAmplitude * cvqcPrivate10_twirlAmplitude = ((1 / 2 : ℝ)^19 : ℝ) := by
  unfold cvqcPrivate10_twirlAmplitude
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity)]

private theorem cvqcPrivate10_twirlAmplitude_coin_weight : (Fintype.card IdealTwirlCoins : ℂ) *
    (star cvqcPrivate10_twirlAmplitude * cvqcPrivate10_twirlAmplitude) = 1 := by
  have h : Fintype.card IdealTwirlCoins = 2^19 := by
    change Fintype.card (Bool × (Fin 18 → Bool)) = _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  rw [cvqcPrivate10_twirlAmplitude_gram, h]
  norm_num

/-- The ideal answer's Kraus matrix implements the independently randomized
native twirl followed by the actual conjugation-aware answer projector. -/
noncomputable def nativeIdealBranchOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (p : IdealTwirlCoins × SourceRecord S κ L first) :
    Matrix (RetainedBasis n) (Qubits n) ℂ :=
  projectedTwirlOperator cvqcPrivate10_twirlAmplitude (fun b => sourceExtractionProjector axes b (RetainedMemory n))
    (fun coins => retainedWordOperator (nativeIdealTwirlWord n coins))
    (retainedRecordOperator S κ L first B anchor reference) v p

noncomputable def nativeIdealSourceBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) : Superop (Qubits n) (RetainedBasis n) :=
  krausApply (nativeIdealBranchOperator S κ L first B anchor axes reference v)

/-- The independent twirl and complete retained measurement give a
trace-preserving Kraus instrument for arbitrary input operators. -/
theorem nativeIdealBranchOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9) :
    IsKrausFamily (fun p : Qubits 9 × (IdealTwirlCoins × SourceRecord S κ L first) =>
      nativeIdealBranchOperator S κ L first B anchor axes reference p.1 p.2) := by
  let P (b : Qubits 9) : Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
    sourceExtractionProjector axes b (RetainedMemory n)
  let U (coins : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n coins)
  let K := retainedRecordOperator S κ L first B anchor reference
  have hP (b : Qubits 9) : (P b)ᴴ = P b := sourceExtractionProjector_hermitian axes b (RetainedMemory n)
  have hP₂ (b : Qubits 9) : P b * P b = P b := sourceExtractionProjector_idempotent axes b (RetainedMemory n)
  have hSum : ∑ b, P b = 1 := sourceExtractionProjector_sum axes
  have hU (coins : IdealTwirlCoins) : (U coins)ᴴ * U coins = 1 := retainedWordOperator_unitary _
  have hK : IsKrausFamily K := retainedRecordOperator_krausFamily S κ L first B anchor reference
  change IsKrausFamily (fun p : Qubits 9 × (IdealTwirlCoins × SourceRecord S κ L first) =>
    projectedTwirlOperator cvqcPrivate10_twirlAmplitude P U K p.1 p.2)
  exact projectedTwirlOperator_krausFamily cvqcPrivate10_twirlAmplitude P U K hP hP₂ hSum hU hK cvqcPrivate10_twirlAmplitude_coin_weight

private theorem cvqcPrivate10_retainedLayoutMatrix_inverse {n : ℕ} (X : Matrix (RetainedBasis n) (RetainedBasis n) ℂ) :
    retainedLayoutMatrix (X.submatrix (retainedLayoutBasis n) (retainedLayoutBasis n)) = X := by
  ext x y
  let e := retainedLayoutBasis n
  change X (e (e.symm x)) (e (e.symm y)) = X x y
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- The ideal branch superoperator is exactly the reference first response,
the physical Pauli twirl and flag dephasing, and the output label projector. -/
theorem nativeIdealSourceBranch_projector {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    nativeIdealSourceBranch S κ L first B anchor axes reference v ρ =
      P * dephaseDepolarizedSource (retainedReferenceChannel S κ L first B anchor reference ρ) * P := by
  let P (b : Qubits 9) := sourceExtractionProjector axes b (RetainedMemory n)
  let R := retainedRecordOperator S κ L first B anchor reference
  let U (coins : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n coins)
  let X := retainedReferenceChannel S κ L first B anchor reference ρ
  have hAvg := retainedIdealTwirlWord_average (X.submatrix (retainedLayoutBasis n) (retainedLayoutBasis n))
  rw [cvqcPrivate10_retainedLayoutMatrix_inverse] at hAvg
  change (1 / 2 : ℝ)^19 • (∑ coins, U coins * X * (U coins)ᴴ) = dephaseDepolarizedSource X at hAvg
  have hK := projectedTwirlOperator_apply cvqcPrivate10_twirlAmplitude P U R
    (fun b => sourceExtractionProjector_hermitian axes b _) v ρ
  change krausApply (projectedTwirlOperator cvqcPrivate10_twirlAmplitude P U R v) ρ = P v * dephaseDepolarizedSource X * P v
  rw [hK, cvqcPrivate10_twirlAmplitude_gram]
  change P v * ((1 / 2 : ℝ)^19 • (∑ coins, U coins * X * (U coins)ᴴ)) * P v = _
  rw [hAvg]

private theorem cvqcPrivate10_fixedRecordTwirl_apply {A B V C R : Type*} [Fintype A] [Fintype B] [Fintype C]
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (v : V) (r : R) (ρ : Matrix A A ℂ) :
    (∑ j, projectedTwirlOperator c P U K v (j,r) * ρ *
      (projectedTwirlOperator c P U K v (j,r))ᴴ) =
      P v * ((star c * c) • ∑ j, U j * (K r * ρ * (K r)ᴴ) * (U j)ᴴ) * P v := by
  have hOne (j : C) : projectedTwirlOperator c P U K v (j,r) * ρ *
      (projectedTwirlOperator c P U K v (j,r))ᴴ =
      (star c * c) • (P v * (U j * (K r * ρ * (K r)ᴴ) * (U j)ᴴ) * P v) := by
    simp only [projectedTwirlOperator, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  simp only [hOne, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

/-- Averaging the independent native twirl keeps this exact encrypted
reference packet and its full raw first response. -/
theorem nativeIdealSourceBranch_fixedRecord_projector {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    let R := retainedRecordOperator S κ L first B anchor reference r
    (∑ c : IdealTwirlCoins, let K := nativeIdealBranchOperator S κ L first B anchor axes reference v (c,r)
      K * ρ * Kᴴ) = P * dephaseDepolarizedSource (R * ρ * Rᴴ) * P := by
  intro P R
  let U (coins : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n coins)
  let X := R * ρ * Rᴴ
  have hAvg := retainedIdealTwirlWord_average (X.submatrix (retainedLayoutBasis n) (retainedLayoutBasis n))
  rw [cvqcPrivate10_retainedLayoutMatrix_inverse] at hAvg
  change (1 / 2 : ℝ)^19 • (∑ coins, U coins * X * (U coins)ᴴ) = dephaseDepolarizedSource X at hAvg
  have hK := cvqcPrivate10_fixedRecordTwirl_apply cvqcPrivate10_twirlAmplitude
    (fun v => sourceExtractionProjector axes v (RetainedMemory n)) U
    (retainedRecordOperator S κ L first B anchor reference)
    (fun u => sourceExtractionProjector_hermitian axes u _) v r ρ
  rw [cvqcPrivate10_twirlAmplitude_gram] at hK
  change (∑ c : IdealTwirlCoins, let K := nativeIdealBranchOperator S κ L first B anchor axes reference v (c,r)
    K * ρ * Kᴴ) = P * ((1 / 2 : ℝ)^19 • (∑ c, U c * X * (U c)ᴴ)) * P at hK
  rw [← hAvg]
  exact hK

private theorem cvqcPrivate10_nativeIdealSourceProjector_memory {n : ℕ} (axes : Fin 9 → Axis)
    (v : Qubits 9) (X : Matrix (RetainedBasis n) (RetainedBasis n) ℂ) :
    let P := sourceExtractionProjector axes v (RetainedMemory n)
    P * dephaseDepolarizedSource X * P = (1 / 512 : ℂ) •
      (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
        (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) := by
  intro P
  let A := sourceBankState axes v
  let B := A.map star
  have hA : A * A = A := by simp only [A, sourceBankState_mul, if_true]
  have hB : B * B = B := by
    dsimp only [B, A]
    simp only [sourceBankState_conj, sourceBankState_mul, if_true]
  have hFactor : dephaseDepolarizedSource X = (1 / (Fintype.card (Qubits 9) : ℂ)) •
      ((1 : Matrix (Qubits 9) (Qubits 9) ℂ) ⊗ₖ (sourceMemorySector X false + sourceMemorySector X true)) := by
    simp only [dephaseDepolarizedSource, sourceMemorySector, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← smul_add, Matrix.kronecker_add]
  change sourceExtractionProjector axes v (RetainedMemory n) * dephaseDepolarizedSource X *
    sourceExtractionProjector axes v (RetainedMemory n) = _
  rw [hFactor]
  have h := idealSource_label_branch X A B hA hB
  dsimp only at h
  have hCard : Fintype.card (Qubits 9) = 512 := by
    change Fintype.card (Fin 9 → Bool) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  rw [hCard] at h ⊢
  exact h

/-- The two copied flag sectors split at one fixed original first response.
The memory state in each sector is independent of all nine new labels. -/
theorem nativeIdealSourceBranch_fixedRecord_memory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let R := retainedRecordOperator S κ L first B anchor reference r
    let X := R * ρ * Rᴴ
    (∑ c : IdealTwirlCoins, let K := nativeIdealBranchOperator S κ L first B anchor axes reference v (c,r)
      K * ρ * Kᴴ) = (1 / 512 : ℂ) •
      (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
        (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) :=
  (nativeIdealSourceBranch_fixedRecord_projector S κ L first B anchor axes reference v r ρ).trans
    (cvqcPrivate10_nativeIdealSourceProjector_memory axes v _)

/-- At a pristine site the freshly supplied data and answer have the uniform
label law, and the two residual memory maps depend only on the fixed reference. -/
theorem nativeIdealSourceBranch_memory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let X := retainedReferenceChannel S κ L first B anchor reference ρ
    nativeIdealSourceBranch S κ L first B anchor axes reference v ρ = (1 / 512 : ℂ) •
      (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
        (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) := by
  dsimp only
  rw [nativeIdealSourceBranch_projector]
  exact cvqcPrivate10_nativeIdealSourceProjector_memory axes v _

/-- The native ideal branch operator reproduces the physically measured fresh
answer, including its probability and the original retained residual. -/
theorem nativeIdealSourceBranch_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (v : Qubits 9) :
    let ψ := runLayered prep (zeroState n)
    nativeIdealSourceBranch S κ L first B anchor axes reference v (Matrix.vecMulVec ψ (star ψ)) =
      measureRetainedLabel n axes (nativeDephaseTwirl
        (physicalRetainedSourceDensity S κ L first B prep anchor reference)) v := by
  dsimp only
  rw [nativeIdealSourceBranch_projector, measureRetainedLabel_ideal_branch]
  · congr 3
    simp only [retainedReferenceChannel, krausApply, physicalRetainedSourceDensity, retainedLayoutMatrix_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, retainedRecordOperator_mulVec]
    ext x y
    rfl
  · exact physicalRetainedSourceDensity_clean S κ L first B prep anchor reference

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestSelectedBranches


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Classical

noncomputable section

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L : ℕ}

abbrev HonestRSPSchedule.SelectedBranches (S : QFHEScheme) (κ L : ℕ) :=
  (RSPTagVertex r → d.AttemptDraw S κ L) × (RSPTagVertex r → d.AttemptSpectator)

abbrev HonestRSPSchedule.SelectedBranchValid (a : d.SelectedBranches S κ L) : Prop :=
  ∀ v, (a.1 v).2.2 = fun _ => false

/-- Identify kept draws with their two literal preparation fields, first
reply and spectator assignment. The reserved second reply has a unique
nonzero contribution, namely the all-zero report. -/
def HonestRSPSchedule.selectedBranchEquiv (ref : Fin 11 ↪ Fin d.attempt.n)
    (hRef : d.reference = nineReference ref) :
    {a : d.SelectedBranches S κ L // d.SelectedBranchValid a} ≃
      (Fin (r * r) → PreparationBranchAtLength S κ L (d.localStep 0) ref (Question.frameWidth 9)) := by
  let vertex := rspTagVertexOrder r
  let spec : d.AttemptSpectator ≃ Qubits 2 × (Outside ref → Bool) :=
    (Equiv.cast (congrArg (fun e : Fin 9 ↪ Fin d.attempt.n => Outside e → Bool) hRef)).trans
      (sourceReferenceSpectators ref)
  refine
    { toFun := fun a i =>
        let v := vertex.symm i
        let x := a.val.1 v
        (x.1.1, x.1.2, x.2.1, spec (a.val.2 v))
      invFun := fun b =>
        ⟨(fun v => let x := b (vertex v); ((x.1, x.2.1), (x.2.2.1, fun _ => false)),
          fun v => spec.symm (b (vertex v)).2.2.2), fun _ => rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    apply Subtype.ext
    apply Prod.ext
    · funext v
      simp only [Equiv.symm_apply_apply]
      exact Prod.ext rfl (Prod.ext rfl (a.2 v).symm)
    · funext v
      simp only [Equiv.symm_apply_apply]
  · intro b
    funext i
    simp only [Equiv.apply_symm_apply]

/-- Sum the selected-branch contributions after dropping the forced-zero
second reports. -/
theorem HonestRSPSchedule.sum_selectedBranches {X : Type*} [AddCommMonoid X]
    (f : d.SelectedBranches S κ L → X)
    (hSupport : ∀ a, ¬d.SelectedBranchValid a → f a = 0)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref) :
    (∑ a : d.SelectedBranches S κ L, f a) =
      ∑ b, f ((d.selectedBranchEquiv ref hRef).symm b).val := by
  let e := d.selectedBranchEquiv (S := S) (κ := κ) (L := L) ref hRef
  calc
    _ = ∑ a : d.SelectedBranches S κ L, if d.SelectedBranchValid a then f a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      split
      · rfl
      · exact hSupport a ‹¬d.SelectedBranchValid a›
    _ = ∑ a : {a : d.SelectedBranches S κ L // d.SelectedBranchValid a}, f a.val := by
      have hUniv : (Finset.univ : Finset {a : d.SelectedBranches S κ L // d.SelectedBranchValid a}) =
          Finset.univ.subtype fun a => d.SelectedBranchValid a := by
        ext a
        simp
      rw [← Finset.sum_filter, hUniv, Finset.sum_subtype_eq_sum_filter]
    _ = _ := (e.symm.sum_comp (fun a => f a.val)).symm

theorem HonestRSPSchedule.selectedBranchEquiv_draw (ref : Fin 11 ↪ Fin d.attempt.n)
    (hRef : d.reference = nineReference ref)
    (b : Fin (r * r) → PreparationBranchAtLength S κ L (d.localStep 0) ref (Question.frameWidth 9))
    (v : RSPTagVertex r) :
    let x := b (rspTagVertexOrder r v)
    ((d.selectedBranchEquiv ref hRef).symm b).val.1 v =
      ((x.1, x.2.1), (x.2.2.1, fun _ => false)) := rfl

private theorem cvqcPrivate11_readSourceSlice {n : ℕ} (ref : Fin 11 ↪ Fin n) (e : Fin 9 ↪ Fin n)
    (h : e = nineReference ref) (p : Qubits 2 × (Outside ref → Bool)) (u : Qubits 9) :
    let spec := (Equiv.cast (congrArg (fun wire : Fin 9 ↪ Fin n => Outside wire → Bool) h)).trans
      (sourceReferenceSpectators ref)
    (wireSubsetBasisEquiv e).symm (u, spec.symm p) =
      (wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, p.1), p.2) := by
  subst e
  let s := (sourceReferenceSpectators ref).symm p
  change (wireSubsetBasisEquiv (nineReference ref)).symm (u, s) = _
  have hs := sourceReferenceSpectators_slice ref u s
  dsimp only at hs
  rw [show sourceReferenceSpectators ref s = p from (sourceReferenceSpectators ref).apply_symm_apply p] at hs
  exact hs

theorem HonestRSPSchedule.selectedBranchEquiv_slice (ref : Fin 11 ↪ Fin d.attempt.n)
    (hRef : d.reference = nineReference ref)
    (b : Fin (r * r) → PreparationBranchAtLength S κ L (d.localStep 0) ref (Question.frameWidth 9))
    (v : RSPTagVertex r) (u : Qubits 9) :
    let p := (b (rspTagVertexOrder r v)).2.2.2
    (wireSubsetBasisEquiv d.reference).symm (u, ((d.selectedBranchEquiv ref hRef).symm b).val.2 v) =
      (wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, p.1), p.2) :=
  cvqcPrivate11_readSourceSlice ref d.reference hRef (b (rspTagVertexOrder r v)).2.2.2 u

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestSelectedTagMass


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval
open BoundedStackExecution Turing
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The preparation packet from one selected cryptographic draw. -/
def HonestRSPSchedule.preparationDrawPacket (w : Fin 9 → Axis) (b : d.AttemptDraw S κ L) : Str :=
  let key := S.gen κ L (List.ofFn b.1.1)
  tup [key.2, S.enc κ key.1 (prepCode w) (List.ofFn b.1.2)]

/-- The exact state of a selected attempt when the second report is the
fixed blank response to its reserved preparation slot. -/
def HonestRSPSchedule.preparationDrawState (w : Fin 9 → Axis) (b : d.AttemptDraw S κ L) : QState d.attempt.n :=
  let step := d.localStep 0
  if b.2.2 = (fun _ => false) then project step.outW b.2.1
    (runLayered step.circ (loadX step.inW (padEnc (d.preparationDrawPacket w b)) (zeroState d.attempt.n))) else 0

omit [NeZero r] in
/-- Every choice of the cryptographic coins contributes a unit Born mass
over its honest preparation reports. -/
theorem HonestRSPSchedule.preparationDrawState_sum (w : Fin 9 → Axis) :
    (∑ b : d.AttemptDraw S κ L, bornWeight (d.preparationDrawState w b)) =
      (2 : ℝ) ^ S.genCoins κ L * (2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9) := by
  let first := d.localStep 0
  let mass (c : RSPAttemptCipherCoins S κ L) (a : Qubits first.outW.length) :=
    bornWeight (project first.outW a (runLayered first.circ
      (loadX first.inW (padEnc (d.preparationDrawPacket w (c, (a, fun _ => false)))) (zeroState d.attempt.n))))
  have hOthers (c : RSPAttemptCipherCoins S κ L) (a : Qubits first.outW.length) :
      (∑ b : Qubits (d.localStep 1).outW.length, bornWeight (d.preparationDrawState w (c, (a, b)))) = mass c a := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [HonestRSPSchedule.preparationDrawState, mass, first]
    · intro b _ hb
      simp [HonestRSPSchedule.preparationDrawState, hb, bornWeight]
    · simp
  have hFirst (c : RSPAttemptCipherCoins S κ L) : (∑ a : Qubits first.outW.length, mass c a) = 1 := by
    let packet := d.preparationDrawPacket w (c, (fun _ => false, fun _ => false))
    change (∑ a, bornWeight (project first.outW a
      (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState d.attempt.n))))) = _
    rw [bornWeight_sum_project]
    exact (runLayered_preserves_born_weight _ _).trans ((bornWeight_loadX _ _ _).trans (bornWeight_zeroState _))
  change (∑ b : RSPAttemptCipherCoins S κ L × (Qubits first.outW.length × Qubits (d.localStep 1).outW.length),
    bornWeight (d.preparationDrawState w b)) = _
  rw [Fintype.sum_prod_type]
  have hSum (c : RSPAttemptCipherCoins S κ L) :
      (∑ a : Qubits first.outW.length × Qubits (d.localStep 1).outW.length,
        bornWeight (d.preparationDrawState w (c, a))) = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [hOthers] using hFirst c
  simp only [hSum]
  simp [Fintype.card_fin, nsmul_eq_mul]

def HonestRSPSchedule.selectedContinuationSum (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) : ℝ :=
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  ∑ b : d.SelectedBranches S κ L,
    let draws := (splitAlong keep).symm (b.1, other)
    let log := d.attemptDrawLog C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup draws
    let states := d.attemptDrawState C₀ depth modes setup draws
    (quad (effect log) (d.retainedProduct keep states b.2)).re

def HonestRSPSchedule.selectedTagSum (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L) : ℝ :=
  d.selectedContinuationSum C₀ depth modes setup hKeep other (rspRetainedTagEffect r)

/-- A continuation determined by the chronological kept axes and decoded
labels has the same effect on the original log and the compact label log. -/
def RSPRetainedEffectDependsOnLabels
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) : Prop :=
  ∀ (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str)
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length),
    (∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).axes = axes (rspTagVertexOrder r v)) →
    (∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).label = fun j =>
      (labels (rspTagVertexOrder r v)).getD j.val false) →
    effect (rspTagLabelLog r axes labels) = effect log

/-- With setup and unselected outcomes fixed, summing the literal retained
branches gives exactly the independently initialized QFHE experiment for
any continuation determined by the chronological private labels. -/
theorem HonestRSPSchedule.selectedContinuationSum_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : RSPRetainedEffectDependsOnLabels effect)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i)) :
    let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
    let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
    weight ^ (r * r) * d.selectedContinuationSum C₀ depth modes setup hKeep other effect =
      rspRetainedPreparationExperimentWith S κ L (d.localStep 0) ref axes effect := by
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
  let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  let decode := sourceFirstDecoder sourceCircuit.code
  let draw (b : d.SelectedBranches S κ L) := (splitAlong keep).symm (b.1, other)
  let eval (b : d.SelectedBranches S κ L) :=
    let a := draw b
    let log := d.attemptDrawLog C₀ depth modes decode setup a
    let states := d.attemptDrawState C₀ depth modes setup a
    (quad (effect log) (d.retainedProduct keep states b.2)).re
  have hSelected (b : d.SelectedBranches S κ L) (v : RSPTagVertex r) : draw b (keep v) = b.1 v :=
    splitAlong_selected keep _ v
  have hSupport (b : d.SelectedBranches S κ L) (hn : ¬d.SelectedBranchValid b) : eval b = 0 := by
    obtain ⟨v, hv⟩ := not_forall.mp hn
    let states := d.attemptDrawState C₀ depth modes setup (draw b)
    have hZero : states (keep v) = 0 := by
      change d.attemptDrawState C₀ depth modes setup (draw b) (keep v) = _
      rw [hPrep (draw b) v, hSelected]
      exact if_neg hv
    have hz : d.retainedProduct keep states b.2 = 0 := by
      funext u
      unfold HonestRSPSchedule.retainedProduct
      exact Finset.prod_eq_zero (Finset.mem_univ v) (congrFun hZero _)
    change (quad _ (d.retainedProduct keep states b.2)).re = _
    rw [hz]
    simp [quad]
  change weight ^ (r * r) * (∑ b, eval b) = rspRetainedPreparationExperimentWith S κ L (d.localStep 0) ref axes effect
  rw [d.sum_selectedBranches eval hSupport ref hRef]
  unfold rspRetainedPreparationExperimentWith
  apply congrArg (fun z : ℝ => weight ^ (r * r) * z)
  apply Finset.sum_congr rfl
  intro b _
  let selected := ((d.selectedBranchEquiv ref hRef).symm b).val
  let a := draw selected
  let log := d.attemptDrawLog C₀ depth modes decode setup a
  let states := d.attemptDrawState C₀ depth modes setup a
  have hCount : r * r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup a).symm ▸ hKeep
  have hDraw (v : RSPTagVertex r) :
      a (keep v) = (( (b (rspTagVertexOrder r v)).1, (b (rspTagVertexOrder r v)).2.1),
        ((b (rspTagVertexOrder r v)).2.2.1, fun _ => false)) :=
    (hSelected selected v).trans (d.selectedBranchEquiv_draw ref hRef b v)
  have hAxis (v : RSPTagVertex r) : axes (rspTagVertexOrder r v) = d.setupKeptAxes C₀ depth modes setup hKeep v := by
    unfold axes
    rw [Equiv.symm_apply_apply]
  let rawLabel (i : Fin (r * r)) := (sourcePreparationBranchData S κ L (d.localStep 0) ref (prepCode (axes i)) (b i)).1
  have hRow (v : RSPTagVertex r) :
      let row := keptAtTagVertex r log hCount v
      row.axes = axes (rspTagVertexOrder r v) ∧
        row.label = fun j => (rawLabel (rspTagVertexOrder r v)).getD j.val false := by
    let x := b (rspTagVertexOrder r v)
    let w := d.setupKeptAxes C₀ depth modes setup hKeep v
    let seed : RSPAttemptCoins S κ L bits := rspAttemptCoinsFromSections (setup (keep v)) (x.1, x.2.1)
    let label (axis : Fin 9 → Axis) := rspAttemptDecode decode (.prepare axis) seed (List.ofFn x.2.2.1)
    have raw := (d.attemptDrawKeptRow_eq_setup C₀ depth modes decode setup a hKeep v).2
    have hEntry : keptAtTagVertex r log hCount v = ⟨(keep v).val, w, fun j => (label w).getD j.val false⟩ := by
      have hKeepRow : d.setupKept C₀ depth modes.length setup hKeep v = keep v := rfl
      rw [hKeepRow, hDraw v] at raw
      exact raw
    refine ⟨(congrArg RSPRetainedPreparation.axes hEntry).trans (hAxis v).symm, ?_⟩
    refine (congrArg RSPRetainedPreparation.label hEntry).trans ?_
    have hL : label (axes (rspTagVertexOrder r v)) = rawLabel (rspTagVertexOrder r v) := by
      unfold label rawLabel decode sourceFirstDecoder rspAttemptDecode sourcePreparationBranchData
      rfl
    change (fun j : Fin 9 => (label w).getD j.val false) = _
    rw [← show axes (rspTagVertexOrder r v) = w from hAxis v, hL]
  have hSameEffect : effect log = effect (rspTagLabelLog r axes rawLabel) :=
    (hEffect axes rawLabel log hCount (fun v => (hRow v).1) (fun v => (hRow v).2)).symm
  change (quad (effect log) (d.retainedProduct keep states selected.2)).re = _
  rw [hSameEffect]
  congr 1
  congr 1
  funext u
  unfold HonestRSPSchedule.retainedProduct
  apply Finset.prod_congr rfl
  intro v _
  let key := S.gen κ L (List.ofFn (b (rspTagVertexOrder r v)).1)
  let msg := tup [key.2, S.enc κ key.1 (prepCode (axes (rspTagVertexOrder r v))) (List.ofFn (b (rspTagVertexOrder r v)).2.1)]
  change d.attemptDrawState C₀ depth modes setup a (keep v)
    ((wireSubsetBasisEquiv d.reference).symm (fun j => u (rspTagReferenceOrder r (v, j)), selected.2 v)) = _
  rw [hPrep a v, hDraw v, ← hAxis]
  rw [d.selectedBranchEquiv_slice ref hRef b v]
  simp only [HonestRSPSchedule.preparationDrawState, if_true]
  rfl

theorem HonestRSPSchedule.selectedTagSum_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (other : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i)) :
    let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
    let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
    weight ^ (r * r) * d.selectedTagSum C₀ depth modes setup hKeep other =
      rspRetainedPreparationExperiment S κ L (d.localStep 0) ref axes :=
  d.selectedContinuationSum_eq C₀ depth modes setup hKeep other ref hRef (rspRetainedTagEffect r)
    (rspRetainedTagEffect_eq_labelLog) hPrep

/-- The concrete source schedule satisfies the selected preparation rule
with the literal packet and its exact second-report slot. -/
theorem sourceAttemptPreparation_draw (B : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (B.tm.Γ k)] (tag : TagRoundBounds r) (N : ℕ)
    (source : RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B) (hData : N * tag.stride ≤ tag.pipeline.data)
    (C₀ depth : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits) :
    let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
    ∀ (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (a : Fin N → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i) := by
  let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
  change ∀ (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (a : Fin N → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i)
  intro hKeep a v
  let i : Fin N := d.setupKept C₀ depth modes.length setup hKeep v
  let axes := d.setupKeptAxes C₀ depth modes setup hKeep v
  let tape := d.attemptDrawTape setup a
  have hReq : rspIndexedRequest C₀ depth modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i.val = .prepare axes :=
    (d.attemptDrawKeptRow_eq_setup C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup a hKeep v).1
  have hCoin : rspAttemptCoinsAt S κ L bits i.val tape = rspAttemptCoinsFromSections (setup i) (a i).1 :=
    d.attemptDrawCoins_at setup a i
  have hPacket : rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape) =
      d.preparationDrawPacket axes (a i) := by
    rw [hCoin]
    rfl
  have hState := sourceAttempt_preparation_state B tag N source capacity hK hStride hBase hData
    S κ L bits C₀ depth modes tape i axes hReq (fun j => (a j).2)
  change d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState axes (a i)
  change d.attemptDrawState C₀ depth modes setup a i = if (a i).2.2 = (fun _ => false) then
    afterFirstReport B source capacity (rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape))
      (a i).2.1 else 0 at hState
  rw [hState, hPacket]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPOrientedPreparationInput


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel
open scoped Matrix Kronecker

/-- The private description computed from the first source axis and first
private answer, independently of the tags and the rest of the record. -/
def computationSiteLabel (w : Axis) (b : Bool) : RSPComputationLabel :=
  rspComputationLabel ⟨0, fun _ => w, fun _ => b⟩

theorem computationSiteLabel_record (p : RSPRetainedPreparation) :
    computationSiteLabel (p.axes 0) (p.label 0) = rspComputationLabel p := rfl

/-- At a fixed original preparation mode, the clear computation ket
is independent of the private first-axis coin and reply. -/
theorem computationSiteLabel_unpadded_axis (mode : RSPComputationMode) (choice : Fin 4) (answer : Bool) :
    (computationSiteLabel (mode.axis choice) answer).unpadded =
      (computationSiteLabel (mode.axis 0) false).unpadded := by
  cases mode
  · rfl
  · have h (c : Fin 4) (a : Bool) : computationSiteLabel (RSPComputationMode.equatorial.axis c) a =
        .equatorial (rspEquatorPhase c a) := rspComputationLabel_equatorial ⟨0, fun _ => _, fun _ => a⟩ c rfl
    rw [h,h]
    rfl

def RSPComputationLabel.conjugate : RSPComputationLabel → RSPComputationLabel
  | .computational b => .computational b
  | .equatorial u => .equatorial (-u)

theorem computationSiteLabel_conj (w : Axis) (b : Bool) :
    computationSiteLabel (sourceTagConjugation (w, b)).1 (sourceTagConjugation (w, b)).2 =
      (computationSiteLabel w b).conjugate := by
  fin_cases w <;> cases b <;> decide

private theorem cvqcPrivate13_star_eighthRoot_phase (u : ZMod 8) : star (eighthRoot ^ u.val) = eighthRoot ^ (-u).val := by
  have hMul : eighthRoot ^ u.val * eighthRoot ^ (-u).val = 1 := by
    rw [← eighthRoot_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hNorm : ‖eighthRoot ^ u.val‖ = 1 := by simp [norm_pow, eighthRoot_norm]
  have hStar : eighthRoot ^ u.val * star (eighthRoot ^ u.val) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm, one_pow, Complex.ofReal_one]
  exact mul_left_cancel₀ (fun h => by simp [h] at hNorm) (hStar.trans hMul.symm)

theorem RSPComputationLabel.state_conjugate (u : RSPComputationLabel) :
    u.conjugate.state = star u.state := by
  cases u with
  | computational b =>
    funext x
    by_cases hx : x = b <;> simp [RSPComputationLabel.conjugate, RSPComputationLabel.state, hx]
  | equatorial u =>
    funext x
    let c := (Real.sqrt 2 : ℂ)⁻¹
    have hC : star c = c := by simp [c]
    change c * (if x then eighthRoot ^ (-u).val else 1) = star (c * if x then eighthRoot ^ u.val else 1)
    rw [star_mul, hC]
    cases x <;> simp only [Bool.false_eq_true, if_false, if_true, star_one, cvqcPrivate13_star_eighthRoot_phase, mul_comm]

theorem RSPComputationLabel.unpadded_conjugate (u : RSPComputationLabel) : u.conjugate.unpadded = u.unpadded := by
  cases u <;> rfl

/-- In the conjugated sector the verifier's X key is unchanged and its
phase key is negated, using the sign-reversed fresh phase coin. -/
theorem rspInitialPadKey_conjugate (u : RSPComputationLabel) (x : Bool) (t : ZMod 8) :
    rspInitialPadKey u.conjugate x (-t) = ((rspInitialPadKey u x t).1, -(rspInitialPadKey u x t).2) := by
  cases u with
  | computational b => rfl
  | equatorial u =>
    cases x <;> simp [RSPComputationLabel.conjugate, rspInitialPadKey, equatorPadExponent]

private theorem cvqcPrivate13_invSqrtTwo_square : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem cvqcPrivate13_equatorialSite_state (choice : Fin 4) (b : Bool) :
    sourceTagState (RSPComputationMode.equatorial.axis choice, b) =
      Matrix.vecMulVec (equatorialState (rspEquatorPhase choice b))
        (star (equatorialState (rspEquatorPhase choice b))) := by
  let w := RSPComputationMode.equatorial.axis choice
  let γ := eighthRoot ^ (rspEquatorPhase choice b).val
  let h := (Real.sqrt 2 : ℂ)⁻¹
  have hγ : γ * star γ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [γ, norm_pow, eighthRoot_norm]
  have hσ : star h = h := by simp [h]
  have h₂ : h * h = 1 / 2 := cvqcPrivate13_invSqrtTwo_square
  have hPhase : γ = (if b then -1 else 1) * localCanonicalAxis w true false := rspEquatorPhase_axis choice b
  have hEq (x : Bool) : equatorialState (rspEquatorPhase choice b) x = h * if x then γ else 1 := rfl
  have hAxis : localCanonicalAxis w = ![pauliX, pauliY, sourceAxisF, sourceAxisG] choice := by
    fin_cases choice <;> rfl
  have hDiag (x : Bool) : localCanonicalAxis w x x = 0 := by
    rw [hAxis]
    fin_cases choice <;> cases x <;> simp [sourceAxisF, sourceAxisG, pauliX, pauliY]
  have hAdj : star (localCanonicalAxis w true false) = localCanonicalAxis w false true := by
    rw [hAxis]
    fin_cases choice <;>
      simp [sourceAxisF, sourceAxisG, pauliX, pauliY, Complex.real_smul]
  have hPhaseAdj : star γ = (if b then -1 else 1) * localCanonicalAxis w false true := by
    rw [hPhase, star_mul, hAdj]
    cases b <;> simp
  show sourceTagState (w, b) = _
  rw [sourceTagState_formula]
  change (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • localCanonicalAxis w) = _
  ext x y
  cases x <;> cases y <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply, Bool.false_eq_true,
      Bool.true_eq_false, if_true, if_false, Matrix.vecMulVec_apply, Pi.star_apply, hEq, mul_one,
      star_mul, hσ, hDiag, mul_zero, add_zero, zero_add]
  · exact h₂.symm
  · rw [show h * (star γ * h) = (h * h) * star γ by ring, h₂, hPhaseAdj]
  · rw [show h * γ * h = (h * h) * γ by ring, h₂, hPhase]
  · rw [show h * γ * (star γ * h) = (h * h) * (γ * star γ) by ring, h₂, hγ, mul_one]

/-- The computation qubit of the exact native source has the density matrix
of the same private preparation label used by the literal MBQC key update. -/
theorem sourceTagState_computationSiteLabel (w : Axis) (b : Bool) :
    sourceTagState (w, b) = Matrix.vecMulVec (computationSiteLabel w b).state
      (star (computationSiteLabel w b).state) := by
  by_cases hz : w = Z
  · subst w
    rw [show computationSiteLabel Z b = .computational b from
      rspComputationLabel_computational ⟨0, fun _ => Z, fun _ => b⟩ rfl]
    rw [sourceTagState_formula]
    change (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • pauliZ) = _
    ext x y
    cases b <;> cases x <;> cases y <;>
      norm_num [RSPComputationLabel.state, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, pauliZ]
  · have hw : ∃ c : Fin 4, w = RSPComputationMode.equatorial.axis c := by
      fin_cases w <;> first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    obtain ⟨choice, rfl⟩ := hw
    rw [show computationSiteLabel (RSPComputationMode.equatorial.axis choice) b = .equatorial (rspEquatorPhase choice b)
      from rspComputationLabel_equatorial ⟨0, fun _ => RSPComputationMode.equatorial.axis choice, fun _ => b⟩ choice rfl]
    exact cvqcPrivate13_equatorialSite_state choice b

/-- The first qubit of a retained bank is the computational input. The
other eight keep their tag order under the split used by MBQC. -/
def sourceComputationSplit : Bool × Qubits 8 ≃ Qubits 9 := Fin.consEquiv (fun _ => Bool)

theorem sourceBankState_splitComputation (axes : Fin 9 → Axis) (v : Qubits 9) :
    (sourceBankState axes v).submatrix sourceComputationSplit sourceComputationSplit =
      sourceTagState (axes 0, v 0) ⊗ₖ sourceBankState (Fin.tail axes) (Fin.tail v) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [sourceComputationSplit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, sourceBankState,
    Matrix.of_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

private theorem cvqcPrivate13_vector_dyad_smul_unit {A : Type*} (z : ℂ) (x : A → ℂ) (hz : ‖z‖ = 1) :
    Matrix.vecMulVec (z • x) (star (z • x)) = Matrix.vecMulVec x (star x) := by
  have h : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  ext a b
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul]
  rw [show z * x a * (star (x b) * star z) = (z * star z) * (x a * star (x b)) by ring, h, one_mul]

/-- The native label's computation qubit equals the known plaintext input
with the literal verifier X/T key applied. The statement is phase invariant. -/
theorem sourceTagState_initialPad (w : Axis) (b x : Bool) (t : ZMod 8) :
    let u := computationSiteLabel w b
    let k := rspInitialPadKey u x t
    let ψ := padXT k.1 k.2 *ᵥ u.unpadded
    sourceTagState (w, b) = Matrix.vecMulVec ψ (star ψ) := by
  let u := computationSiteLabel w b
  let k := rspInitialPadKey u x t
  obtain ⟨z, hz, h⟩ := rspInitialPadKey_state u x t
  change sourceTagState (w, b) = Matrix.vecMulVec (padXT k.1 k.2 *ᵥ u.unpadded)
    (star (padXT k.1 k.2 *ᵥ u.unpadded))
  rw [h, cvqcPrivate13_vector_dyad_smul_unit _ _ hz]
  exact sourceTagState_computationSiteLabel w b

theorem sourceTagState_conjugated_initialPad (w : Axis) (b x : Bool) (t : ZMod 8) :
    let u := (computationSiteLabel w b).conjugate
    let k := rspInitialPadKey u x t
    let ψ := padXT k.1 k.2 *ᵥ u.unpadded
    (sourceTagState (w, b)).map star = Matrix.vecMulVec ψ (star ψ) := by
  rw [sourceTagState_conj]
  let w' := (sourceTagConjugation (w, b)).1
  let b' := (sourceTagConjugation (w, b)).2
  have h := sourceTagState_initialPad w' b' x t
  dsimp only at h
  rw [show computationSiteLabel w' b' = (computationSiteLabel w b).conjugate from computationSiteLabel_conj w b] at h
  exact h

/-- Keep the computation qubit first, followed by the eight tags and the
original joint residual memory of the native source call. -/
def sourceComputationSplitMemory (M : Type*) : (Bool × Qubits 8) × M ≃ Qubits 9 × M :=
  sourceComputationSplit.prodCongr (Equiv.refl M)

private theorem cvqcPrivate13_sourceBank_kronecker_split {M : Type*} (A : Matrix (Qubits 9) (Qubits 9) ℂ) (D : Matrix M M ℂ) :
    (A ⊗ₖ D).submatrix (sourceComputationSplitMemory M) (sourceComputationSplitMemory M) =
      (A.submatrix sourceComputationSplit sourceComputationSplit) ⊗ₖ D := by
  ext x y
  rfl

/-- The private tag relabeling associated with the true conjugation flag. -/
def conjugatedBankAxes (axes : Fin 9 → Axis) (v : Qubits 9) : Fin 9 → Axis :=
  fun i => (sourceTagConjugation (axes i, v i)).1

def conjugatedBankLabel (axes : Fin 9 → Axis) (v : Qubits 9) : Qubits 9 :=
  fun i => (sourceTagConjugation (axes i, v i)).2

/-- The ideal retained branch is exactly the signed input used by the native
MBQC key schedule. Its eight tag inputs and both unnormalized memory sectors
are retained, and the two X/T pad choices are those of the corresponding labels. -/
theorem nativeIdealSourceBranch_splitPads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (x : Bool) (t : ZMod 8) :
    let memory := retainedReferenceChannel S κ L first next anchor reference ρ
    let e := sourceComputationSplitMemory (Bool × RetainedMemory n)
    let u := computationSiteLabel (axes 0) (v 0)
    let plainKey := rspInitialPadKey u x t
    let conjKey := rspInitialPadKey u.conjugate x t
    let ψ₀ := padXT plainKey.1 plainKey.2 *ᵥ u.unpadded
    let ψ₁ := padXT conjKey.1 conjKey.2 *ᵥ u.unpadded
    let T₀ := sourceBankState (Fin.tail axes) (Fin.tail v)
    let T₁ := sourceBankState (Fin.tail (conjugatedBankAxes axes v)) (Fin.tail (conjugatedBankLabel axes v))
    (nativeIdealSourceBranch S κ L first next anchor axes reference v ρ).submatrix e e =
      (1 / 512 : ℂ) •
        ((Matrix.vecMulVec ψ₀ (star ψ₀) ⊗ₖ T₀) ⊗ₖ sourceMemorySector memory false +
         (Matrix.vecMulVec ψ₁ (star ψ₁) ⊗ₖ T₁) ⊗ₖ sourceMemorySector memory true) := by
  dsimp only
  rw [nativeIdealSourceBranch_memory]
  have hConj : (sourceBankState axes v).map star =
      sourceBankState (conjugatedBankAxes axes v) (conjugatedBankLabel axes v) := sourceBankState_conj axes v
  rw [hConj]
  simp only [Matrix.submatrix_smul, Matrix.submatrix_add, Pi.smul_apply, Pi.add_apply,
    cvqcPrivate13_sourceBank_kronecker_split, sourceBankState_splitComputation]
  rw [sourceTagState_initialPad (axes 0) (v 0) x t]
  have hLabel : computationSiteLabel (conjugatedBankAxes axes v 0) (conjugatedBankLabel axes v 0) =
    (computationSiteLabel (axes 0) (v 0)).conjugate := computationSiteLabel_conj (axes 0) (v 0)
  rw [sourceTagState_initialPad (conjugatedBankAxes axes v 0) (conjugatedBankLabel axes v 0) x t,
    hLabel, RSPComputationLabel.unpadded_conjugate]

/-- The private computation and tag labels of the ideal call form the
actual uniform nine-bit sample, with all residual flag weights included. -/
theorem nativeIdealSourceBranch_trace_uniform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (nativeIdealSourceBranch S κ L first next anchor axes reference v ρ).trace = (1 / 512 : ℂ) * ρ.trace := by
  let Φ := retainedReferenceChannel S κ L first next anchor reference
  have hΦ : IsChannel Φ := retainedReferenceChannel_isChannel S κ L first next anchor reference
  have hTr := sourceMemorySector_channel_trace Φ hΦ ρ
  rw [Matrix.trace_add] at hTr
  rw [nativeIdealSourceBranch_memory, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
    Matrix.trace_kronecker, sourceBankState_conj, sourceBankState_trace, sourceBankState_trace, one_mul, one_mul]
  change (1 / 512 : ℂ) * ((sourceMemorySector (Φ ρ) false).trace + (sourceMemorySector (Φ ρ) true).trace) = _
  rw [hTr]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedHandoff


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- Tracing first to the interpreter data and then to selected output
wires agrees with tracing directly to those same physical wires. -/
theorem referenceMarginal_trans {m n k : ℕ} (outer : Fin n ↪ Fin m) (inner : Fin k ↪ Fin n)
    (D : Matrix (Qubits m) (Qubits m) ℂ) :
    referenceMarginal inner (referenceMarginal outer D) = referenceMarginal (inner.trans outer) D := by
  let outerSplit := wireSubsetBasisEquiv outer
  let innerSplit := wireSubsetBasisEquiv inner
  let w := inner.trans outer
  let split := wireSubsetBasisEquiv w
  let A := {j : Fin n // j ∉ Set.range inner} → Bool
  let B := {j : Fin m // j ∉ Set.range outer} → Bool
  let C := {j : Fin m // j ∉ Set.range w} → Bool
  let nested : Qubits m ≃ Qubits k × (A × B) :=
    (outerSplit.trans (innerSplit.prodCongr (Equiv.refl B))).trans (Equiv.prodAssoc _ _ _)
  let z : Qubits k := fun _ => false
  let q (s : C) := (nested (split.symm (z, s))).2
  have hReplace (x : Qubits m) (u : Qubits k) : nested (Steane.replaceBits w x u) = (u, (nested x).2) := by
    apply Prod.ext
    · funext i
      exact Steane.replaceBits_inside _ _ _ _
    · apply Prod.ext
      · funext i
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => i.property ⟨j, outer.injective hj⟩)
      · funext i
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => i.property ⟨inner j, hj⟩)
  have hTransport (u : Qubits k) (s : C) : nested (split.symm (u, s)) = (u, q s) := by
    have hX : Steane.replaceBits w (split.symm (z, s)) u = split.symm (u, s) := by
      apply split.injective
      rw [split.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact Steane.replaceBits_inside _ _ _ _
      · funext i
        exact (Steane.replaceBits_outside _ _ _ _ i.property).trans
          (congrFun (congrArg Prod.snd (split.apply_symm_apply (z, s))) i)
    rw [← hX, hReplace]
  have hInj : Function.Injective q := by
    intro a b h
    exact congrArg Prod.snd (split.symm.injective (nested.injective
      ((hTransport z a).trans ((congrArg (fun c => (z, c)) h).trans (hTransport z b).symm))))
  have hSurj : Function.Surjective q := by
    intro a
    let x := nested.symm (z, a)
    have hP : (split x).1 = z := congrArg Prod.fst (nested.apply_symm_apply (z, a))
    let s := (split x).2
    refine ⟨s, ?_⟩
    have hX : split.symm (z, s) = x := by rw [← hP]; exact split.symm_apply_apply x
    change (nested (split.symm (z, s))).2 = a
    rw [hX]
    exact congrArg Prod.snd (nested.apply_symm_apply (z, a))
  let eq := Equiv.ofBijective q ⟨hInj, hSurj⟩
  ext u v
  let term (s : A × B) := D (nested.symm (u, s)) (nested.symm (v, s))
  change (∑ a : A, ∑ b : B, term (a, b)) = ∑ s : C, D (split.symm (u, s)) (split.symm (v, s))
  rw [← Fintype.sum_prod_type]
  trans ∑ s : C, term (eq s)
  · exact (eq.sum_comp term).symm
  · apply Finset.sum_congr rfl
    intro s _
    have h (u : Qubits k) : split.symm (u, s) = nested.symm (u, eq s) :=
      nested.injective ((hTransport u s).trans (nested.apply_symm_apply (u, eq s)).symm)
    dsimp only [term]
    rw [← h u, ← h v]

/-- The sum over the unchanged spectator fibers is exactly the trace of the
local effect against the ordered reduced density matrix. -/
theorem referenceMarginal_quad_trace {m k : ℕ} (e : Fin k ↪ Fin m)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool, quad M (fun u => ψ (split.symm (u, s)))) =
      (M * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace := by
  let split := wireSubsetBasisEquiv e
  let Spectators := {j : Fin m // j ∉ Set.range e} → Bool
  let φ (s : Spectators) (u : Qubits k) := ψ (split.symm (u, s))
  let term (s : Spectators) (u v : Qubits k) := M u v * (φ s v * star (φ s u))
  change (∑ s : Spectators, quad M (φ s)) = _
  have hExpand (s : Spectators) : quad M (φ s) = ∑ u, ∑ v, term s u v := by
    change (∑ u : Qubits k, star (φ s u) * ∑ v : Qubits k, M u v * φ s v) = _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    unfold term
    ring
  simp only [hExpand]
  calc
    (∑ s, ∑ u, ∑ v, term s u v) = ∑ u, ∑ v, ∑ s, term s u v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, referenceMarginal, Matrix.of_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      rfl

private theorem cvqcPrivate14_quad_trace_outer {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (v : QState k) :
    (M * Matrix.vecMulVec v (star v)).trace = quad M v := by
  change (∑ i : Qubits k, ∑ j : Qubits k, M i j * (v j * star (v i))) =
    ∑ i : Qubits k, star (v i) * ∑ j : Qubits k, M i j * v j
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Any adaptive native continuation on the retained wires has exactly the
probability determined by its ordered input marginal. -/
theorem runFrom_fiber_mass (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
      runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u, s)))) =
      ((adaptiveEffect P next accept i k tr) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  dsimp only
  simp_rw [runFrom_eq_adaptiveEffect]
  rw [← Complex.re_sum, referenceMarginal_quad_trace]

/-- A conditional rank-one input marginal feeds the same adaptive MBQC
continuation as its normalized computation vector, with the original
prefix Born mass. -/
theorem runFrom_fiber_rankOne (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript)
    (ψ : QState m) (base : QState P.n) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
      runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u, s)))) =
      weight * runFrom (party next accept) P (some [true]) i k tr base := by
  dsimp only
  rw [runFrom_fiber_mass, hMarginal, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, cvqcPrivate14_quad_trace_outer,
      runFrom_eq_adaptiveEffect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The actual native continuation on placed memory uses precisely the
ordered input marginal, even though the earlier state includes the source
and Bell interpreter's entire spectator memory. -/
theorem runFrom_placed_marginal (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState m) :
    runFrom (party next accept) (remapProver P e) (some [true]) i k tr ψ =
      ((adaptiveEffect P next accept i k tr) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [runFrom_remapProver, runFrom_fiber_mass]

/-- A prefix branch with the stated ideal conditional marginal has the same
weight-scaled probability in the literal appended MBQC round sequence. -/
theorem runFrom_placed_rankOne_after_prefix (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (front : List (RoundStep m)) (next : Transcript → Str) (accept : Transcript → Bool)
    (k : ℕ) (tr : Transcript) (ψ : QState m) (base : QState P.n) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    runFrom (party next accept) ⟨m, front ++ (remapProver P e).steps⟩
      (some [true]) front.length k tr ψ =
      weight * runFrom (party next accept) P (some [true]) 0 k tr base := by
  have hPrefix := runFrom_after_prefix (remapProver P e) front next accept 0 k tr ψ
  rw [Nat.add_zero] at hPrefix
  rw [hPrefix, runFrom_remapProver]
  exact runFrom_fiber_rankOne P e next accept 0 k tr ψ base weight hMarginal

end

end QSampVerif.HNTest.NativeMeasurement

end


