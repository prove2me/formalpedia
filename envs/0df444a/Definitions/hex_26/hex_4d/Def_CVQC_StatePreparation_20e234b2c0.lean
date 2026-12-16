-- Prove2me | Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
-- name    : CVQC_StatePreparation_20e234b2c0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:56:33.260653+00:00
-- url     : https://prove2.me/theorems/264d528c-c727-5eb8-9409-97b2d19b15b0
-- title:
--   Compiled CHSH bounds and native measurement semantics
-- statement:
--   The compiled CHSH and consistency bounds apply to states prepared from zero by a native circuit. Under the stated ciphertext and evaluation-key length bounds, the challenge experiment is implemented by a valid two-round IND-CPA adversary. For an efficient scheme, the caps can be chosen polynomially in the security parameter and the depth bound. If IND-CPA advantage is at most $\eta$ for all valid adversaries within the resulting size budget, the sampled Clifford score with $b+120$ bits is at most
--   $$
--   \frac{22+\sqrt{2}}{24}+\frac{\eta}{24\sqrt{2}}+2^{-b}.
--   $$
--   The empty second-report case has identity response observables. For a consistency test, whenever every accepting pair of literal reports satisfies a specified agreement predicate, the total Born weight of disagreements with the decoded first report is bounded by the incoming Born weight minus the test score.
--
--   The honest-source compiler reads the two fields of the first verifier packet and forms its evaluation input with the public circuit code. The native measurement constructions give the coherent Hadamard readout of a word of gates and the ordered product of its response operations for a list of observables. On initially clean report and scratch wires, a single word gives signed half-sum and half-difference amplitudes, and the joint measurement leaves unused report positions zero. The Bell calculations use the report order $XX,ZZ$ and the relation $YY=-XX\,ZZ$.
--
--   The conjugation estimates use complementary control projections and exact orthogonality of their Born weights. Conditioned response projectors and marginals identify the control blocks, and squared-norm estimates bound the errors from switching controls and from right-inserted commutators. These estimates tie the physical measurements to the conjugation and consistency terms used later in the verification argument.
--
--   LeanCVQC sources at the checked revision. [Native CHSH adversary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshCpaAdversary.lean#L214-L228) · [Empty CHSH readout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshEmptyReadout.lean#L1-L37) · [Clifford score bound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCliffordScoreUpper.lean#L100-L118) · [IND-CPA resource bound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshCpaResources.lean#L46-L80) · [Decoded consistency defect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNCompiledConsistencyLoss.lean#L45-L59) · [Honest-source packet compiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestSourceEvalPacket.lean#L1-L190) · [Hadamard word measurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeWordMeasurement.lean#L76-L93) · [Native observable layouts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeObservables.lean#L1-L163) · [Joint-measurement semantics](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeJointMeasurement.lean#L103-L120) · [Conjugation block algebra](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationAlgebra.lean#L1-L182) · [Bell local completeness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNBellLocalCompleteness.lean#L1-L109) · [Conjugation expansion bounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationExpansion.lean#L1-L149) · [Conditioned marginals and switches](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationConditioned.lean#L1-L267) · [Small native circuit semantics](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeSmallSemantics.lean#L1-L115) · [Joint response effects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationJointEffects.lean#L1-L142) · [Conjugation norm budget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNConjugationBudget.lean#L74-L91).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNChshCpaAdversary.lean#L214-L228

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

import Definitions.hex_71.hex_c8.Def_CVQC_StatePreparation_dc967fda0b
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_35.hex_04.Def_CVQC_QuantumCircuits_624fbfab21
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshCpaAdversary


set_option autoImplicit false
set_option maxRecDepth 2048

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket

def chshChallengeReply : Str := true :: (chshFirstQuestion false ++ chshFirstQuestion true)

def chshChallengeWidth : ℕ := 1 + 2 * Question.frameWidth 9

private theorem appendChallengeReply_length (a b : Str) (w : ℕ)
    (ha : a.length = w) (hb : b.length = w) :
    (true :: (a ++ b)).length = 1 + 2 * w := by
  simp only [List.length_cons, List.length_append, ha, hb, two_mul, Nat.add_comm]

private theorem chshChallengeReply_length : chshChallengeReply.length = chshChallengeWidth :=
  appendChallengeReply_length _ _ _ (chshFirstQuestion_length false) (chshFirstQuestion_length true)

attribute [irreducible] chshChallengeWidth

abbrev chshAdversaryWidth {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) :=
  chshDetectorWidth first keyCap cipherCap + chshChallengeWidth

private abbrev challengeBank (d : ℕ) : Fin chshChallengeWidth ↪ Fin (d + chshChallengeWidth) :=
  packetWire d chshChallengeWidth

private abbrev challengeWires (d : ℕ) : List (Fin (d + chshChallengeWidth)) := List.ofFn (challengeBank d)

private def challengeMask : Qubits chshChallengeWidth :=
  fun i => chshChallengeReply.getD i.val false

private theorem challengeMask_xmask : xmask (List.finRange chshChallengeWidth) chshChallengeReply = challengeMask := by
  rw [show List.finRange chshChallengeWidth = List.ofFn (Function.Embedding.refl _) from rfl,
    BoundedStackExecution.Padded.xmask_ofFn]
  funext j
  exact Steane.replaceBits_inside _ _ _ j

private def publicWires {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) (key : Bool) :
    List (Fin (chshAdversaryWidth first keyCap cipherCap)) :=
  let w := (chshLiftFirst first).inW.length
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshDetectorWidth first keyCap cipherCap
  let W := if key then keyWires keyCap cipherCap w else cipherWires keyCap cipherCap w
  (W.map (packetWire (chshAuxWidth first.outW) p)).map (coreWire d chshChallengeWidth)

private def challengePreparation {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) :
    Layered (chshAdversaryWidth first keyCap cipherCap) :=
  let d := chshDetectorWidth first keyCap cipherCap
  let data := coreWire (chshAuxWidth first.outW) (chshPacketWidth first keyCap cipherCap)
  Steane.embedCircuit (coreWire d chshChallengeWidth)
    (Steane.embedCircuit data (Steane.embedCircuit (chshOriginalWires first.outW) prep)) ++
    fixedReportCircuit (challengeWires d) chshChallengeReply

def chshChallengeStep {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) :
    RoundStep (chshAdversaryWidth first keyCap cipherCap) where
  inW := publicWires first keyCap cipherCap true
  circ := singletonLayers (challengePreparation first prep keyCap cipherCap)
  outW := challengeWires (chshDetectorWidth first keyCap cipherCap)

def chshDecisionStep {n : ℕ} (first second : RoundStep n) (wire : Fin n)
    (keyCap cipherCap : ℕ) : RoundStep (chshAdversaryWidth first keyCap cipherCap) where
  inW := publicWires first keyCap cipherCap false
  circ := singletonLayers (Steane.embedCircuit (coreWire (chshDetectorWidth first keyCap cipherCap) chshChallengeWidth)
    (chshDetector first second wire keyCap cipherCap))
  outW := [coreWire (chshDetectorWidth first keyCap cipherCap) chshChallengeWidth
    (coreWire (chshAuxWidth first.outW) (chshPacketWidth first keyCap cipherCap) (chshControl first.outW))]

def chshAdversary {n : ℕ} (first second : RoundStep n) (wire : Fin n)
    (prep : Layered n) (keyCap cipherCap : ℕ) : Prover :=
  ⟨chshAdversaryWidth first keyCap cipherCap,
    [chshChallengeStep first prep keyCap cipherCap, chshDecisionStep first second wire keyCap cipherCap]⟩

theorem chshAdversary_valid {n : ℕ} (first second : RoundStep n) (wire : Fin n)
    (prep : Layered n) (keyCap cipherCap : ℕ) : (chshAdversary first second wire prep keyCap cipherCap).Valid := by
  intro s hs
  change s ∈ [chshChallengeStep first prep keyCap cipherCap, chshDecisionStep first second wire keyCap cipherCap] at hs
  rcases List.mem_cons.mp hs with he | he
  · subst s
    let d := chshDetectorWidth first keyCap cipherCap
    have hOut : (challengeWires d).Nodup := List.nodup_ofFn_ofInjective (challengeBank d).injective
    exact ⟨((keyWires_nodup _ _ _).map (packetWire _ _).injective).map (coreWire _ _).injective,
      hOut, singletonLayers_layerOk _⟩
  · have he' := List.mem_singleton.mp he
    subst s
    refine ⟨?_, List.nodup_singleton _, singletonLayers_layerOk _⟩
    exact ((cipherWires_nodup _ _ _).map (packetWire _ _).injective).map (coreWire _ _).injective

theorem chshAdversary_size_le {n : ℕ} (first second : RoundStep n) (wire : Fin n)
    (prep : Layered n) (keyCap cipherCap : ℕ) :
    (chshAdversary first second wire prep keyCap cipherCap).size ≤
      2 * chshAdversaryWidth first keyCap cipherCap + 2 * (keyCap + cipherCap) + chshChallengeWidth +
        numInstr prep + chshDetectorGateBound first second keyCap cipherCap + 1 := by
  let d := chshDetectorWidth first keyCap cipherCap
  have hReport : numInstr (fixedReportCircuit (challengeWires d) chshChallengeReply) ≤
      chshAdversaryWidth first keyCap cipherCap := fixedReportCircuit_numInstr_le (challengeWires d) chshChallengeReply
  have hDetector := chshDetector_numInstr_le first second wire keyCap cipherCap
  have hAppend {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [chshAdversary, Prover.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chshChallengeStep, chshDecisionStep, publicWires, if_true, Bool.false_eq_true, if_false, challengePreparation,
    keyWires, cipherWires, List.length_map, List.length_ofFn, List.length_cons, List.length_nil,
    singletonLayers_numInstr, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  dsimp only [d] at hReport
  omega

private theorem run_append {m : ℕ} (u v : Layered m) (ψ : QState m) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

private theorem load_nil {n : ℕ} (ψ : QState n) : loadX [] [] ψ = ψ := by
  unfold loadX
  have hx (i : Fin n) : xmask [] [] i = false := rfl
  simp only [hx, Bool.xor_false]

private theorem prepare_run {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) (ek : Str) :
    let P := chshChallengeStep first prep keyCap cipherCap
    let ψ := chshFreshInput first.outW (runLayered prep (zeroState n))
    runLayered P.circ (loadX P.inW (padEnc ek) (zeroState (chshAdversaryWidth first keyCap cipherCap))) =
      withPacket (withPacket ψ (initial keyCap cipherCap (chshLiftFirst first).inW.length ek [])) challengeMask := by
  dsimp only [chshChallengeStep]
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshDetectorWidth first keyCap cipherCap
  let a := chshAuxWidth first.outW
  have hPrep := embed_chshFreshInput first.outW prep [] [] (zeroState n)
  simp only [List.map_nil, load_nil, chshFreshInput_zero] at hPrep
  simp only [publicWires, if_true, challengePreparation]
  rw [singletonLayers_run, ← withPacket_zero d chshChallengeWidth, withPacket_load_core,
    ← withPacket_zero a p, withPacket_load, initial_key]
  simp only [Bool.false_xor]
  rw [run_append, withPacket_embed, withPacket_embed, hPrep, fixedReportCircuit_run]
  rw [show challengeWires d = (List.finRange chshChallengeWidth).map (packetWire d chshChallengeWidth) from by
    change List.ofFn (packetWire d chshChallengeWidth) = _
    rw [show List.finRange chshChallengeWidth = List.ofFn id from rfl, List.map_ofFn]
    rfl, withPacket_load, challengeMask_xmask]
  simp only [Bool.false_xor]

private def fixedAnswer {d : ℕ} : Qubits (challengeWires d).length :=
  fun i => chshChallengeReply.getD i.val false

private theorem fixedAnswer_ofFn (d : ℕ) : List.ofFn (fixedAnswer (d := d)) = chshChallengeReply := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, chshChallengeReply_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp [fixedAnswer, List.getD_eq_getElem?_getD, hj]

theorem chshChallengeStep_sends {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) :
    SendsChosenQuestions (chshChallengeStep first prep keyCap cipherCap) (fun _ => chshFirstQuestion) := by
  classical
  intro ek a h
  let d := chshDetectorWidth first keyCap cipherCap
  let w := (chshLiftFirst first).inW.length
  let ψ := withPacket (chshFreshInput first.outW (runLayered prep (zeroState n)))
    (initial keyCap cipherCap w ek [])
  rw [prepare_run first prep keyCap cipherCap ek] at h
  have hl : project (challengeWires d) a (withPacket ψ challengeMask) ≠ 0 := h
  have hp := project_fixedPacket (p := chshChallengeWidth) ψ chshChallengeReply a
  have ha : a = fixedAnswer (d := d) := by
    by_contra hne
    exact hl (hp.trans (if_neg hne))
  rw [ha]
  exact fixedAnswer_ofFn d

private theorem chshDecisionStep_run {n : ℕ} (first second : RoundStep n) (wire : Fin n)
    (hHead : second.outW.head? = some wire) (ψ : QState n) {keyCap cipherCap : ℕ} (ek ct : Str)
    (hKey : ek.length ≤ keyCap) (hCT : ct.length ≤ cipherCap) :
    let w := (chshLiftFirst first).inW.length
    let ξ := withPacket (chshFreshInput first.outW ψ) (initial keyCap cipherCap w ek [])
    finalResponseOne (chshDecisionStep first second wire keyCap cipherCap) ct
      (withPacket ξ challengeMask) = chshPacketValue first second ψ ek ct := by
  dsimp only [chshDecisionStep]
  rw [finalResponseOne_singleton]
  simp only [publicWires, Bool.false_eq_true, if_false]
  rw [singletonLayers_run, withPacket_load_core, withPacket_load, initial_add_cipher, withPacket_embed]
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshDetectorWidth first keyCap cipherCap
  let a := chshAuxWidth first.outW
  let D := chshDetector first second wire keyCap cipherCap
  let φ := withPacket (chshFreshInput first.outW ψ) (initial keyCap cipherCap (chshLiftFirst first).inW.length ek ct)
  let i := coreWire a p (chshControl first.outW)
  change (∑ x : Qubits (d + chshChallengeWidth), if (x ∘ coreWire d chshChallengeWidth) i then
    ‖withPacket (runLayered D φ) challengeMask x‖ ^ 2 else 0) = _
  rw [withPacket_event _ _ (fun x : Qubits d => x i)]
  exact chshDetector_event first second wire hHead ψ ek ct hKey hCT

theorem chshAdversary_packetValue {n : ℕ} (first second : RoundStep n) (wire : Fin n)
    (hHead : second.outW.head? = some wire) (prep : Layered n) {keyCap cipherCap : ℕ} (ek ct : Str)
    (hKey : ek.length ≤ keyCap) (hCT : ct.length ≤ cipherCap) :
    let p := chshChallengeStep first prep keyCap cipherCap
    let q := chshDecisionStep first second wire keyCap cipherCap
    (∑ a : Qubits p.outW.length, finalResponseOne q ct
      (project p.outW a (runLayered p.circ (loadX p.inW (padEnc ek) (zeroState (chshAdversaryWidth first keyCap cipherCap)))))) =
      chshPacketValue first second (runLayered prep (zeroState n)) ek ct := by
  classical
  dsimp only
  let d := chshDetectorWidth first keyCap cipherCap
  let w := (chshLiftFirst first).inW.length
  let ψ := withPacket (chshFreshInput first.outW (runLayered prep (zeroState n))) (initial keyCap cipherCap w ek [])
  let q := chshDecisionStep first second wire keyCap cipherCap
  rw [prepare_run first prep keyCap cipherCap ek]
  change (∑ a : Qubits (challengeWires d).length,
    finalResponseOne q ct (project (challengeWires d) a (withPacket ψ challengeMask))) = _
  rw [Finset.sum_eq_single (fixedAnswer (d := d))]
  · have hp := project_fixedPacket (p := chshChallengeWidth) ψ chshChallengeReply (fixedAnswer (d := d))
    rw [show project (challengeWires d) (fixedAnswer (d := d)) (withPacket ψ challengeMask) = _ from
      hp.trans (if_pos rfl)]
    exact chshDecisionStep_run first second wire hHead _ ek ct hKey hCT
  · intro a _ ha
    have hp := project_fixedPacket (p := chshChallengeWidth) ψ chshChallengeReply a
    rw [show project (challengeWires d) a (withPacket ψ challengeMask) = 0 from hp.trans (if_neg ha)]
    exact finalResponseOne_zero_input q ct
  · simp

/-- Actual IND-CPA security controls the compiled CHSH effect for every input
that can be prepared by a bounded native circuit without quantum advice. -/
theorem cliffordChshHiding_native {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (wire : Fin n) (hHead : second.outW.head? = some wire)
    (prep : Layered n) (keyCap cipherCap : ℕ)
    (hCaps : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ keyCap ∧ (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)).length ≤ cipherCap)
    (σ η : ℝ) (hSize : ((chshAdversary first second wire prep keyCap cipherCap).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    CliffordChshHiding S κ L first second (runLayered prep (zeroState n)) η := by
  refine cliffordChshHiding_of_challenge S κ L first second _ (chshChallengeStep first prep keyCap cipherCap)
    (chshDecisionStep first second wire keyCap cipherCap) (chshChallengeStep_sends first prep keyCap cipherCap)
    ?_ (chshAdversary_valid first second wire prep keyCap cipherCap) σ η hSize hSecure
  intro g e b
  obtain ⟨hk, hc⟩ := hCaps g e b
  exact chshAdversary_packetValue first second wire hHead prep _ _ hk hc

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshEmptyReadout


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate1_emptyReadout_sign {n : ℕ} (s : RoundStep n) (h : s.outW = []) (m : Str) :
    s.responseSign m reportBit = 1 := by
  rcases s with ⟨u, g, w⟩
  change w = [] at h
  subst w
  simp [RoundStep.responseSign, RoundStep.responseEffect, reportBit]

/-- If the prover supplies an empty second report, both native observables
are the identity and their effect has exactly the incoming weight. -/
theorem cliffordChshHiding_emptyReadout {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (hOut : second.outW = []) (ψ : QState n) {η : ℝ} (hη : 0 ≤ η) :
    CliffordChshHiding S κ L first second ψ η := by
  have hEffect : chshEffect second = 1 := by
    simp only [chshEffect, cvqcPrivate1_emptyReadout_sign second hOut, Matrix.one_mul]
    module
  have hMass (b : Bool) : chshExperimentValue S κ L first second ψ b = bornWeight ψ := by
    rw [chshExperimentValue_eq_trace, hEffect, chshExpect_sum]
    rw [← compiledCHSHFirstState_sum S κ L (Question.frameWidth 9) first (chshFirstQuestion b) ψ]
    apply Finset.sum_congr rfl
    intro r _
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion b) ψ r
    have h := refMass_ket φ (1 : Matrix (Qubits n) (Qubits n) ℂ)
    simpa only [chshExpect, refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec] using h
  rw [cliffordChshHiding_iff, hMass false, hMass true, sub_self, abs_zero]
  exact hη

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCliffordScoreUpper


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private abbrev cvqcPrivate2_RemainingSourceCoins :=
  (Fin 5 × Fin 3 × Fin 3 × Fin 3 × Fin 2 × Fin 5) ×
  (Bool × Bool × Bool × Bool) ×
  (Qubits 9 × Qubits 9 × Qubits 8 × (Fin 9 → Axis) × Qubits 9) ×
  (CommutationCoins × ConjugationCoins)

private def cvqcPrivate2_mainCoinReorder :
    CliffordShape 8 ≃ (Fin 6 × Bool × Bool) × cvqcPrivate2_RemainingSourceCoins where
  toFun
    | ((i, rest), (r, s, x, y, c, d), words, checks) => ((i, x, y), rest, (r, s, c, d), words, checks)
  invFun
    | ((i, x, y), rest, (r, s, c, d), words, checks) => ((i, rest), (r, s, x, y, c, d), words, checks)
  left_inv := by rintro ⟨⟨i, rest⟩, ⟨r, s, x, y, c, d⟩, words, checks⟩; rfl
  right_inv := by rintro ⟨⟨i, x, y⟩, rest, ⟨r, s, c, d⟩, words, checks⟩; rfl

private def cvqcPrivate2_mainCoinSplit : SourceTestCoins ≃ (Fin 6 × Bool × Bool) × cvqcPrivate2_RemainingSourceCoins :=
  (cliffordProduct 8).trans cvqcPrivate2_mainCoinReorder

private theorem cvqcPrivate2_mean_product_left {I R : Type*} [Fintype I] [Fintype R] [Nonempty I] [Nonempty R]
    (f : I → ℝ) :
    (Fintype.card (I × R) : ℝ)⁻¹ * (∑ p : I × R, f p.1) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, f i := by
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
  have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hCoeff : ((Fintype.card I : ℝ) * Fintype.card R)⁻¹ * Fintype.card R =
      (Fintype.card I : ℝ)⁻¹ := by field_simp
  rw [hCoeff]

private theorem cvqcPrivate2_mean_relabel {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → ℝ) :
    (Fintype.card I : ℝ)⁻¹ * (∑ i : I, f (e i)) =
      (Fintype.card J : ℝ)⁻¹ * ∑ j, f j := by
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

/-- The top-level test chooses the six branches uniformly, independently of
the two settings in its CHSH branch. -/
theorem cliffordMainCoins_mean (f : Fin 6 → Bool → Bool → ℝ) :
    (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, f c.item c.pairing c.component) =
      (1 / 24 : ℝ) * ∑ i : Fin 6, ∑ x : Bool, ∑ y : Bool, f i x y := by
  letI : Nonempty cvqcPrivate2_RemainingSourceCoins := ⟨(cvqcPrivate2_mainCoinSplit (sampleSourceCoins 0 (fun i => i.elim0))).2⟩
  let k (t : Fin 6 × Bool × Bool) := f t.1 t.2.1 t.2.2
  have hRelabel :
      (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, f c.item c.pairing c.component) =
        (Fintype.card ((Fin 6 × Bool × Bool) × cvqcPrivate2_RemainingSourceCoins) : ℝ)⁻¹ *
          ∑ p : (Fin 6 × Bool × Bool) × cvqcPrivate2_RemainingSourceCoins, k p.1 :=
    cvqcPrivate2_mean_relabel cvqcPrivate2_mainCoinSplit (fun p => k p.1)
  rw [hRelabel]
  refine (cvqcPrivate2_mean_product_left (R := cvqcPrivate2_RemainingSourceCoins) k).trans ?_
  simp [Fintype.card_prod, Fintype.sum_prod_type, k, one_div]

private theorem cvqcPrivate2_chshTopAverage (mass : ℝ) (s : Bool → Bool → ℝ) :
    (1 / 24 : ℝ) * (∑ i : Fin 6, ∑ x : Bool, ∑ y : Bool, if i = 4 then s x y else mass) =
      (5 * mass + (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, s x y) / 6 := by
  have h (i : Fin 6) : (∑ x : Bool, ∑ y : Bool, if i = 4 then s x y else mass) =
      4 * mass + (if i = 4 then (∑ x : Bool, ∑ y : Bool, s x y) - 4 * mass else 0) := by
    by_cases he : i = 4
    · simp only [he, if_pos]
      ring
    · simp [he]
      ring
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The full Clifford test can collect at most the full Born mass on the
five perfect-completeness branches and its actual compiled CHSH score on
the remaining branch. -/
theorem idealCliffordScore_le_chsh {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode ≤
      (5 * bornWeight ψ + compiledCliffordChshScore S κ L first second ψ decode) / 6 := by
  let s (x y : Bool) := ((chsh 9 x y).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  let f (i : Fin 6) (x y : Bool) := if i = 4 then s x y else bornWeight ψ
  calc
    _ ≤ (Fintype.card SourceTestCoins : ℝ)⁻¹ *
        (∑ c : SourceTestCoins, f c.item c.pairing c.component) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro c _
      by_cases h : c.item = 4
      · simp [sourceTrial, cliffordTrial, h, f, s]
      · simpa only [f, if_neg h] using
          ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore_bounds S κ L first second ψ |>.2
    _ = _ := by
      rw [cliffordMainCoins_mean f]
      exact cvqcPrivate2_chshTopAverage (bornWeight ψ) s

/-- The full compiled test has the expected value bound, with separate
contributions from hidden-question security and fair-bit sampling. -/
theorem sampledCliffordScore_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (hψ : bornWeight ψ = 1) (η : ℝ)
    (hHide : CliffordChshHiding S κ L first second ψ η) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    sampledCliffordScore S κ L (bits + 120) first second ψ decode ≤
      (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹ := by
  have hSampler := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).2
  have hMain := idealCliffordScore_le_chsh S κ L first second ψ decode
  have hChsh := compiledCliffordChshScore_le S κ L first second ψ hψ η hHide decode
  rw [hψ, mul_one] at hSampler
  rw [hψ] at hMain
  have hScale :
      (5 * 1 + (1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2))) / 6 =
        (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) := by
    have hSqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    ring
  calc
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ + idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode :=
      (sub_le_iff_le_add).mp hSampler
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ + (5 * 1 + compiledCliffordChshScore S κ L first second ψ decode) / 6 :=
      add_le_add le_rfl hMain
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ +
        (5 * 1 + (1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2))) / 6 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hChsh) (by norm_num : 0 ≤ (6 : ℝ)))
    _ = _ := by rw [hScale, add_comm (((2 : ℝ) ^ bits)⁻¹)]

private abbrev cvqcPrivate2_ItemCoins := (Bool × Bool) × cvqcPrivate2_RemainingSourceCoins

private def cvqcPrivate2_splitItemCoins : SourceTestCoins ≃ Fin 6 × cvqcPrivate2_ItemCoins :=
  cvqcPrivate2_mainCoinSplit.trans {
    toFun := fun p => (p.1.1, p.1.2, p.2)
    invFun := fun p => ((p.1, p.2.1), p.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem cvqcPrivate2_splitItemCoins_item (c : SourceTestCoins) : (cvqcPrivate2_splitItemCoins c).1 = c.item := rfl

private theorem cvqcPrivate2_conditionalMean {I R : Type*} [Fintype I] [Fintype R] (f : I × R → ℝ) :
    (Fintype.card (I × R) : ℝ)⁻¹ * (∑ p, f p) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, (Fintype.card R : ℝ)⁻¹ * ∑ r, f (i, r) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.mul_sum]
  simp only [mul_assoc]

private theorem cvqcPrivate2_mean_le_constant {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (b : ℝ)
    (hf : ∀ i, f i ≤ b) :
    (Fintype.card I : ℝ)⁻¹ * (∑ i, f i) ≤ b := by
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _ : I, b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf i) (inv_nonneg.mpr hcard.le)
    _ = b := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcard.ne', one_mul]

/-- Condition the original test coins on a selected one of the six protocol items. -/
noncomputable def cliffordItemScore {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (i : Fin 6) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  (Fintype.card cvqcPrivate2_ItemCoins : ℝ)⁻¹ * ∑ x : cvqcPrivate2_ItemCoins,
    ((sourceTrial (cvqcPrivate2_splitItemCoins.symm (i, x))).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ

theorem idealCliffordScore_eq_items {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode =
      (1 / 6 : ℝ) * ∑ i, cliffordItemScore S κ L first second ψ i decode := by
  let f (p : Fin 6 × cvqcPrivate2_ItemCoins) :=
    ((sourceTrial (cvqcPrivate2_splitItemCoins.symm p)).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  have h := cvqcPrivate2_mean_relabel cvqcPrivate2_splitItemCoins f
  simp only [f, Equiv.symm_apply_apply] at h
  unfold idealCliffordScore
  refine h.trans ((cvqcPrivate2_conditionalMean f).trans ?_)
  simp only [cliffordItemScore, f, Fintype.card_fin, Nat.cast_ofNat, one_div]

theorem cliffordItemScore_le_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (i : Fin 6) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    cliffordItemScore S κ L first second ψ i decode ≤ bornWeight ψ := by
  letI : Nonempty cvqcPrivate2_ItemCoins := ⟨(cvqcPrivate2_splitItemCoins (sampleSourceCoins 0 (fun i => i.elim0))).2⟩
  apply cvqcPrivate2_mean_le_constant
  intro x
  exact ((sourceTrial (cvqcPrivate2_splitItemCoins.symm (i, x))).questionSet (Question.frameWidth 9) decode).testScore_bounds S κ L first second ψ |>.2

theorem cliffordItemScore_chsh {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    cliffordItemScore S κ L first second ψ 4 decode = compiledCliffordChshScore S κ L first second ψ decode := by
  let f (p : Bool × Bool) := ((chsh 9 p.1 p.2).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  letI : Nonempty cvqcPrivate2_RemainingSourceCoins := ⟨(cvqcPrivate2_mainCoinSplit (sampleSourceCoins 0 (fun i => i.elim0))).2⟩
  have hItem (x : cvqcPrivate2_ItemCoins) :
      ((sourceTrial (cvqcPrivate2_splitItemCoins.symm (4, x))).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ = f x.1 := by
    have hi : (cvqcPrivate2_splitItemCoins.symm (4, x)).item = 4 := by
      rw [← cvqcPrivate2_splitItemCoins_item, Equiv.apply_symm_apply]
    rw [sourceTrial, cliffordTrial]
    simp only [hi]
    rfl
  simp only [cliffordItemScore, hItem]
  rw [cvqcPrivate2_mean_product_left f, Fintype.sum_prod_type]
  simp [f, compiledCliffordChshScore, Fintype.card_prod, one_div]

/-- A near-optimal global score forces every perfect-completeness item to
have small loss. The only slack comes from the compiled CHSH bound and sampling. -/
theorem cliffordItem_defect_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first second : RoundStep n)
    (ψ : QState n) (hψ : bornWeight ψ = 1) (η ε : ℝ) (hHide : CliffordChshHiding S κ L first second ψ η)
    (decode : RSPFirstDecoder)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤ sampledCliffordScore S κ L (bits + 120) first second ψ decode)
    (i : Fin 6) (hi : i ≠ 4) :
    1 - cliffordItemScore S κ L first second ψ i decode ≤
      6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2) := by
  classical
  let b (j : Fin 6) : ℝ := if j = 4 then (1 / 2 + Real.sqrt 2 / 4) + η / (4 * Real.sqrt 2) else 1
  let s (j : Fin 6) := cliffordItemScore S κ L first second ψ j decode
  have hb (j : Fin 6) : s j ≤ b j := by
    by_cases hj : j = 4
    · subst j
      change cliffordItemScore S κ L first second ψ 4 decode ≤ b 4
      rw [cliffordItemScore_chsh (decode := decode)]
      simpa [b] using compiledCliffordChshScore_le S κ L first second ψ hψ η hHide decode
    · simpa [s, b, hj, hψ] using cliffordItemScore_le_mass S κ L first second ψ j decode
  have hTotal : (∑ j : Fin 6, b j) = 5 + (1 / 2 + Real.sqrt 2 / 4) + η / (4 * Real.sqrt 2) := by
    rw [Fin.sum_univ_six]
    simp [b]
    ring
  have hSwitch := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).2
  rw [hψ, mul_one, idealCliffordScore_eq_items (decode := decode)] at hSwitch
  have hS : (22 + Real.sqrt 2) / 24 - ε ≤ (1 / 6 : ℝ) * (∑ j, s j) + ((2 : ℝ) ^ bits)⁻¹ :=
    hScore.trans ((sub_le_iff_le_add.mp hSwitch).trans_eq (add_comm _ _))
  have hSum := Finset.single_le_sum (f := fun j => b j - s j)
    (fun j _ => sub_nonneg.mpr (hb j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, hTotal] at hSum
  simp only [b, if_neg hi] at hSum
  linarith

/-- Each exact coin outcome of a perfect-completeness item has a loss at most
the item loss divided by that outcome's fixed probability. -/
theorem sourceTrial_defect_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first second : RoundStep n)
    (ψ : QState n) (hψ : bornWeight ψ = 1) (η ε : ℝ) (hHide : CliffordChshHiding S κ L first second ψ η)
    (decode : RSPFirstDecoder)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤ sampledCliffordScore S κ L (bits + 120) first second ψ decode)
    (c : SourceTestCoins) (hc : c.item ≠ 4) :
    1 - ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ ≤
      (sourceCoinCount : ℝ) * (6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2)) := by
  let e := cvqcPrivate2_splitItemCoins c
  let f (x : cvqcPrivate2_ItemCoins) :=
    ((sourceTrial (cvqcPrivate2_splitItemCoins.symm (c.item, x))).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  letI : Nonempty cvqcPrivate2_ItemCoins := ⟨e.2⟩
  have hF (x : cvqcPrivate2_ItemCoins) : f x ≤ 1 := by
    rw [← hψ]
    exact ((sourceTrial (cvqcPrivate2_splitItemCoins.symm (c.item, x))).questionSet _ decode).testScore_bounds S κ L first second ψ |>.2
  have hFirst : e.1 = c.item := rfl
  have hEq : cvqcPrivate2_splitItemCoins.symm (c.item, e.2) = c := by
    rw [← hFirst, Prod.eta, Equiv.symm_apply_apply]
  have hPoint := Finset.single_le_sum (f := fun x : cvqcPrivate2_ItemCoins => 1 - f x)
    (fun x _ => sub_nonneg.mpr (hF x)) (Finset.mem_univ e.2)
  have hCard : (Fintype.card cvqcPrivate2_ItemCoins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hSum : (∑ x : cvqcPrivate2_ItemCoins, (1 - f x)) =
      (Fintype.card cvqcPrivate2_ItemCoins : ℝ) * (1 - cliffordItemScore S κ L first second ψ c.item decode) := by
    simp only [cliffordItemScore, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hCard, one_mul]
  rw [hSum] at hPoint
  simp only [f, hEq] at hPoint
  have hItem := cliffordItem_defect_le S κ L bits first second ψ hψ η ε hHide decode hScore c.item hc
  have hNonneg : 0 ≤ 6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2) :=
    (sub_nonneg.mpr (hψ ▸ cliffordItemScore_le_mass S κ L first second ψ c.item decode)).trans hItem
  have hCount : (Fintype.card cvqcPrivate2_ItemCoins : ℝ) ≤ sourceCoinCount := by
    rw [sourceCoinCount_eq_card, Fintype.card_congr cvqcPrivate2_splitItemCoins]
    have hProd : Fintype.card (Fin 6 × cvqcPrivate2_ItemCoins) = 6 * Fintype.card cvqcPrivate2_ItemCoins := by
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [hProd]
    exact_mod_cast (show Fintype.card cvqcPrivate2_ItemCoins ≤ 6 * Fintype.card cvqcPrivate2_ItemCoins by omega)
  exact hPoint.trans ((mul_le_mul_of_nonneg_left hItem (by positivity)).trans
    (mul_le_mul_of_nonneg_right hCount hNonneg))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNChshCpaResources


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket

theorem sourcePacketLengths_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ (κ L : ℕ) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
        (m : Str), m.length = Question.frameWidth 9 →
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ keyCap.eval (κ + L) ∧
        (S.enc κ keys.1 m (List.ofFn e)).length ≤ cipherCap.eval (κ + L) := by
  obtain ⟨p, hp⟩ := hS.key_lengths_polynomial
  obtain ⟨q, hq⟩ := hS.encryption_length_polynomial
  refine ⟨p, q.comp (Polynomial.X + p + Polynomial.C (Question.frameWidth 9)), fun κ L g e m hLen => ?_⟩
  let keys := S.gen κ L (List.ofFn g)
  have hGen := hp κ L (List.ofFn g) List.length_ofFn
  change keys.1.length + keys.2.length ≤ p.eval (κ + L) at hGen
  have hEnc := hq κ keys.1 m (List.ofFn e) (by rw [List.length_ofFn, hLen])
  refine ⟨(Nat.le_add_left _ _).trans hGen, hEnc.trans ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact evalNat_monotone q (by omega)

theorem chshPacketLengths_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ (κ L : ℕ) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ keyCap.eval (κ + L) ∧
        (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)).length ≤ cipherCap.eval (κ + L) := by
  obtain ⟨p, q, h⟩ := sourcePacketLengths_polynomial hS
  exact ⟨p, q, fun κ L g e b => h κ L g e _ (chshFirstQuestion_length b)⟩

/-- Gate and wire allowance for the native two-round CHSH experiment. -/
def chshAdversarySizeBound {n : ℕ} (first second : RoundStep n) (prep : Layered n)
    (K C : ℕ) : ℕ :=
  2 * chshAdversaryWidth first K C + 2 * (K + C) + chshChallengeWidth +
    numInstr prep + chshDetectorGateBound first second K C + 1

/-- The same CPA budget suffices even if the prover returns no second report. -/
theorem cliffordChshHiding_native_of_budget {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (prep : Layered n) (K C : ℕ)
    (hCaps : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hBudget : (chshAdversarySizeBound first second prep K C : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    CliffordChshHiding S κ L first second (runLayered prep (zeroState n)) η := by
  cases hw : second.outW.head? with
  | none =>
    have hσ : 0 ≤ σ := (Nat.cast_nonneg _).trans hBudget
    let A : Prover := ⟨0, []⟩
    have hValid : A.Valid := by simp [A, Prover.Valid]
    have hSize : (A.size : ℝ) ≤ σ := by simpa [A, Prover.size] using hσ
    have hη : 0 ≤ η := (abs_nonneg _).trans (hSecure A hValid hSize)
    exact cliffordChshHiding_emptyReadout S κ L first second (List.head?_eq_none_iff.mp hw) _ hη
  | some wire =>
    have hNat : (chshAdversary first second wire prep K C).size ≤
        chshAdversarySizeBound first second prep K C := chshAdversary_size_le first second wire prep K C
    exact cliffordChshHiding_native S κ L first second wire hw prep K C hCaps σ η
      ((Nat.cast_le.mpr hNat).trans hBudget) hSecure

/-- For polynomial-sized native preparation and response circuits, the CHSH
part of the literal test has an explicit polynomial-size CPA adversary. -/
theorem sampledCliffordScore_of_indcpa {S : QFHEScheme} (hS : S.Efficient) :
    ∃ keyCap cipherCap : Polynomial ℕ,
      ∀ {n : ℕ} (κ L bits : ℕ) (first second : RoundStep n)
        (prep : Layered n) (σ η : ℝ)
        (decode : RSPFirstDecoder),
        let K := keyCap.eval (κ + L)
        let C := cipherCap.eval (κ + L)
        (chshAdversarySizeBound first second prep K C : ℝ) ≤ σ →
        (∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) →
        sampledCliffordScore S κ L (bits + 120) first second (runLayered prep (zeroState n)) decode ≤
          (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹ := by
  obtain ⟨keyCap, cipherCap, hCaps⟩ := chshPacketLengths_polynomial hS
  refine ⟨keyCap, cipherCap, ?_⟩
  intro n κ L bits first second prep σ η decode
  dsimp only
  intro hSize hSecure
  let K := keyCap.eval (κ + L)
  let C := cipherCap.eval (κ + L)
  let ψ := runLayered prep (zeroState n)
  have hMass : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hHide := cliffordChshHiding_native_of_budget S κ L first second prep K C (hCaps κ L) σ η hSize hSecure
  exact sampledCliffordScore_le S κ L bits first second ψ hMass η hHide decode

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNCompiledConsistencyLoss


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable abbrev fixedFirstState {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (ψ : QState n) :=
  compiledCHSHFirstState S κ L (T.first.fixedCode width).length first (T.first.fixedCode width) ψ

def decodedLabel {answers : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (r : CompiledCHSHRecord S κ L ℓ answers) (question : Str) (decode : RSPFirstDecoder) : Str :=
  compiledCHSHFirstLabel S κ L ℓ r question decode

theorem fixedTrial_score_records {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) :
    (T.questionSet width decode).testScore S κ L first second ψ =
      ∑ r : CompiledCHSHRecord S κ L (T.first.fixedCode width).length first.outW.length,
        selectedReportWeight second T.second.code
          (T.acceptsReport (decodedLabel S κ L (T.first.fixedCode width).length r (T.first.fixedCode width) decode))
          (fixedFirstState T S κ L width first ψ r) := by
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (T.first.fixedCode width).length)⁻¹
  have hc : 0 ≤ c := by positivity
  rw [fixedTrial_score_expand (decode := decode)]
  simp only [fixedTrialBranchScore, selectedReportWeight, decodedLabel, compiledCHSHFirstLabel, fixedFirstState, compiledCHSHFirstState,
    Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (T.first.fixedCode width) (List.ofFn e)
  let φ := project first.outW α (runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) ψ))
  let valid := T.acceptsReport (decode S keys.1 (T.first.fixedCode width) (tup [keys.2, ct]) (List.ofFn α)) (List.ofFn β)
  let mass (v : QState n) := bornWeight (project second.outW β
    (runLayered second.circ (loadX second.inW (padEnc T.second.code) v)))
  change c * (if valid then mass φ else 0) = if valid then mass (Complex.ofReal (Real.sqrt c) • φ) else 0
  cases valid
  · simp
  · exact (secondReport_smulSqrt second T.second.code φ β c hc).symm

/-- Every coarsening of the literal accepting predicate has disagreement mass
at most the loss of the original test. This includes malformed reports. -/
theorem fixedTrial_mismatch_defect_le {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) (agrees : Str → Str → Bool)
    (hCheck : ∀ a b, T.acceptsReport a b = true → agrees a b = true) :
    (∑ r : CompiledCHSHRecord S κ L (T.first.fixedCode width).length first.outW.length,
      let label := decodedLabel S κ L (T.first.fixedCode width).length r (T.first.fixedCode width) decode
      bornWeight ((1 - second.responseEffect T.second.code (agrees label)) *ᵥ
        fixedFirstState T S κ L width first ψ r)) ≤
      bornWeight ψ - (T.questionSet width decode).testScore S κ L first second ψ := by
  rw [fixedTrial_score_records, le_sub_iff_add_le]
  let ℓ := (T.first.fixedCode width).length
  let f (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := fixedFirstState T S κ L width first ψ r
  let lab (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r (T.first.fixedCode width) decode
  have hTotal : (∑ r, bornWeight (f r)) = bornWeight ψ :=
    compiledCHSHFirstState_sum S κ L ℓ first (T.first.fixedCode width) ψ
  rw [← hTotal, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  change bornWeight ((1 - second.responseEffect T.second.code (agrees (lab r))) *ᵥ f r) +
    selectedReportWeight second T.second.code (T.acceptsReport (lab r)) (f r) ≤ bornWeight (f r)
  let φ := runLayered second.circ (loadX second.inW (padEnc T.second.code) (f r))
  have hBorn : bornWeight φ = bornWeight (f r) :=
    (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
  rw [← hBorn, ← bornWeight_sum_project second.outW φ, second.responseConsistency_sq]
  unfold selectedReportWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro β _
  by_cases he : agrees (lab r) (List.ofFn β) = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, if_false, zero_add]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have he' := Bool.eq_false_of_not_eq_true he
    have hn := Bool.eq_false_of_not_eq_true fun h => he (hCheck _ _ h)
    simp [he', hn, φ]

/-- An accepting literal equality check forces agreement with the decrypted
first report, including when malformed strings are rejected by the length checks. -/
theorem fixedTrial_consistency_defect_le {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (hCheck : ∀ a b, T.acceptsReport a b = true → b.take T.second.answerBits = a.take T.first.answerBits) :
    (∑ r : CompiledCHSHRecord S κ L (T.first.fixedCode width).length first.outW.length,
      let label := decodedLabel S κ L (T.first.fixedCode width).length r (T.first.fixedCode width) decode
      bornWeight ((1 - second.responseEffect T.second.code
        (fun b => decide (b.take T.second.answerBits = label.take T.first.answerBits))) *ᵥ
        fixedFirstState T S κ L width first ψ r)) ≤
      bornWeight ψ - (T.questionSet width decode).testScore S κ L first second ψ := by
  exact fixedTrial_mismatch_defect_le T S κ L width first second ψ decode
    (fun a b => decide (b.take T.second.answerBits = a.take T.first.answerBits))
    (fun a b h => decide_eq_true (hCheck a b h))

/-- The literal Protocol 1 wrapper supplies the matching-answer defect used
in the compiled parity switching bound. -/
theorem wrappedConsistency_defect_le {n : ℕ} (T : Trial 9) (takeSecond : Bool) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) :
    let C := wrapConsistency T true takeSecond
    (∑ r : CompiledCHSHRecord S κ L (C.first.fixedCode width).length first.outW.length,
      let label := decodedLabel S κ L (C.first.fixedCode width).length r (C.first.fixedCode width) decode
      bornWeight ((1 - second.responseEffect C.second.code
        (fun b => decide (b.take C.second.answerBits = label.take C.first.answerBits))) *ᵥ
        fixedFirstState C S κ L width first ψ r)) ≤ bornWeight ψ - (C.questionSet width decode).testScore S κ L first second ψ := by
  apply fixedTrial_consistency_defect_le
  intro a b h
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp h.2).symm

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestSourceEvalPacket


set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms.Complexity NativeProgramEncoding

/-- The honest source circuit and interpreter bounds are public. The verifier
sends exactly the original two payload fields after this fixed header. -/
def header (n gates reports : ℕ) (C : COCircuit) : Str :=
  tup [unary n, unary gates, unary reports, C.code]

def compilerInput (n gates reports : ℕ) (C : COCircuit) (ek ct : Str) : Str :=
  header n gates reports C ++ tup [ek, ct]

theorem tupField_polytime {n : ℕ} (i : Fin n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (a : Fin n → Str), f (tup (List.ofFn a)) = a i := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractField_polytime i.val
  refine ⟨f, hf, fun a => ?_⟩
  let fields := List.ofFn a
  have hi : i.val < fields.length := by simp [fields]
  have hTake : (fields.take i.val).length = i.val := by simp [Nat.min_eq_left hi.le]
  have hSplit : fields = fields.take i.val ++ fields[i.val] :: fields.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change f (tup fields) = _
  conv_lhs => rw [hSplit]
  rw [tup, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  change f (tup (fields.take i.val) ++ selfDelim fields[i.val] ++ tup (fields.drop (i.val + 1))) = _
  rw [hs (fields.take i.val) hTake]
  simp [fields]

private theorem cvqcPrivate5_compilerInput_fields (n gates reports : ℕ) (C : COCircuit) (ek ct : Str) :
    compilerInput n gates reports C ek ct =
      tup (List.ofFn (![unary n, unary gates, unary reports, C.code, ek, ct] : Fin 6 → Str)) := by
  simp [compilerInput, header, tup, List.ofFn_succ, List.append_assoc]

/-- Parse the literal first verifier message and add its fixed code to the
compiler's classical evaluation input. The same transcript format is used for
both a test and a preparation. -/
theorem packetCompiler_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n gates reports : ℕ) (C : COCircuit) (ek ct : Str), (fits : (S.eval ek C.code ct).N ≤ n) →
      (S.eval ek C.code ct).circ.flatten.length ≤ gates → (S.eval ek C.code ct).outW.length ≤ reports →
      f (compilerInput n gates reports C ek ct) = rawEvalProgram n gates reports (S.eval ek C.code ct) fits := by
  choose field hField hf using (fun i : Fin 6 => tupField_polytime i)
  let evalArgs := fun w => tup [field 4 w, field 3 w, field 5 w]
  have hEvalArgs : PolyTimeComputable evalArgs := by
    apply UnaryTupleArithmetic.tuple_polytime [field 4, field 3, field 5]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply hField
  let pack := fun w => tup [field 0 w, field 1 w, field 2 w, evalArgs w]
  have hPack : PolyTimeComputable pack := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0, field 1, field 2, evalArgs]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hEvalArgs
  obtain ⟨build, hBuild, hs⟩ := schemeRawEvalProgram_polytime hS
  refine ⟨build ∘ pack, hBuild.comp hPack, fun n gates reports C ek ct fits hG hR => ?_⟩
  let a : Fin 6 → Str := ![unary n, unary gates, unary reports, C.code, ek, ct]
  change build (pack (compilerInput n gates reports C ek ct)) = _
  rw [cvqcPrivate5_compilerInput_fields]
  have hPacked : pack (tup (List.ofFn a)) = tup [unary n, unary gates, unary reports, tup [ek, C.code, ct]] := by
    simp only [pack, evalArgs, hf]
    rfl
  rw [hPacked, hs n gates reports ek C.code ct fits hG hR]

/-- An undersized evaluation leaves the EPR register in place and reports zeros. -/
abbrev dummyEval : EvalCircuit := ⟨0, [], []⟩

theorem dummyEval_program (n gates reports : ℕ) :
    rawEvalProgram n gates reports dummyEval (Nat.zero_le n) =
      List.replicate (gates * NativeProgramCode.recordWidth n + reports * n) false := by
  have hG : gateProgram ([] : List (Instr n)) gates =
      List.replicate (gates * NativeProgramCode.recordWidth n) false := by
    simp [gateProgram_ofFn, NativeProgramCode.slotCode, NativeProgramCode.record]
  have hR : readoutProgram ([] : List (Fin n)) reports = List.replicate (reports * n) false := by
    simp [readoutProgram_ofFn, NativeProgrammableReadout.address]
  change gateProgram ([] : List (Instr n)) gates ++ readoutProgram ([] : List (Fin n)) reports = _
  rw [hG, hR, List.replicate_add]

open UnaryTupleArithmetic in
/-- Use the empty native program when Eval cannot receive the full auxiliary
register. Selecting the fallback uses the two encoded unary widths. -/
theorem packetCompilerWithDummy_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n gates reports : ℕ) (C : COCircuit) (ek ct : Str), (fits : (S.eval ek C.code ct).N ≤ n) →
      (S.eval ek C.code ct).circ.flatten.length ≤ gates → (S.eval ek C.code ct).outW.length ≤ reports →
      f (compilerInput n gates reports C ek ct) =
        if (S.eval ek C.code ct).N < C.k then rawEvalProgram n gates reports dummyEval (Nat.zero_le n)
        else rawEvalProgram n gates reports (S.eval ek C.code ct) fits := by
  obtain ⟨normal, hNormal, hNSpec⟩ := packetCompiler_polytime hS
  obtain ⟨_, _, _, _, _, _, ⟨eval, hEval, hESpec⟩, _, _⟩ := hS
  choose field hField hFSpec using (fun i : Fin 6 => tupField_polytime i)
  obtain ⟨arity, hArity, hASpec⟩ := tupField_polytime (n := 5) 1
  obtain ⟨first, hFirst, hFstSpec⟩ := tupField_polytime (n := 3) 0
  let evalArgs := fun w => tup [field 4 w, field 3 w, field 5 w]
  have hEvalArgs : PolyTimeComputable evalArgs := by
    apply tuple_polytime [field 4, field 3, field 5]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply hField
  let bounds := fun w => tup [field 0 w, field 1 w, field 2 w]
  have hBounds : PolyTimeComputable bounds := by
    apply tuple_polytime [field 0, field 1, field 2]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply hField
  let compared := fun w => tup [first (eval (evalArgs w)), arity (field 3 w)]
  have hCompared : PolyTimeComputable compared :=
    (hFirst.comp (hEval.comp hEvalArgs)).tup2 (hArity.comp (hField 3))
  obtain ⟨guard, hGuard, hGSpec⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨count, hCount, hCSpec⟩ := add
    (mul (argument (1 : Fin 3)) (add (constant 5) (add (argument 0) (argument 0))))
    (mul (argument (2 : Fin 3)) (argument 0))
  obtain ⟨repeatBits, hRepeat, hRSpec⟩ := RepeatEmitter.repeatPayload_polytime
  obtain ⟨pick, hPick, hPSpec⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := TicketWordAssembly.affineField 1 0
  have hClose : PolyTimeComputable close := TicketWordAssembly.affineField_polytime 1 0
  have hc u : close (unary u) = encNat u := by simp [close, TicketWordAssembly.affineField_spec]
  let blank := fun w => repeatBits (close (count (bounds w)) ++ [false])
  have hFalse : PolyTimeComputable (fun _ : Str => [false]) := by
    convert StringTransducers.rewriteBits_polytime [false] [] (fun _ => []) using 1
    funext w
    simp [StringTransducers.rewriteBits]
  have hBlank : PolyTimeComputable blank := hRepeat.comp ((hClose.comp (hCount.comp hBounds)).append hFalse)
  refine ⟨fun w => pick (close (guard (compared w)) ++ tup [normal w, blank w]),
    hPick.comp ((hClose.comp (hGuard.comp hCompared)).append (hNormal.tup2 hBlank)), ?_⟩
  intro n gates reports C ek ct fits hG hR
  let E := S.eval ek C.code ct
  let w := compilerInput n gates reports C ek ct
  have hA : evalArgs w = tup [ek, C.code, ct] := by simp only [evalArgs, w, cvqcPrivate5_compilerInput_fields, hFSpec]; rfl
  have hB : bounds w = input (![n, gates, reports] : Fin 3 → ℕ) := by
    simp only [bounds, w, cvqcPrivate5_compilerInput_fields, hFSpec]
    rfl
  have hCW : field 3 w = C.code := by simp only [w, cvqcPrivate5_compilerInput_fields, hFSpec]; rfl
  have hAritySpec : arity C.code = unary C.k := by
    simpa [COCircuit.code, List.ofFn_succ] using
      hASpec (![unary C.N, unary C.k, wireList C.inW, encCirc C.circ, wireList C.outW] : Fin 5 → Str)
  have hEvalWidth : first E.encode = unary E.N := by
    simpa [EvalCircuit.encode, List.ofFn_succ] using
      hFstSpec (![unary E.N, encCirc E.circ, wireList E.outW] : Fin 3 → Str)
  have hCompare : compared w = input (![E.N, C.k] : Fin 2 → ℕ) := by
    change tup [first (eval (evalArgs w)), arity (field 3 w)] = _
    rw [hA, hCW, hAritySpec, show eval (tup [ek, C.code, ct]) = E.encode from hESpec .., hEvalWidth]
    rfl
  have hIndex : close (guard (compared w)) = encNat (if E.N < C.k then 1 else 0) := by
    rw [hCompare, hGSpec, hc]
    rfl
  have hBlankSpec : blank w = rawEvalProgram n gates reports dummyEval (Nat.zero_le n) := by
    change repeatBits (close (count (bounds w)) ++ [false]) = _
    rw [hB, hCSpec, hc, hRSpec, dummyEval_program]
    change (List.replicate (gates * NativeProgramCode.recordWidth n + reports * n)
      (List.replicate 1 false)).flatten = _
    simpa only [Nat.mul_one] using
      (List.flatten_replicate_replicate (n := gates * NativeProgramCode.recordWidth n + reports * n)
        (m := 1) (a := false))
  change pick (close (guard (compared w)) ++ tup [normal w, blank w]) = _
  rw [hIndex]
  by_cases h : E.N < C.k
  · change pick (encNat (if E.N < C.k then 1 else 0) ++ tup [normal w, blank w]) =
      if E.N < C.k then _ else _
    rw [if_pos h, if_pos h, ← hBlankSpec]
    simpa [tup, List.append_assoc] using hPSpec [normal w] (blank w) []
  · change pick (encNat (if E.N < C.k then 1 else 0) ++ tup [normal w, blank w]) =
      if E.N < C.k then _ else _
    rw [if_neg h, if_neg h, ← hNSpec n gates reports C ek ct fits hG hR]
    simpa [w, tup, List.append_assoc] using hPSpec [] (normal w) (selfDelim (blank w))

/-- Recover the variable-length encrypted answer from the fixed-width report
before passing it to the scheme's decryption algorithm. -/
theorem take_report (E : EvalCircuit) (reports : ℕ) (hReports : E.outW.length ≤ reports)
    (p : Fin E.N → Bool) :
    (List.ofFn (fun i : Fin reports => (E.outW[i.val]?.map p).getD false)).take E.outW.length =
      E.outW.map p := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hReports]
  · intro i hi hj
    have hIndex : i < E.outW.length := by simpa using hj
    simp only [List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hIndex,
      Option.map_some, Option.getD_some]

end QSampVerif.HonestSourceEval

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeWordMeasurement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

noncomputable section

private abbrev cvqcPrivate6_scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem cvqcPrivate6_scale_sq : cvqcPrivate6_scale * cvqcPrivate6_scale = 1 / 2 := by
  rw [← pow_two, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem cvqcPrivate6_hadamard_at {m : ℕ} (i : Fin m) (ψ : QState m) (x : Qubits m) :
    (Instr.h i).apply ψ x = cvqcPrivate6_scale * ψ (Function.update x i false) +
      answerSign (x i) * cvqcPrivate6_scale * ψ (Function.update x i true) := by
  cases h : x i <;> simp [Instr.apply, apply1, hMat, answerSign, h] <;> ring

/-- Read one native observable with a Hadamard probe. The reported control
and shared scratch must start in computational zero. -/
def wordMeasurement {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n)) : Layered m :=
  [[Instr.h L.control]] ++ L.circuit word ++ [[Instr.h L.control]]

theorem wordMeasurement_valid {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n)) :
    ∀ l ∈ wordMeasurement L word, LayerOk l := by
  intro l h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain rfl := List.mem_singleton.mp h
      exact List.pairwise_singleton _ _
    · exact L.circuit_valid word l h
  · obtain rfl := List.mem_singleton.mp h
    exact List.pairwise_singleton _ _

theorem embedRun_update {n m : ℕ} (e : Fin n ↪ Fin m) (w : List (Instr n)) (j : Fin m)
    (hOff : ∀ i, j ≠ e i) (ψ : QState m) (x : Qubits m) (bit : Bool) :
    runLayer (w.map (Steane.embedInstr e)) ψ (Function.update x j bit) =
      runLayer (w.map (Steane.embedInstr e)) (fun y => ψ (Function.update y j bit)) x := by
  let v : Layered n := [w]
  change runLayered (Steane.embedCircuit e v) ψ (Function.update x j bit) =
    runLayered (Steane.embedCircuit e v) (fun y => ψ (Function.update y j bit)) x
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply]
  have hRestrict : Function.update x j bit ∘ e = x ∘ e := by
    funext i
    exact Function.update_of_ne (hOff i).symm bit x
  rw [hRestrict]
  congr 2
  funext y
  congr 1
  funext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    rw [Steane.replaceBits_inside, Function.update_of_ne (hOff k).symm, Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ h]
    by_cases hi : i = j
    · subst i
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Steane.replaceBits_outside _ _ _ _ h]

private theorem cvqcPrivate6_embedRun_smul {n m : ℕ} (e : Fin n ↪ Fin m) (w : List (Instr n))
    (c : ℂ) (ψ : QState m) (x : Qubits m) :
    runLayer (w.map (Steane.embedInstr e)) (fun y => c * ψ y) x =
      c * runLayer (w.map (Steane.embedInstr e)) ψ x := by
  have h := Steane.runLayered_smul (Steane.embedCircuit e [w]) c ψ
  exact congrFun h x

/-- The recorded branch is exactly the sum/difference of the original vector
and the observable applied to it, divided by two. All other wires remain in
the corresponding spectator sector. -/
theorem wordMeasurement_run {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n))
    (ψ : QState m) (hControl : ∀ x, x L.control = true → ψ x = 0)
    (x : Qubits m) (hScratch : x L.scratch = false) :
    let y := Function.update x L.control false
    let reset := fun z => ψ (Function.update z L.control false)
    runLayered (wordMeasurement L word) ψ x =
      (ψ y + answerSign (x L.control) * runLayer (word.map (Steane.embedInstr L.data)) reset x) / 2 := by
  dsimp only
  let Hψ := (Instr.h L.control).apply ψ
  let C := L.circuit word
  let y₀ := Function.update x L.control false
  let y₁ := Function.update x L.control true
  let reset := fun z => ψ (Function.update z L.control false)
  have hH (y : Qubits m) : Hψ y = cvqcPrivate6_scale * reset y := by
    rw [show Hψ y = _ from cvqcPrivate6_hadamard_at _ _ _]
    have hz := hControl (Function.update y L.control true) (by simp)
    rw [hz, mul_zero, add_zero]
  have h0 : runLayered C Hψ y₀ = cvqcPrivate6_scale * ψ y₀ := by
    have h := L.run word Hψ y₀ (by
      change Function.update x L.control false L.scratch = false
      rw [Function.update_of_ne L.distinct.symm, hScratch])
    change runLayered C Hψ y₀ = _ at h
    rw [h, show y₀ L.control = false from Function.update_self .., if_neg Bool.false_ne_true, hH]
    change cvqcPrivate6_scale * ψ (Function.update y₀ L.control false) = _
    rw [show Function.update y₀ L.control false = y₀ from Function.update_idem ..]
  have h1 : runLayered C Hψ y₁ = cvqcPrivate6_scale * runLayer (word.map (Steane.embedInstr L.data)) reset x := by
    have h := L.run word Hψ y₁ (by
      change Function.update x L.control true L.scratch = false
      rw [Function.update_of_ne L.distinct.symm, hScratch])
    change runLayered C Hψ y₁ = _ at h
    rw [h, show y₁ L.control = true from Function.update_self .., if_pos rfl, funext hH,
      cvqcPrivate6_embedRun_smul, embedRun_update L.data word L.control L.controlOffData]
    have hReset : (fun z => reset (Function.update z L.control true)) = reset := by
      funext z
      unfold reset
      rw [Function.update_idem]
    rw [hReset]
  have hApp (u v : Layered m) (φ : QState m) : runLayered (u ++ v) φ = runLayered v (runLayered u φ) :=
    List.foldl_append ..
  rw [wordMeasurement, hApp, hApp]
  change (Instr.h L.control).apply (runLayered C Hψ) x = _
  rw [cvqcPrivate6_hadamard_at]
  change cvqcPrivate6_scale * runLayered C Hψ y₀ + answerSign (x L.control) * cvqcPrivate6_scale * runLayered C Hψ y₁ = _
  rw [h0, h1]
  linear_combination
    (ψ y₀ + answerSign (x L.control) * runLayer (word.map (Steane.embedInstr L.data)) reset x) * cvqcPrivate6_scale_sq

private theorem cvqcPrivate6_hadamard_clean_bit {m : ℕ} (u j : Fin m) (h : j ≠ u) (ψ : QState m)
    (hClean : ∀ x, x j = true → ψ x = 0) (x : Qubits m) (hx : x j = true) :
    (Instr.h u).apply ψ x = 0 := by
  rw [cvqcPrivate6_hadamard_at, hClean, hClean]
  · ring
  · rwa [Function.update_of_ne h]
  · rwa [Function.update_of_ne h]

theorem wordMeasurement_clean {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n))
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (x : Qubits m) (hx : x L.scratch = true) : runLayered (wordMeasurement L word) ψ x = 0 := by
  have hApp (u v : Layered m) (φ : QState m) : runLayered (u ++ v) φ = runLayered v (runLayered u φ) :=
    List.foldl_append ..
  rw [wordMeasurement, hApp, hApp]
  change (Instr.h L.control).apply (runLayered (L.circuit word) ((Instr.h L.control).apply ψ)) x = 0
  apply cvqcPrivate6_hadamard_clean_bit L.control L.scratch L.distinct.symm _ _ x hx
  intro y hy
  exact L.clean word _ (cvqcPrivate6_hadamard_clean_bit L.control L.scratch L.distinct.symm ψ hScratch) y hy

/-- Every unused report bit remains clean through an earlier word readout. -/
theorem wordMeasurement_clean_other {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n))
    (j : Fin m) (hControl : j ≠ L.control) (hOff : ∀ i, j ≠ L.data i) (ψ : QState m)
    (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hReport : ∀ x, x L.control = true → ψ x = 0) (hClean : ∀ x, x j = true → ψ x = 0)
    (x : Qubits m) (hx : x j = true) : runLayered (wordMeasurement L word) ψ x = 0 := by
  by_cases hs : x L.scratch = false
  · rw [wordMeasurement_run L word ψ hReport x hs]
    have hZero : ψ (Function.update x L.control false) = 0 := hClean _ (by rwa [Function.update_of_ne hControl])
    let reset := fun z => ψ (Function.update z L.control false)
    have hLayer : runLayer (word.map (Steane.embedInstr L.data)) reset x = 0 := by
      change runLayered (Steane.embedCircuit L.data [word]) reset x = 0
      rw [Steane.runEmbedded_apply]
      have hFiber : (fun y => reset (Steane.replaceBits L.data x y)) = fun _ => 0 := by
        funext y
        apply hClean
        rw [Function.update_of_ne hControl, Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => hOff i hi.symm)]
        exact hx
      rw [hFiber, Steane.runLayered_zero]
    rw [hZero, hLayer]
    simp
  · exact wordMeasurement_clean L word ψ hScratch x (Bool.eq_true_of_not_eq_false hs)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeObservables


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

abbrev observableWidth : ℕ := 12

def sourceData : Fin 9 ↪ Fin observableWidth := Fin.castLEEmb (by decide)

def conjugationWire : Fin observableWidth := 9

def squareWire : Fin observableWidth := 10

def conjugationScratch : Fin observableWidth := 11

private def cvqcPrivate7_zWord {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i]

/-- Rotate into the appropriate basis, apply the sign of its outcome, and
undo the rotation. -/
def axisReflection {n : ℕ} (i : Fin n) (w : Axis) : List (Instr n) :=
  bobAxisWord i w ++ cvqcPrivate7_zWord i ++ (bobAxisWord i w).reverse.flatMap inverseInstruction

private theorem cvqcPrivate7_zWord_run {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate7_zWord i) ψ x = answerSign (x i) * ψ x := by
  have hUpdate := Function.update_eq_self i x
  cases hi : x i <;> simp only [hi] at hUpdate
  all_goals simp [cvqcPrivate7_zWord, runLayer, Instr.apply, apply1, sMat, hi, answerSign, hUpdate, ← mul_assoc, Complex.I_sq]

theorem axisReflection_run {n : ℕ} (i : Fin n) (w : Axis) (ψ : QState n) :
    runLayer (axisReflection i w) ψ = runLayered (inverseNativeCircuit [bobAxisWord i w])
      (fun x => answerSign (x i) * apply1 (bobLocalMeasurement w) i ψ x) := by
  have hApp (a b : List (Instr n)) (φ : QState n) : runLayer (a ++ b) φ = runLayer b (runLayer a φ) :=
    List.foldl_append ..
  rw [axisReflection, hApp, hApp, bobAxisWord_run, inverseNativeCircuit, singletonLayers_run]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  change runLayer ((bobAxisWord i w).reverse.flatMap inverseInstruction)
      (runLayer (cvqcPrivate7_zWord i) (apply1 (bobLocalMeasurement w) i ψ)) =
    runLayer ((bobAxisWord i w).reverse.flatMap inverseInstruction)
      (fun x => answerSign (x i) * apply1 (bobLocalMeasurement w) i ψ x)
  exact congrArg (runLayer ((bobAxisWord i w).reverse.flatMap inverseInstruction)) (funext (cvqcPrivate7_zWord_run _ _))

/-- Parities act on the nine source data positions alone. -/
def parityWord (label : ParityLabel 9) : List (Instr 9) :=
  ((List.finRange 9).filter label.2).flatMap (fun i => axisReflection i (axes label.1 i))

def conjugationControl : ControlledWordLayout 9 observableWidth where
  data := sourceData
  control := conjugationWire
  scratch := conjugationScratch
  controlOffData i := by
    intro h
    have he := congrArg Fin.val h
    change 9 = i.val at he
    have hi := i.isLt
    omega
  scratchOffData i := by
    intro h
    have he := congrArg Fin.val h
    change 11 = i.val at he
    have hi := i.isLt
    omega
  distinct := by decide

/-- Native realization of the five classes of small HN observable labels.
The conjugation flag controls the choice between its two parity words. -/
def smallWord : Small 9 → List (Instr observableWidth)
  | .parity p => (parityWord p).map (Steane.embedInstr sourceData)
  | .productX p => (parityWord p).map (Steane.embedInstr sourceData) ++ [.x conjugationWire]
  | .conjugate a b =>
    [.x conjugationWire] ++ (conjugationControl.circuit (parityWord a)).flatten ++
      [.x conjugationWire] ++ (conjugationControl.circuit (parityWord b)).flatten
  | .auxiliaryX => [.x conjugationWire]
  | .auxiliaryZ => cvqcPrivate7_zWord conjugationWire

/-- The completion of a Magic Square uses an independent qubit for its
second anticommuting pair. Rows and columns use the paper's cell indexing. -/
def squareWord (a b : Small 9) (row col : Fin 3) : List (Instr observableWidth) :=
  let A := smallWord a
  let B := smallWord b
  let X := [Instr.x squareWire]
  let Z := cvqcPrivate7_zWord squareWire
  (![![X, A, X ++ A],
      ![B, Z, B ++ Z],
      ![X ++ B, A ++ Z, (X ++ B) ++ (A ++ Z)]] : Fin 3 → Fin 3 → List (Instr observableWidth)) row col

@[simp] theorem squareWord_A (a b : Small 9) : squareWord a b 0 1 = smallWord a := rfl
@[simp] theorem squareWord_B (a b : Small 9) : squareWord a b 1 0 = smallWord b := rfl

def observableWord : Observable 9 → List (Instr observableWidth)
  | .small q => smallWord q
  | .magic a b row col => squareWord a b row col

/-- Placement of all nine output slots, the two auxiliary Bell halves,
and the two scratch wires of the fixed second response. -/
structure ObservableLayout (m : ℕ) where
  data : Fin observableWidth ↪ Fin m
  report : Fin 9 ↪ Fin m
  scratch : Fin m
  reportOffData : ∀ i j, report i ≠ data j
  scratchOffData : ∀ i, scratch ≠ data i
  scratchOffReport : ∀ i, scratch ≠ report i

def ObservableLayout.basisLayout {m : ℕ} (L : ObservableLayout m) : BasisLayout m where
  data := sourceData.trans L.data
  report := L.report
  disjoint := fun i j h => L.reportOffData j (sourceData i) h.symm

def ObservableLayout.slot {m : ℕ} (L : ObservableLayout m) (i : Fin 9) : ControlledWordLayout observableWidth m where
  data := L.data
  control := L.report i
  scratch := L.scratch
  controlOffData := L.reportOffData i
  scratchOffData := L.scratchOffData
  distinct := (L.scratchOffReport i).symm

/-- Deposit an ordered list of observable outcomes in the initial report
slots. Each slot receives its own coherent Hadamard probe. -/
def jointCircuit {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9)) (h : qs.length ≤ 9) : Layered m :=
  (List.finRange qs.length).flatMap fun i => wordMeasurement (L.slot (Fin.castLEEmb h i))
    (observableWord (qs.get i))

theorem jointCircuit_valid {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9))
    (h : qs.length ≤ 9) : ∀ l ∈ jointCircuit L qs h, LayerOk l := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  exact wordMeasurement_valid _ _ _ hi

def questionCircuit {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) : Layered m :=
  match q with
  | .basis b => basisCircuit L.basisLayout b
  | .bell shifted => bellCircuit L.basisLayout shifted
  | .small q => jointCircuit L [q] (by simp)
  | .joint qs => jointCircuit L qs h

theorem questionCircuit_valid {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) :
    ∀ l ∈ questionCircuit L q h, LayerOk l := by
  cases q
  · exact basisCircuit_valid _ _
  · exact jointCircuit_valid _ _ _
  · exact jointCircuit_valid _ _ _
  · exact bellCircuit_valid _ _

/-- An instantiated second question always reports on the same nine wires. -/
def fixedSecondStep {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) : RoundStep m where
  inW := []
  circ := questionCircuit L q h
  outW := List.ofFn L.report

theorem fixedSecondStep_valid {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) :
    (fixedSecondStep L q h).inW.Nodup ∧ (fixedSecondStep L q h).outW.Nodup ∧
      ∀ l ∈ (fixedSecondStep L q h).circ, LayerOk l :=
  ⟨List.nodup_nil, List.nodup_ofFn_ofInjective L.report.injective, questionCircuit_valid _ _ _⟩

@[simp] theorem fixedSecondStep_width {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) :
    (fixedSecondStep L q h).outW.length = 9 :=
  List.length_ofFn

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeJointMeasurement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

noncomputable section

/-- Action of a coherent plus/minus reporter, including the clean-scratch
side condition on all amplitude sectors. -/
def wordResponse {m n : ℕ} (L : ControlledWordLayout n m) (w : List (Instr n))
    (ψ : QState m) : QState m :=
  fun x =>
    if x L.scratch then 0 else
      let reset := fun z => ψ (Function.update z L.control false)
      (reset x + answerSign (x L.control) * runLayer (w.map (Steane.embedInstr L.data)) reset x) / 2

theorem wordMeasurement_eq_response {m n : ℕ} (L : ControlledWordLayout n m) (w : List (Instr n))
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hReport : ∀ x, x L.control = true → ψ x = 0) :
    runLayered (wordMeasurement L w) ψ = wordResponse L w ψ := by
  funext x
  cases hx : x L.scratch
  · have h := wordMeasurement_run L w ψ hReport x hx
    simpa only [wordResponse, hx, Bool.false_eq_true, if_false] using h
  · have h := wordMeasurement_clean L w ψ hScratch x hx
    simpa only [wordResponse, hx, if_true] using h

structure ReportJob where
  position : Fin 9
  word : List (Instr observableWidth)

def plannedJobs (qs : List (Observable 9)) (h : qs.length ≤ 9) : List ReportJob :=
  List.ofFn (fun i : Fin qs.length => ⟨Fin.castLEEmb h i, observableWord (qs.get i)⟩)

theorem plannedJobs_order (qs : List (Observable 9)) (h : qs.length ≤ 9) :
    (plannedJobs qs h).map ReportJob.position = List.ofFn (Fin.castLEEmb h) := by
  simp [plannedJobs, List.map_ofFn, Function.comp_def]

private def cvqcPrivate8_executeJobs {m : ℕ} (L : ObservableLayout m) (jobs : List ReportJob) : Layered m :=
  jobs.flatMap (fun j => wordMeasurement (L.slot j.position) j.word)

private theorem cvqcPrivate8_executeJobs_run {m : ℕ} (L : ObservableLayout m) (jobs : List ReportJob)
    (hPos : (jobs.map ReportJob.position).Nodup) (ψ : QState m)
    (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ j ∈ jobs, ∀ x, x (L.report j.position) = true → ψ x = 0) :
    runLayered (cvqcPrivate8_executeJobs L jobs) ψ =
      jobs.foldl (fun v j => wordResponse (L.slot j.position) j.word v) ψ := by
  induction jobs generalizing ψ with
  | nil => rfl
  | cons j jobs ih =>
    let U := wordMeasurement (L.slot j.position) j.word
    let v := runLayered U ψ
    have hApp : runLayered (cvqcPrivate8_executeJobs L (j :: jobs)) ψ = runLayered (cvqcPrivate8_executeJobs L jobs) v :=
      List.foldl_append ..
    have hPos' := List.nodup_cons.mp hPos
    have hScratch' : ∀ x, x L.scratch = true → v x = 0 :=
      wordMeasurement_clean (L.slot j.position) j.word ψ hScratch
    have hThis : ∀ x, x (L.slot j.position).control = true → ψ x = 0 := hClean j (by simp)
    have hFresh (k : ReportJob) (hk : k ∈ jobs) : ∀ x, x (L.report k.position) = true → v x = 0 := by
      have hDiff : L.report k.position ≠ L.report j.position := by
        intro h
        exact hPos'.1 (List.mem_map.mpr ⟨k, hk, L.report.injective h⟩)
      exact wordMeasurement_clean_other (L.slot j.position) j.word _ hDiff (L.reportOffData k.position)
        ψ hScratch hThis (hClean k (List.mem_cons_of_mem _ hk))
    have hV : v = wordResponse (L.slot j.position) j.word ψ :=
      wordMeasurement_eq_response (L.slot j.position) j.word ψ hScratch hThis
    rw [hApp, ih hPos'.2 v hScratch' hFresh, hV]
    rfl

private theorem cvqcPrivate8_executeJobs_clean {m : ℕ} (L : ObservableLayout m) (jobs : List ReportJob)
    (hPos : (jobs.map ReportJob.position).Nodup) (i : Fin 9) (hi : i ∉ jobs.map ReportJob.position) (ψ : QState m)
    (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ j ∈ jobs, ∀ x, x (L.report j.position) = true → ψ x = 0)
    (hUnused : ∀ x, x (L.report i) = true → ψ x = 0) (x : Qubits m) (hx : x (L.report i) = true) :
    runLayered (cvqcPrivate8_executeJobs L jobs) ψ x = 0 := by
  induction jobs generalizing ψ with
  | nil => exact hUnused x hx
  | cons j jobs ih =>
    let U := wordMeasurement (L.slot j.position) j.word
    let v := runLayered U ψ
    have hApp : runLayered (cvqcPrivate8_executeJobs L (j :: jobs)) ψ = runLayered (cvqcPrivate8_executeJobs L jobs) v :=
      List.foldl_append ..
    rw [hApp]
    have hPos' := List.nodup_cons.mp hPos
    have hScratch' : ∀ x, x L.scratch = true → v x = 0 :=
      wordMeasurement_clean (L.slot j.position) j.word ψ hScratch
    have hj (k : Fin 9) (hk : k ≠ j.position) (hZero : ∀ x, x (L.report k) = true → ψ x = 0) :
        ∀ x, x (L.report k) = true → v x = 0 := by
      have hDistinct : L.report k ≠ (L.slot j.position).control := fun h => hk (L.report.injective h)
      exact wordMeasurement_clean_other (L.slot j.position) j.word _ hDistinct
        (L.reportOffData k) ψ hScratch (hClean j (by simp)) hZero
    have hFuture (k : ReportJob) (hk : k ∈ jobs) : ∀ x, x (L.report k.position) = true → v x = 0 := by
      exact hj k.position (fun he => hPos'.1 (List.mem_map.mpr ⟨k, hk, he⟩))
        (hClean k (List.mem_cons_of_mem _ hk))
    refine ih hPos'.2 (fun h => hi (List.mem_cons_of_mem _ h)) v hScratch' hFuture ?_
    exact hj i (fun h => hi (List.mem_cons.mpr (Or.inl h))) hUnused

/-- Joint native measurements compose the exact outcome instruments in
the literal question order on the first report slots. -/
theorem jointCircuit_run {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9)) (h : qs.length ≤ 9)
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ x i, x (L.report i) = true → ψ x = 0) :
    runLayered (jointCircuit L qs h) ψ =
      (plannedJobs qs h).foldl (fun v j => wordResponse (L.slot j.position) j.word v) ψ := by
  have hCircuit : jointCircuit L qs h = cvqcPrivate8_executeJobs L (plannedJobs qs h) := by
    simp only [jointCircuit, cvqcPrivate8_executeJobs, plannedJobs, List.ofFn_eq_map, List.flatMap_map]
  rw [hCircuit]
  exact cvqcPrivate8_executeJobs_run L _ (by rw [plannedJobs_order]; exact List.nodup_ofFn_ofInjective (Fin.castLEEmb h).injective)
    ψ hScratch (fun j _ x hx => hClean x j.position hx)

/-- All unused fixed-width report slots remain zero after a joint measurement. -/
theorem jointCircuit_tail_zero {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9)) (h : qs.length ≤ 9)
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ x i, x (L.report i) = true → ψ x = 0) (x : Qubits m)
    (i : Fin 9) (hi : qs.length ≤ i.val) (hx : x (L.report i) = true) :
    runLayered (jointCircuit L qs h) ψ x = 0 := by
  have hCircuit : jointCircuit L qs h = cvqcPrivate8_executeJobs L (plannedJobs qs h) := by
    simp only [jointCircuit, cvqcPrivate8_executeJobs, plannedJobs, List.ofFn_eq_map, List.flatMap_map]
  rw [hCircuit]
  have hPos : ((plannedJobs qs h).map ReportJob.position).Nodup := by
    rw [plannedJobs_order]
    exact List.nodup_ofFn_ofInjective (Fin.castLEEmb h).injective
  refine cvqcPrivate8_executeJobs_clean L _ hPos i ?_ ψ hScratch (fun j _ x hj => hClean x j.position hj)
    (fun x hx => hClean x i hx) x hx
  rw [plannedJobs_order]
  intro hm
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
  have he := congrArg Fin.val hj
  change j.val = i.val at he
  have hJ := j.isLt
  omega

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationAlgebra


set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def cvqcPrivate9_stackControlProjections (P Q : Matrix I I ℂ) : Matrix (Bool × I) I ℂ :=
  fun b j => if b.1 then Q b.2 j else P b.2 j

/-- Squared state norm separates exactly across the two complementary
control projections, with no loss from a triangle inequality. -/
theorem bornWeight_control_projection_split (P Q : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (x : I → ℂ) :
    bornWeight (P *ᵥ x) + bornWeight (Q *ᵥ x) = bornWeight x := by
  let E := cvqcPrivate9_stackControlProjections P Q
  have hE : Eᴴ * E = Pᴴ * P + Qᴴ * Q := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,Fintype.sum_prod_type,
      Fintype.sum_bool,E,cvqcPrivate9_stackControlProjections,Bool.false_eq_true,if_false,if_true,add_comm]
  rw [hP,hQ,hPP,hQQ,hSum] at hE
  have hWeight := bornWeight_isometry E hE x
  unfold bornWeight at hWeight ⊢
  simpa only [Matrix.mulVec, dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,E,cvqcPrivate9_stackControlProjections,
    Bool.false_eq_true,if_false,if_true,add_comm] using hWeight

private theorem cvqcPrivate9_complementary_projection_multiply_zero (P Q : Matrix I I ℂ) (hPP : P * P = P)
    (hSum : P + Q = 1) : P * Q = 0 ∧ Q * P = 0 := by
  have hEq : Q = 1 - P := by rw [← hSum]; abel
  rw [hEq,Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul,hPP,sub_self]
  exact ⟨rfl,rfl⟩

/-- The two projected conjugation defects contribute orthogonal Born masses
when they are combined into the control-block residual in (4.13). -/
theorem bornWeight_control_projection_mix (P Q : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (x y : I → ℂ) :
    bornWeight (P *ᵥ x + Q *ᵥ y) = bornWeight (P *ᵥ x) + bornWeight (Q *ᵥ y) := by
  obtain ⟨hPQ,hQP⟩ := cvqcPrivate9_complementary_projection_multiply_zero P Q hPP hSum
  have h := bornWeight_control_projection_split P Q hP hQ hPP hQQ hSum (P *ᵥ x + Q *ᵥ y)
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hPP,hQQ,hPQ,hQP,Matrix.zero_mulVec,add_zero,zero_add] at h
  exact h.symm

private theorem cvqcPrivate9_insert_conjugating_reflection (R P D E : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (hIntertwine : R * D = E * R) (ψ : I → ℂ) :
    bornWeight ((P * D) *ᵥ ψ) ≤
      2 * bornWeight ((P * E) *ᵥ (R *ᵥ ψ)) + 2 * bornWeight (((R * P - P * R) * D) *ᵥ ψ) := by
  have hMatrix : R * (P * D) = (P * E) * R + (R * P - P * R) * D := by
    calc
      _ = P * (R * D) + (R * P - P * R) * D := by noncomm_ring
      _ = _ := by rw [hIntertwine,Matrix.mul_assoc]
  have hVec : R *ᵥ ((P * D) *ᵥ ψ) = ((P * E) *ᵥ (R *ᵥ ψ)) + (((R * P - P * R) * D) *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec,hMatrix,Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  exact (bornWeight_isometry R hR _).symm.trans_le (by rw [hVec]; exact bornWeight_add_le _ _)

/-- The action Born weight summed over the original subnormalized report
branches of a state family. -/
noncomputable def familyBornWeight {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) : ℝ :=
  ∑ j, bornWeight (M *ᵥ ψ j)

omit [DecidableEq I] in
private theorem cvqcPrivate9_familyBornWeight_nonneg {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    0 ≤ familyBornWeight M ψ := by
  unfold familyBornWeight bornWeight
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem cvqcPrivate9_family_projection_split {J : Type*} [Fintype J] (P Q M : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (ψ : J → I → ℂ) :
    familyBornWeight (P * M) ψ + familyBornWeight (Q * M) ψ = familyBornWeight M ψ := by
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mulVec_mulVec] using
    bornWeight_control_projection_split P Q hP hQ hPP hQQ hSum (M *ᵥ ψ j)

private theorem cvqcPrivate9_family_projection_mix {J : Type*} [Fintype J] (P Q M N : Matrix I I ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hSum : P + Q = 1) (ψ : J → I → ℂ) :
    familyBornWeight (P * M + Q * N) ψ = familyBornWeight (P * M) ψ + familyBornWeight (Q * N) ψ := by
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mulVec_mulVec,← Matrix.add_mulVec] using
    bornWeight_control_projection_mix P Q hP hQ hPP hQQ hSum (M *ᵥ ψ j) (N *ᵥ ψ j)

omit [DecidableEq I] in
private theorem cvqcPrivate9_familyBornWeight_neg {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (-M) ψ = familyBornWeight M ψ := by
  simp [familyBornWeight,bornWeight,Matrix.neg_mulVec,Pi.neg_apply,norm_neg]

private theorem cvqcPrivate9_insert_conjugating_reflection_family {J : Type*} [Fintype J] (R P D E : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (hIntertwine : R * D = E * R) (ψ : J → I → ℂ) :
    familyBornWeight (P * D) ψ ≤
      2 * familyBornWeight ((P * E) * R) ψ + 2 * familyBornWeight ((R * P - P * R) * D) ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Matrix.mulVec_mulVec] using cvqcPrivate9_insert_conjugating_reflection R P D E hR hIntertwine (ψ j)

/-- HN Lemma 4.9's final bounds with switched estimates on the same full raw
family as the compiled consistency and cryptographic switching arguments. -/
theorem conjugation_relations_from_projected_family {J : Type*} [Fintype J] (A B R P₀ P₁ : Matrix I I ℂ)
    (hR : Rᴴ = R) (hRR : R * R = 1)
    (hP₀ : P₀ᴴ = P₀) (hP₁ : P₁ᴴ = P₁)
    (hP₀₂ : P₀ * P₀ = P₀) (hP₁₂ : P₁ * P₁ = P₁) (hSum : P₀ + P₁ = 1)
    (ψ : J → I → ℂ) (projected switch₀ switch₁ commute₀ commute₁ : ℝ)
    (hProj : familyBornWeight (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) ψ ≤ projected)
    (hSwitch₀ : familyBornWeight ((P₀ * (A * R - R * B)) * R) ψ ≤
      2 * familyBornWeight (P₀ * (A * R - R * B)) ψ + switch₀)
    (hSwitch₁ : familyBornWeight ((P₁ * (R * A - B * R)) * R) ψ ≤
      2 * familyBornWeight (P₁ * (R * A - B * R)) ψ + switch₁)
    (hCommute₀ : familyBornWeight ((R * P₀ - P₀ * R) * (R * A - B * R)) ψ ≤ commute₀)
    (hCommute₁ : familyBornWeight ((R * P₁ - P₁ * R) * (A * R - R * B)) ψ ≤ commute₁) :
    familyBornWeight (R * A - B * R) ψ ≤ 4 * projected + 2 * switch₀ + 2 * commute₀ ∧
    familyBornWeight (A * R - R * B) ψ ≤ 4 * projected + 2 * switch₁ + 2 * commute₁ := by
  let D := R * A - B * R
  let E := A * R - R * B
  have hIso : Rᴴ * R = 1 := by rw [hR,hRR]
  have hFlip₀ : R * D = E * R := by
    simp only [D,E,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hRR,one_mul]
    rw [Matrix.mul_assoc A R R,hRR,mul_one]
  have hFlip₁ : R * E = D * R := by
    simp only [D,E,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hRR,mul_one]
    rw [← Matrix.mul_assoc R R B,hRR,one_mul]
  have hNeg : P₀ * (R * B - A * R) = -(P₀ * E) := by simp only [E,Matrix.mul_sub,neg_sub]
  change familyBornWeight (P₀ * (R * B - A * R) + P₁ * D) ψ ≤ projected at hProj
  rw [cvqcPrivate9_family_projection_mix P₀ P₁ _ D hP₀ hP₁ hP₀₂ hP₁₂ hSum,hNeg,cvqcPrivate9_familyBornWeight_neg] at hProj
  have hMissing₀ := cvqcPrivate9_insert_conjugating_reflection_family R P₀ D E hIso hFlip₀ ψ
  have hMissing₁ := cvqcPrivate9_insert_conjugating_reflection_family R P₁ E D hIso hFlip₁ ψ
  have hFull₀ := cvqcPrivate9_family_projection_split P₀ P₁ D hP₀ hP₁ hP₀₂ hP₁₂ hSum ψ
  have hFull₁ := cvqcPrivate9_family_projection_split P₀ P₁ E hP₀ hP₁ hP₀₂ hP₁₂ hSum ψ
  have h₀ := cvqcPrivate9_familyBornWeight_nonneg (P₀ * E) ψ
  have h₁ := cvqcPrivate9_familyBornWeight_nonneg (P₁ * D) ψ
  change familyBornWeight ((P₀ * E) * R) ψ ≤ 2 * familyBornWeight (P₀ * E) ψ + switch₀ at hSwitch₀
  change familyBornWeight ((P₁ * D) * R) ψ ≤ 2 * familyBornWeight (P₁ * D) ψ + switch₁ at hSwitch₁
  change familyBornWeight ((R * P₀ - P₀ * R) * D) ψ ≤ commute₀ at hCommute₀
  change familyBornWeight ((R * P₁ - P₁ * R) * E) ψ ≤ commute₁ at hCommute₁
  change familyBornWeight D ψ ≤ _ ∧ familyBornWeight E ψ ≤ _
  constructor <;> linarith

/-- The final, state-dependent algebra in HN Lemma 4.9. The aggregate
projected residual is (4.13). The separate right-insertion comparison and
commutation errors are left as explicit hypotheses so the theorem can use
any checked compiled switching bounds. -/
theorem conjugation_relations_from_projected_blocks (A B R P₀ P₁ : Matrix I I ℂ)
    (hR : Rᴴ = R) (hRR : R * R = 1)
    (hP₀ : P₀ᴴ = P₀) (hP₁ : P₁ᴴ = P₁)
    (hP₀₂ : P₀ * P₀ = P₀) (hP₁₂ : P₁ * P₁ = P₁) (hSum : P₀ + P₁ = 1)
    (ψ : I → ℂ) (projected switch₀ switch₁ commute₀ commute₁ : ℝ)
    (hProj : bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ ψ) ≤ projected)
    (hSwitch₀ : bornWeight ((P₀ * (A * R - R * B)) *ᵥ (R *ᵥ ψ)) ≤
      2 * bornWeight ((P₀ * (A * R - R * B)) *ᵥ ψ) + switch₀)
    (hSwitch₁ : bornWeight ((P₁ * (R * A - B * R)) *ᵥ (R *ᵥ ψ)) ≤
      2 * bornWeight ((P₁ * (R * A - B * R)) *ᵥ ψ) + switch₁)
    (hCommute₀ : bornWeight (((R * P₀ - P₀ * R) * (R * A - B * R)) *ᵥ ψ) ≤ commute₀)
    (hCommute₁ : bornWeight (((R * P₁ - P₁ * R) * (A * R - R * B)) *ᵥ ψ) ≤ commute₁) :
    bornWeight ((R * A - B * R) *ᵥ ψ) ≤ 4 * projected + 2 * switch₀ + 2 * commute₀ ∧
    bornWeight ((A * R - R * B) *ᵥ ψ) ≤ 4 * projected + 2 * switch₁ + 2 * commute₁ := by
  let φ (_ : Unit) := ψ
  have h := conjugation_relations_from_projected_family A B R P₀ P₁ hR hRR hP₀ hP₁ hP₀₂ hP₁₂ hSum
    φ projected switch₀ switch₁ commute₀ commute₁
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ] using hProj)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ,← Matrix.mulVec_mulVec] using hSwitch₀)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ,← Matrix.mulVec_mulVec] using hSwitch₁)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ] using hCommute₀)
    (by simpa only [familyBornWeight,Fintype.sum_unique,φ] using hCommute₁)
  simpa only [familyBornWeight,Fintype.sum_unique,φ] using h

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNBellLocalCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable section

private abbrev cvqcPrivate10_scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem cvqcPrivate10_hMat_sign (x b : Bool) : hMat x b = answerSign (x && b) * cvqcPrivate10_scale := by
  cases x <;> cases b <;> simp [hMat, answerSign]

private theorem cvqcPrivate10_hadamard_sign (x b : Bool) : hadamard x b = answerSign (x && b) * cvqcPrivate10_scale := by
  cases x <;> cases b <;> simp [hadamard, answerSign, Complex.ofReal_inv]

private theorem cvqcPrivate10_bobX_sign (a b : Bool) :
    bobLocalMeasurement X a b = answerSign (a && b) * cvqcPrivate10_scale := by
  change (hadamard * gateT ^ (0 : ℕ)) (xor a false) b = _
  rw [Bool.xor_false, pow_zero, Matrix.mul_one, cvqcPrivate10_hadamard_sign]

private theorem cvqcPrivate10_bobZ_entry (a b : Bool) :
    bobLocalMeasurement Z a b = (1 : Matrix Bool Bool ℂ) a b := by
  change (1 : Matrix Bool Bool ℂ) (xor a false) b = _
  rw [Bool.xor_false]

private theorem cvqcPrivate10_phaseEntry (e : ℕ) (a b : Bool) :
    (hadamard * gateT ^ e) a b =
      (answerSign (a && b) * cvqcPrivate10_scale) * (if b then eighthRoot ^ e else 1) := by
  rw [gateT, Matrix.diagonal_pow, Matrix.mul_diagonal, cvqcPrivate10_hadamard_sign]
  cases b <;> simp [eighthRoot]

private theorem cvqcPrivate10_bobF_sign (a b : Bool) :
    bobLocalMeasurement F a b =
      (answerSign (!a && b) * cvqcPrivate10_scale) * (if b then eighthRoot else 1) := by
  change (hadamard * gateT ^ (1 : ℕ)) (xor a true) b = _
  simpa only [Bool.xor_true, pow_one] using cvqcPrivate10_phaseEntry 1 (!a) b

private theorem cvqcPrivate10_bobG_sign (a b : Bool) :
    bobLocalMeasurement G a b =
      (answerSign (!a && b) * cvqcPrivate10_scale) * (if b then eighthRoot ^ 3 else 1) := by
  change (hadamard * gateT ^ (3 : ℕ)) (xor a true) b = _
  simpa only [Bool.xor_true] using cvqcPrivate10_phaseEntry 3 (!a) b

/-- The local two-party EPR overlap on a Bell-tested edge. The conjugated
Bell operation is real, and its report order is XX followed by ZZ. -/
def bellPairOverlap (x z : Bool) (u v : Axis) (a b : Bool) : ℂ :=
  ∑ i : Bool, bobLocalMeasurement u a i * bobLocalMeasurement v b (xor z i) * hMat x i

theorem bellPairOverlap_X_zero (x z a b : Bool) (h : xor a b ≠ x) :
    bellPairOverlap x z X X a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [cvqcPrivate10_bobX_sign, cvqcPrivate10_hMat_sign, answerSign] at h ⊢

theorem bellPairOverlap_Z_zero (x z a b : Bool) (h : xor a b ≠ z) :
    bellPairOverlap x z Z Z a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [cvqcPrivate10_bobZ_entry, Matrix.one_apply] at h ⊢

private theorem cvqcPrivate10_bobY_sign (a b : Bool) :
    bobLocalMeasurement Y a b =
      (answerSign (!a && b) * cvqcPrivate10_scale) * (if b then Complex.I else 1) := by
  change (hadamard * gateT ^ (2 : ℕ)) (xor a true) b = _
  simpa only [Bool.xor_true, eighthRoot_sq] using cvqcPrivate10_phaseEntry 2 (!a) b

/-- On two Y tags the Bell reports predict YY with the minus sign:
`YY = -XX ZZ`. -/
theorem bellPairOverlap_Y_zero (x z a b : Bool) (h : xor a b ≠ !(xor x z)) :
    bellPairOverlap x z Y Y a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [cvqcPrivate10_bobY_sign, cvqcPrivate10_hMat_sign, answerSign] at h ⊢ <;>
    ring_nf <;> simp [Complex.I_sq]

/-- Odd ZZ outcomes impose the pure-G condition of the sign test. -/
theorem bellPairOverlap_GG_zero (x a b : Bool) (h : xor a b = xor x true) :
    bellPairOverlap x true G G a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases a <;> cases b <;>
    simp [cvqcPrivate10_bobG_sign, cvqcPrivate10_hMat_sign, answerSign] at h ⊢ <;> ring

/-- Even ZZ outcomes impose the mixed-axis condition at either orientation
of the alternating F/G labels. -/
theorem bellPairOverlap_GF_zero (x a b : Bool) (h : xor a b = x) :
    bellPairOverlap x false G F a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases a <;> cases b <;>
    simp [cvqcPrivate10_bobG_sign, cvqcPrivate10_bobF_sign, cvqcPrivate10_hMat_sign, answerSign] at h ⊢ <;>
    ring_nf <;> simp [eighthRoot_four]

theorem bellPairOverlap_FG_zero (x a b : Bool) (h : xor a b = x) :
    bellPairOverlap x false F G a b = 0 := by
  unfold bellPairOverlap at *
  have he : (∑ i : Bool, bobLocalMeasurement F a i * bobLocalMeasurement G b (xor false i) * hMat x i) =
      ∑ i : Bool, bobLocalMeasurement G b i * bobLocalMeasurement F a (xor false i) * hMat x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Bool.false_xor, mul_comm (bobLocalMeasurement F a i)]
  rw [he]
  exact bellPairOverlap_GF_zero x b a ((Bool.xor_comm b a).trans h)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationExpansion


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two half-projection switches use the tested anticommutator of the
control reflections, with signs fixed by the actual projection labels. -/
theorem conjugation_control_switch_exact (X Z P₀ P₁ : Matrix I I ℂ)
    (hSum : P₀ + P₁ = 1) (hZ : Z = P₀ - P₁) :
    (2 : ℂ) • (X * P₀ - P₁ * X) = X * Z + Z * X ∧
      (2 : ℂ) • (X * P₁ - P₀ * X) = -(X * Z + Z * X) := by
  have h₁ : P₁ = 1 - P₀ := by rw [← hSum]; abel
  constructor <;> rw [two_smul,hZ,h₁] <;> noncomm_ring

/-- A side commutator with either control projection is one signed half of
its commutator with the tested Z reflection. -/
theorem conjugation_control_commutator_exact (Y Z P₀ P₁ : Matrix I I ℂ)
    (hSum : P₀ + P₁ = 1) (hZ : Z = P₀ - P₁) :
    (2 : ℂ) • (Y * P₀ - P₀ * Y) = Y * Z - Z * Y ∧
      (2 : ℂ) • (Y * P₁ - P₁ * Y) = -(Y * Z - Z * Y) := by
  have h₁ : P₁ = 1 - P₀ := by rw [← hSum]; abel
  constructor <;> rw [two_smul,hZ,h₁] <;> noncomm_ring

/-- The terms incurred by replacing the characterized observables by
`R X` and `A P₀ + B P₁`, then commuting the control through each block. Each
summand is positioned on the side of the matching switched clause. -/
def conjugation_expansion_terms (U C A B R X P₀ P₁ : Matrix I I ℂ) : Fin 14 → Matrix I I ℂ :=
  let C₀ := A * P₀ + B * P₁
  let U₀ := R * X
  ![(U - U₀) * C, U₀ * (C - C₀), -((C - C₀) * U), -(C₀ * (U - U₀)),
    R * (X * A - A * X) * P₀, R * (X * B - B * X) * P₁,
    R * A * (X * P₀ - P₁ * X), R * B * (X * P₁ - P₀ * X),
    R * (A * P₁ - P₁ * A) * X, (R * P₁ - P₁ * R) * A * X,
    R * (B * P₀ - P₀ * B) * X, (R * P₀ - P₀ * R) * B * X,
    -((A * P₀ - P₀ * A) * R * X), -((B * P₁ - P₁ * B) * R * X)]

def conjugation_expansion_error (U C A B R X P₀ P₁ : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ i, conjugation_expansion_terms U C A B R X P₀ P₁ i

omit [DecidableEq I] in
theorem bornWeight_sum_le_card {J : Type*} [Fintype J] (f : J → I → ℂ) :
    bornWeight (∑ j, f j) ≤ (Fintype.card J : ℝ) * ∑ j, bornWeight (f j) := by
  unfold bornWeight
  simp only [Finset.sum_apply]
  calc
    _ ≤ ∑ i : I, (Fintype.card J : ℝ) * ∑ j : J, ‖f j i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) (fun j => ‖f j i‖)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

omit [DecidableEq I] in
/-- A separate checked Born bound for each positioned test error controls
its contribution to the combined expansion. -/
theorem conjugation_expansion_error_weight (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : I → ℂ) :
    bornWeight (conjugation_expansion_error U C A B R X P₀ P₁ *ᵥ ψ) ≤
      14 * ∑ j, bornWeight (conjugation_expansion_terms U C A B R X P₀ P₁ j *ᵥ ψ) := by
  rw [conjugation_expansion_error,Matrix.sum_mulVec]
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    bornWeight_sum_le_card (fun j => conjugation_expansion_terms U C A B R X P₀ P₁ j *ᵥ ψ)

/-- The exact noncommutative identity underlying the last expansion in the
proof of HN Lemma 4.9. No relation among the matrices is assumed. -/
theorem conjugation_commutator_expansion (U C A B R X P₀ P₁ : Matrix I I ℂ) :
    U * C - C * U = (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) * X +
      conjugation_expansion_error U C A B R X P₀ P₁ := by
  simp only [conjugation_expansion_error,conjugation_expansion_terms,Fin.sum_univ_succ,
    Finset.sum_empty,Finset.univ_eq_empty,Matrix.cons_val_zero,Matrix.cons_val_succ]
  noncomm_ring

/-- The measured commutator, its exact positioned expansion error and the
right-control switching estimate give the projected error in (4.13). -/
theorem conjugation_projected_block_bound (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : I → ℂ)
    (measured expansion switching : ℝ)
    (hComm : bornWeight ((U * C - C * U) *ᵥ ψ) ≤ measured)
    (hExpanded : bornWeight (conjugation_expansion_error U C A B R X P₀ P₁ *ᵥ ψ) ≤ expansion)
    (hSwitched :
      bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ ψ) ≤
        2 * bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ (X *ᵥ ψ)) + switching) :
    bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ ψ) ≤
      4 * measured + 4 * expansion + switching := by
  let D := P₀ * (R * B - A * R) + P₁ * (R * A - B * R)
  let E := conjugation_expansion_error U C A B R X P₀ P₁
  have hExact : D *ᵥ (X *ᵥ ψ) = (U * C - C * U) *ᵥ ψ - E *ᵥ ψ := by
    rw [Matrix.mulVec_mulVec,← Matrix.sub_mulVec,conjugation_commutator_expansion U C A B R X P₀ P₁]
    change (D * X) *ᵥ ψ = (D * X + E - E) *ᵥ ψ
    rw [add_sub_cancel_right]
  have hBound := bornWeight_sub_le ((U * C - C * U) *ᵥ ψ) (E *ᵥ ψ)
  rw [← hExact] at hBound
  change bornWeight (E *ᵥ ψ) ≤ expansion at hExpanded
  change bornWeight (D *ᵥ ψ) ≤ 2 * bornWeight (D *ᵥ (X *ᵥ ψ)) + switching at hSwitched
  change bornWeight (D *ᵥ ψ) ≤ _
  linarith

omit [DecidableEq I] in
/-- The same positioned decomposition on the full report-averaged state. -/
theorem conjugation_expansion_error_family_weight {J : Type*} [Fintype J]
    (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (conjugation_expansion_error U C A B R X P₀ P₁) ψ ≤
      14 * ∑ i, familyBornWeight (conjugation_expansion_terms U C A B R X P₀ P₁ i) ψ := by
  unfold familyBornWeight
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => conjugation_expansion_error_weight U C A B R X P₀ P₁ (ψ j)

omit [DecidableEq I] in
private theorem cvqcPrivate11_familyBornWeight_sub_le {J : Type*} [Fintype J] (M N : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (M - N) ψ ≤ 2 * familyBornWeight M ψ + 2 * familyBornWeight N ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_mulVec]
  exact bornWeight_sub_le _ _

/-- Equation (4.13) on the full raw report family. Its last premise is the
compiled comparison that removes the right-hand X control from the error. -/
theorem conjugation_projected_family_bound {J : Type*} [Fintype J]
    (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : J → I → ℂ) (measured expansion switching : ℝ)
    (hComm : familyBornWeight (U * C - C * U) ψ ≤ measured)
    (hExpanded : familyBornWeight (conjugation_expansion_error U C A B R X P₀ P₁) ψ ≤ expansion)
    (hSwitched : familyBornWeight (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) ψ ≤
      2 * familyBornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) * X) ψ + switching) :
    familyBornWeight (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) ψ ≤
      4 * measured + 4 * expansion + switching := by
  let D := P₀ * (R * B - A * R) + P₁ * (R * A - B * R)
  let E := conjugation_expansion_error U C A B R X P₀ P₁
  have hExact : D * X = U * C - C * U - E := by
    rw [conjugation_commutator_expansion U C A B R X P₀ P₁]
    change D * X = D * X + E - E
    rw [add_sub_cancel_right]
  have hBound := cvqcPrivate11_familyBornWeight_sub_le (U * C - C * U) E ψ
  rw [← hExact] at hBound
  change familyBornWeight E ψ ≤ expansion at hExpanded
  change familyBornWeight D ψ ≤ 2 * familyBornWeight (D * X) ψ + switching at hSwitched
  change familyBornWeight D ψ ≤ _
  linarith

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationConditioned


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The sign observable of the first answer of the joint A/Z or B/Z PVM. -/
def conditionedLeftSign (E : Bool → Bool → Matrix I I ℂ) : Matrix I I ℂ :=
  (E false false + E false true) - (E true false + E true true)

/-- Keep the chosen value of the original joint control-Z report. -/
def conditionedRightProjection (E : Bool → Bool → Matrix I I ℂ) (z : Bool) : Matrix I I ℂ :=
  E false z + E true z

private theorem cvqcPrivate12_joint_left_sign_isometry (E : Bool → Bool → Matrix I I ℂ)
    (hSum : (E false false + E false true) + (E true false + E true true) = 1)
    (hSelf : ∀ a z, (E a z)ᴴ = E a z)
    (hMul : ∀ a z a' z', E a z * E a' z' = if a = a' ∧ z = z' then E a z else 0) :
    (conditionedLeftSign E)ᴴ * conditionedLeftSign E = 1 := by
  have hAdj : (conditionedLeftSign E)ᴴ = conditionedLeftSign E := by
    simp only [conditionedLeftSign,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,hSelf]
  rw [hAdj, ← hSum]
  simp [conditionedLeftSign,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,hMul]; abel

omit [DecidableEq I] in
/-- On the selected control report, disagreement with the first signed
answer is exactly the single wrong joint cell, with its signed scalar. -/
theorem conditioned_wrong_cell_exact (E : Bool → Bool → Matrix I I ℂ)
    (hMul : ∀ a z a' z', E a z * E a' z' = if a = a' ∧ z = z' then E a z else 0)
    (answer z : Bool) :
    conditionedLeftSign E * conditionedRightProjection E z - answerSign answer • conditionedRightProjection E z =
      ((-2 : ℂ) * answerSign answer) • E (!answer) z := by
  cases answer <;> cases z <;>
    simp [conditionedLeftSign,conditionedRightProjection,Matrix.sub_mul,Matrix.mul_add,
      Matrix.add_mul,hMul,answerSign,neg_smul,two_smul] <;> abel

omit [DecidableEq I] in
private theorem cvqcPrivate12_bornWeight_double_sign (a : Bool) (x : I → ℂ) :
    bornWeight (((-2 : ℂ) * answerSign a) • x) = 4 * bornWeight x := by
  let z := (-2 : ℂ) * answerSign a
  have hh : ‖z‖ ^ 2 = (4 : ℝ) := by
    cases a <;> norm_num [z,answerSign,norm_mul]
  change bornWeight (z • x) = _
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,hh,Finset.mul_sum]

/-- Transfer the literal conditioned wrong-cell loss, plus the two joint
marginal comparisons, to the signed control block in (4.8) or (4.9). The
A/B comparison is used after its right control projector; the Z comparison
is evaluated on the original C_AB report family. -/
theorem conjugation_conditioned_marginal_transfer {J : Type*} [Fintype J]
    (E : Bool → Bool → Matrix I I ℂ) (hSum : (E false false + E false true) + (E true false + E true true) = 1)
    (hSelf : ∀ a z, (E a z)ᴴ = E a z)
    (hMul : ∀ a z a' z', E a z * E a' z' = if a = a' ∧ z = z' then E a z else 0)
    (A P : Matrix I I ℂ) (flag : Bool) (answer : J → Bool) (ψ : J → I → ℂ) :
    (∑ j, bornWeight ((A * P) *ᵥ ψ j - answerSign (answer j) • (P *ᵥ ψ j))) ≤ 4 * (
      familyBornWeight ((A - conditionedLeftSign E) * P) ψ +
      4 * familyBornWeight (P - conditionedRightProjection E flag) ψ +
      4 * ∑ j, bornWeight (E (!(answer j)) flag *ᵥ ψ j)) := by
  let W := conditionedLeftSign E
  let Q := conditionedRightProjection E flag
  have hIso : Wᴴ * W = 1 := cvqcPrivate12_joint_left_sign_isometry E hSum hSelf hMul
  have h (j : J) : bornWeight ((A * P) *ᵥ ψ j - answerSign (answer j) • (P *ᵥ ψ j)) ≤ 4 * (
      bornWeight (((A-W) * P) *ᵥ ψ j) + 4 * bornWeight ((P-Q) *ᵥ ψ j) +
      4 * bornWeight (E (!(answer j)) flag *ᵥ ψ j)) := by
    let x := ψ j
    let a := answer j
    let σ := answerSign a
    let p := (P-Q) *ᵥ x
    let u := ((A-W) * P) *ᵥ x
    let w := (W * Q) *ᵥ x - σ • (Q *ᵥ x)
    have hExact : (A * P) *ᵥ x - σ • (P *ᵥ x) = u + (W *ᵥ p - σ • p) + w := by
      dsimp only [u,p,w]
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mulVec,smul_sub]
      abel
    have hWrong : bornWeight w = 4 * bornWeight (E (!a) flag *ᵥ x) := by
      have he := conditioned_wrong_cell_exact E hMul a flag
      change W * Q - σ • Q = ((-2 : ℂ) * σ) • E (!a) flag at he
      have hPoint := congrArg (fun (M : Matrix I I ℂ) => M *ᵥ x) he
      simp only [Matrix.sub_mulVec,Matrix.smul_mulVec] at hPoint
      change w = ((-2 : ℂ) * σ) • (E (!a) flag *ᵥ x) at hPoint
      exact (congrArg bornWeight hPoint).trans (cvqcPrivate12_bornWeight_double_sign a _)
    have hMarginal := bornWeight_sub_le (W *ᵥ p) (σ • p)
    rw [bornWeight_isometry W hIso, bornWeight_answerSign] at hMarginal
    have ht := bornWeight_add_three_le u (W *ᵥ p - σ • p) w
    rw [← hExact,hWrong] at ht
    change bornWeight ((A * P) *ᵥ x - σ • (P *ᵥ x)) ≤
      4 * (bornWeight u + 4 * bornWeight p + 4 * bornWeight (E (!a) flag *ᵥ x))
    linarith
  unfold familyBornWeight
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h j

omit [DecidableEq I] in
private theorem cvqcPrivate12_familyBornWeight_two_smul {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight ((2 : ℂ) • M) ψ = 4 * familyBornWeight M ψ := by
  have h (x : I → ℂ) : bornWeight ((2 : ℂ) • x) = 4 * bornWeight x := by
    simp [bornWeight,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    norm_num
  simp only [familyBornWeight,Matrix.smul_mulVec,h,Finset.mul_sum]

omit [DecidableEq I] in
private theorem cvqcPrivate12_familyBornWeight_signal {J : Type*} [Fintype J] (a : Bool) (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (answerSign a • M) ψ = familyBornWeight M ψ := by
  simp only [familyBornWeight,Matrix.smul_mulVec,bornWeight_answerSign]

/-- A comparison switched by the Z reflection bounds the same comparison
on either of its two projected control blocks. -/
theorem conjugation_right_projection_switch {J : Type*} [Fintype J]
    (D P₀ P₁ : Matrix I I ℂ) (hSum : P₀ + P₁ = 1) (flag : Bool) (ψ : J → I → ℂ) :
    familyBornWeight (D * (if flag then P₁ else P₀)) ψ ≤
      (familyBornWeight D ψ + familyBornWeight (D * (P₀ - P₁)) ψ) / 2 := by
  let M := D * (if flag then P₁ else P₀)
  let N := D * (P₀ - P₁)
  have hD : D * P₀ + D * P₁ = D := by rw [← Matrix.mul_add,hSum,mul_one]
  have hExact : (2 : ℂ) • M = D + answerSign flag • N := by
    cases flag with
    | false =>
      change (2 : ℂ) • (D * P₀) = D + answerSign false • (D * (P₀-P₁))
      calc
        _ = (D*P₀+D*P₁) + (D*P₀-D*P₁) := by rw [two_smul]; abel
        _ = _ := by rw [hD,← Matrix.mul_sub]; simp [answerSign]
    | true =>
      change (2 : ℂ) • (D * P₁) = D + answerSign true • (D * (P₀-P₁))
      calc
        _ = (D*P₀+D*P₁) + (-(D*P₀-D*P₁)) := by rw [two_smul]; abel
        _ = _ := by rw [hD,← Matrix.mul_sub]; simp [answerSign]
  have hAdd : familyBornWeight (D + answerSign flag • N) ψ ≤
      2 * familyBornWeight D ψ + 2 * familyBornWeight N ψ := by
    rw [← cvqcPrivate12_familyBornWeight_signal flag N ψ] at ⊢
    unfold familyBornWeight
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Matrix.add_mulVec]
    exact bornWeight_add_le _ _
  rw [← hExact,cvqcPrivate12_familyBornWeight_two_smul] at hAdd
  change familyBornWeight M ψ ≤ (familyBornWeight D ψ + familyBornWeight N ψ) / 2
  linarith

/-- The projected Z-marginal defect has exactly one quarter of the Born
weight of the corresponding signed Z-observable defect. -/
theorem conjugation_right_marginal_projection_mass {J : Type*} [Fintype J]
    (E : Bool → Bool → Matrix I I ℂ) (hSum : (E false false + E false true) + (E true false + E true true) = 1)
    (P₀ P₁ : Matrix I I ℂ) (hP : P₀ + P₁ = 1) (flag : Bool) (ψ : J → I → ℂ) :
    4 * familyBornWeight ((if flag then P₁ else P₀) - conditionedRightProjection E flag) ψ =
      familyBornWeight ((P₀ - P₁) - (conditionedRightProjection E false - conditionedRightProjection E true)) ψ := by
  let Q₀ := conditionedRightProjection E false
  let Q₁ := conditionedRightProjection E true
  have hQ : Q₀ + Q₁ = 1 := by rw [← hSum]; unfold Q₀ Q₁ conditionedRightProjection; abel
  have hCancel : (P₀+P₁) - (Q₀+Q₁) = 0 := by rw [hP,hQ,sub_self]
  let D := (if flag then P₁ else P₀) - conditionedRightProjection E flag
  let S := (P₀-P₁)-(Q₀-Q₁)
  have hExact : (2 : ℂ) • D = answerSign flag • S := by
    cases flag with
    | false =>
      change (2 : ℂ) • (P₀-Q₀) = answerSign false • S
      calc
        _ = S + ((P₀+P₁)-(Q₀+Q₁)) := by rw [two_smul]; unfold S; abel
        _ = _ := by rw [hCancel,add_zero]; simp [answerSign]
    | true =>
      change (2 : ℂ) • (P₁-Q₁) = answerSign true • S
      calc
        _ = -S + ((P₀+P₁)-(Q₀+Q₁)) := by rw [two_smul]; unfold S; abel
        _ = _ := by rw [hCancel,add_zero]; simp [answerSign]
  have h := congrArg (fun M => familyBornWeight M ψ) hExact
  simpa only [cvqcPrivate12_familyBornWeight_two_smul,cvqcPrivate12_familyBornWeight_signal] using h

end

end QSampVerif.HNTest

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem cvqcPrivate12_vector_neg_weight (a : I → ℂ) : bornWeight (-a) = bornWeight a := by
  simp [bornWeight,Pi.neg_apply,norm_neg]

/-- Characterization of the controlled diagonal question, with the two
projected signed-report defects and the whole signed consistency defect on
exactly the same family. This is the quantitative step from (4.8)–(4.9)
to (4.10) in HN Lemma 4.9. -/
theorem conjugation_controlled_characterization (C A B P₀ P₁ : Matrix I I ℂ)
    [DecidableEq I] (hSum : P₀ + P₁ = 1) (b : J → Bool) (ψ : J → I → ℂ) :
    familyBornWeight (C - (A * P₀ + B * P₁)) ψ ≤ 4 * (
      (∑ j, bornWeight (C *ᵥ ψ j - answerSign (b j) • ψ j)) +
      (∑ j, bornWeight ((A * P₀) *ᵥ ψ j - answerSign (b j) • (P₀ *ᵥ ψ j))) +
      (∑ j, bornWeight ((B * P₁) *ᵥ ψ j - answerSign (b j) • (P₁ *ᵥ ψ j)))) := by
  have h (j : J) : bornWeight ((C - (A * P₀ + B * P₁)) *ᵥ ψ j) ≤ 4 * (
      bornWeight (C *ᵥ ψ j - answerSign (b j) • ψ j) +
      bornWeight ((A * P₀) *ᵥ ψ j - answerSign (b j) • (P₀ *ᵥ ψ j)) +
      bornWeight ((B * P₁) *ᵥ ψ j - answerSign (b j) • (P₁ *ᵥ ψ j))) := by
    let x := ψ j
    let z := answerSign (b j)
    let u := C *ᵥ x - z • x
    let v := (A * P₀) *ᵥ x - z • (P₀ *ᵥ x)
    let w := (B * P₁) *ᵥ x - z • (P₁ *ᵥ x)
    have hP : P₀ *ᵥ x + P₁ *ᵥ x = x := by rw [← Matrix.add_mulVec,hSum,Matrix.one_mulVec]
    have hExact : (C - (A * P₀ + B * P₁)) *ᵥ x = u + (-v) + (-w) := by
      have hZ : z • (P₀ *ᵥ x + P₁ *ᵥ x) - z • x = 0 := by rw [hP,sub_self]
      calc
        _ = ((C - (A * P₀ + B * P₁)) *ᵥ x) + (z • (P₀ *ᵥ x + P₁ *ᵥ x) - z • x) := by rw [hZ,add_zero]
        _ = _ := by
          simp only [Matrix.sub_mulVec,Matrix.add_mulVec,smul_add,u,v,w]
          abel
    change bornWeight ((C - (A * P₀ + B * P₁)) *ᵥ x) ≤ 4 * (bornWeight u + bornWeight v + bornWeight w)
    rw [hExact]
    simpa only [cvqcPrivate12_vector_neg_weight] using bornWeight_add_three_le u (-v) (-w)
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j

private theorem cvqcPrivate12_familyBornWeight_add_four (U V W Y : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (U+V+W+Y) ψ ≤
      4 * (familyBornWeight U ψ + familyBornWeight V ψ + familyBornWeight W ψ + familyBornWeight Y ψ) := by
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,add_assoc (U *ᵥ ψ j + V *ᵥ ψ j)]
  have h := bornWeight_add_le (U *ᵥ ψ j + V *ᵥ ψ j) (W *ᵥ ψ j + Y *ᵥ ψ j)
  have h₁ := bornWeight_add_le (U *ᵥ ψ j) (V *ᵥ ψ j)
  have h₂ := bornWeight_add_le (W *ᵥ ψ j) (Y *ᵥ ψ j)
  linarith

private theorem cvqcPrivate12_familyBornWeight_left_isometry [DecidableEq I] (R M : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (ψ : J → I → ℂ) : familyBornWeight (R*M) ψ = familyBornWeight M ψ := by
  unfold familyBornWeight
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mulVec_mulVec,bornWeight_isometry R hR]

/-- Approximate marginals of one projective joint question commute up to the
four positioned defects. This applies to the A/Z, B/Z and R/X comparisons
used by the HN conjugation proof. -/
theorem conjugation_joint_marginals_commute [DecidableEq I] (A Z W_A W_Z : Matrix I I ℂ)
    (hWA : W_Aᴴ * W_A = 1) (hWZ : W_Zᴴ * W_Z = 1) (hComm : W_A * W_Z = W_Z * W_A) (ψ : J → I → ℂ) :
    familyBornWeight (A * Z - Z * A) ψ ≤ 4 * (
      familyBornWeight ((A - W_A) * Z) ψ + familyBornWeight (Z - W_Z) ψ +
        familyBornWeight ((W_Z - Z) * A) ψ + familyBornWeight (W_A - A) ψ) := by
  have hExact : A * Z - Z * A =
      ((A - W_A) * Z) + W_A * (Z - W_Z) + (W_Z - Z) * A + W_Z * (W_A - A) := by
    calc
      _ = ((A - W_A) * Z) + W_A * (Z - W_Z) + (W_Z - Z) * A + W_Z * (W_A - A) +
        (W_A * W_Z - W_Z * W_A) := by noncomm_ring
      _ = _ := by rw [hComm,sub_self,add_zero]
  rw [hExact]
  have h := cvqcPrivate12_familyBornWeight_add_four ((A - W_A) * Z) (W_A * (Z - W_Z)) ((W_Z - Z) * A) (W_Z * (W_A - A)) ψ
  rw [cvqcPrivate12_familyBornWeight_left_isometry W_A (Z - W_Z) hWA,
    cvqcPrivate12_familyBornWeight_left_isometry W_Z (W_A - A) hWZ] at h
  exact h

end

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeSmallSemantics


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

noncomputable section

def parityAction (p : ParityLabel 9) (ψ : QState observableWidth) : QState observableWidth :=
  runLayer ((parityWord p).map (Steane.embedInstr sourceData)) ψ

private theorem cvqcPrivate13_data_off_flag (i : Fin 9) : sourceData i ≠ conjugationWire :=
  (conjugationControl.controlOffData i).symm

private theorem cvqcPrivate13_data_off_scratch (i : Fin 9) : sourceData i ≠ conjugationScratch :=
  (conjugationControl.scratchOffData i).symm

private theorem cvqcPrivate13_flag_off_scratch : conjugationWire ≠ conjugationScratch := conjugationControl.distinct

private theorem cvqcPrivate13_x_square (ψ : QState observableWidth) (x : Qubits observableWidth) :
    (Instr.x conjugationWire).apply ((Instr.x conjugationWire).apply ψ) x = ψ x := by
  rw [x_apply_update, x_apply_update, Function.update_self, Bool.not_not, Function.update_idem,
    Function.update_eq_self]

private theorem cvqcPrivate13_parity_flip (p : ParityLabel 9) (ψ : QState observableWidth) (x : Qubits observableWidth) :
    parityAction p ((Instr.x conjugationWire).apply ψ) x =
      (Instr.x conjugationWire).apply (parityAction p ψ) x := by
  rw [x_apply_update]
  have he := embedRun_update sourceData (parityWord p) conjugationWire (fun i => (cvqcPrivate13_data_off_flag i).symm) ψ x
    (!x conjugationWire)
  change runLayer ((parityWord p).map (Steane.embedInstr sourceData)) (Instr.apply (.x conjugationWire) ψ) x =
    runLayer ((parityWord p).map (Steane.embedInstr sourceData)) ψ (Function.update x conjugationWire (!x conjugationWire))
  rw [he]
  change runLayered (Steane.embedCircuit sourceData [parityWord p]) (Instr.apply (.x conjugationWire) ψ) x =
    runLayered (Steane.embedCircuit sourceData [parityWord p])
      (fun y => ψ (Function.update y conjugationWire (!x conjugationWire))) x
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply]
  congr 2
  funext y
  rw [x_apply_update, Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => cvqcPrivate13_data_off_flag i hi)]

private def cvqcPrivate13_flipControl (p : ParityLabel 9) : List (Instr observableWidth) :=
  [.x conjugationWire] ++ (conjugationControl.circuit (parityWord p)).flatten ++ [.x conjugationWire]

private theorem cvqcPrivate13_flipControl_run (p : ParityLabel 9) (ψ : QState observableWidth)
    (x : Qubits observableWidth) (hScratch : x conjugationScratch = false) :
    runLayer (cvqcPrivate13_flipControl p) ψ x = if x conjugationWire then ψ x else parityAction p ψ x := by
  have hApp (u v : List (Instr observableWidth)) (φ : QState observableWidth) :
      runLayer (u ++ v) φ = runLayer v (runLayer u φ) := List.foldl_append ..
  rw [cvqcPrivate13_flipControl, hApp, hApp]
  change (Instr.x conjugationWire).apply
    (runLayer (conjugationControl.circuit (parityWord p)).flatten ((Instr.x conjugationWire).apply ψ)) x = _
  rw [← runLayered_eq_runLayer_flatten, x_apply_update]
  let y := Function.update x conjugationWire (!x conjugationWire)
  have hy : y conjugationScratch = false := by
    change Function.update x conjugationWire (!x conjugationWire) conjugationScratch = false
    rwa [Function.update_of_ne cvqcPrivate13_flag_off_scratch.symm]
  have hControlled := conjugationControl.run (parityWord p) ((Instr.x conjugationWire).apply ψ) y hy
  change runLayered (conjugationControl.circuit (parityWord p)) ((Instr.x conjugationWire).apply ψ) y =
    (if y conjugationWire then parityAction p ((Instr.x conjugationWire).apply ψ) y else
      (Instr.x conjugationWire).apply ψ y) at hControlled
  rw [hControlled]
  have hY : y conjugationWire = !x conjugationWire := Function.update_self ..
  rw [hY, cvqcPrivate13_parity_flip]
  have hX (φ : QState observableWidth) : (Instr.x conjugationWire).apply φ y = φ x := by
    rw [← cvqcPrivate13_x_square φ x]
    exact (x_apply_update conjugationWire ((Instr.x conjugationWire).apply φ) x).symm
  rw [hX, hX]
  cases h : x conjugationWire <;> simp

/-- The physical auxiliary flag coherently chooses the first or second
specified parity. The flag is left in the same computational sector. -/
theorem smallConjugate_run (a b : ParityLabel 9) (ψ : QState observableWidth)
    (x : Qubits observableWidth) (hScratch : x conjugationScratch = false) :
    runLayer (smallWord (.conjugate a b)) ψ x =
      if x conjugationWire then parityAction b ψ x else parityAction a ψ x := by
  let φ := runLayer (cvqcPrivate13_flipControl a) ψ
  have hApp : runLayer (smallWord (.conjugate a b)) ψ =
      runLayer (conjugationControl.circuit (parityWord b)).flatten φ := List.foldl_append ..
  rw [hApp, ← runLayered_eq_runLayer_flatten]
  have hGate := conjugationControl.run (parityWord b) φ x hScratch
  change runLayered (conjugationControl.circuit (parityWord b)) φ x =
    (if x conjugationWire then parityAction b φ x else φ x) at hGate
  rw [hGate]
  by_cases h : x conjugationWire = true
  · rw [if_pos h, if_pos h]
    unfold parityAction
    change runLayered (Steane.embedCircuit sourceData [parityWord b]) φ x =
      runLayered (Steane.embedCircuit sourceData [parityWord b]) ψ x
    rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply]
    congr 2
    funext y
    let u := Steane.replaceBits sourceData x y
    have hU : u conjugationWire = true :=
      (Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => cvqcPrivate13_data_off_flag i hi)).trans h
    have hS : u conjugationScratch = false :=
      (Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => cvqcPrivate13_data_off_scratch i hi)).trans hScratch
    exact (cvqcPrivate13_flipControl_run a ψ u hS).trans (if_pos hU)
  · rw [if_neg h, if_neg h]
    exact (cvqcPrivate13_flipControl_run a ψ x hScratch).trans (if_neg h)

/-- Product-X acts by the source parity and the auxiliary X on separate wires. -/
theorem smallProductX_run (p : ParityLabel 9) (ψ : QState observableWidth) (x : Qubits observableWidth) :
    runLayer (smallWord (.productX p)) ψ x = parityAction p ((Instr.x conjugationWire).apply ψ) x := by
  have hApp : runLayer (smallWord (.productX p)) ψ =
      (Instr.x conjugationWire).apply (parityAction p ψ) := List.foldl_append ..
  rw [hApp]
  exact (cvqcPrivate13_parity_flip p ψ x).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationJointEffects


set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Pulling back the intersection of two tests on the same raw report is the
product of their original projectors. -/
theorem RoundStep.responseEffect_and {n : ℕ} (B : RoundStep n) (q : Str) (p r : Str → Bool) :
    B.responseEffect q p * B.responseEffect q r = B.responseEffect q (fun b => p b && r b) := by
  let U := B.responseMatrix q
  let read (x : Qubits n) := List.ofFn fun j => x (B.outW.get j)
  let D (s : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
    Matrix.diagonal (fun x => if s (read x) then 1 else 0)
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp (B.responseMatrix_unitary q)
  have hd : D p * D r = D (fun b => p b && r b) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    have hb (b c : Bool) : ((if b then (1 : ℂ) else 0) * (if c then 1 else 0)) =
        (if b && c then 1 else 0) := by cases b <;> cases c <;> norm_num
    exact hb (p (read x)) (r (read x))
  change (Uᴴ * D p * U) * (Uᴴ * D r * U) = Uᴴ * D (fun b => p b && r b) * U
  calc
    _ = Uᴴ * (D p * (U * Uᴴ) * D r) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu,mul_one,hd]

/-- A raw report's two cases for one answer split an arbitrary independent
condition on that same report. -/
theorem RoundStep.responseEffect_partition {n : ℕ} (B : RoundStep n) (q : Str) (p r : Str → Bool) :
    B.responseEffect q (fun b => !p b && r b) + B.responseEffect q (fun b => p b && r b) = B.responseEffect q r := by
  let U := B.responseMatrix q
  let read (x : Qubits n) := List.ofFn fun j => x (B.outW.get j)
  let D (s : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
    Matrix.diagonal (fun x => if s (read x) then 1 else 0)
  have hD : D (fun b => !p b && r b) + D (fun b => p b && r b) = D r := by
    ext x y
    by_cases he : x = y
    · subst y
      simp only [D,Matrix.add_apply,Matrix.diagonal_apply_eq]
      have hb (b c : Bool) : ((if !b && c then (1 : ℂ) else 0) + (if b && c then 1 else 0)) =
          (if c then 1 else 0) := by cases b <;> cases c <;> norm_num
      exact hb (p (read x)) (r (read x))
    · simp [D,Matrix.diagonal_apply_ne _ he]
  change Uᴴ * D (fun b => !p b && r b) * U + Uᴴ * D (fun b => p b && r b) * U = Uᴴ * D r * U
  rw [← Matrix.add_mul,← Matrix.mul_add,hD]

namespace HNTest

private theorem cvqcPrivate14_bool_beq_false (b : Bool) : (b == false) = !b := by cases b <;> rfl
private theorem cvqcPrivate14_bool_beq_true (b : Bool) : (b == true) = b := by cases b <;> rfl

/-- The two original answer bits of the literal Z/A or Z/B joint question. -/
noncomputable def nativeJointBitEffect {n : ℕ} (B : RoundStep n) (q : Str) (a z : Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  B.responseEffect q (fun r => (r.getD 0 false == a) && (r.getD 1 false == z))

theorem nativeJointBitEffect_selfadjoint {n : ℕ} (B : RoundStep n) (q : Str) (a z : Bool) :
    (nativeJointBitEffect B q a z)ᴴ = nativeJointBitEffect B q a z := B.responseEffect_hermitian _ _

theorem nativeJointBitEffect_mul {n : ℕ} (B : RoundStep n) (q : Str) (a z a' z' : Bool) :
    nativeJointBitEffect B q a z * nativeJointBitEffect B q a' z' =
      if a = a' ∧ z = z' then nativeJointBitEffect B q a z else 0 := by
  unfold nativeJointBitEffect
  rw [B.responseEffect_and]
  by_cases h : a = a' ∧ z = z'
  · obtain ⟨rfl,rfl⟩ := h
    simp [Bool.and_self]
  · rw [if_neg h]
    have hf : (fun r : Str =>
        ((r.getD 0 false == a) && (r.getD 1 false == z)) && ((r.getD 0 false == a') && (r.getD 1 false == z'))) =
        fun _ => false := by
      funext r
      have hBool (b c : Bool) :
          (((b == a) && (c == z)) && ((b == a') && (c == z'))) = false := by
        cases a <;> cases z <;> cases a' <;> cases z' <;> cases b <;> cases c <;> simp_all
      exact hBool (r.getD 0 false) (r.getD 1 false)
    rw [hf]
    simp [RoundStep.responseEffect]

theorem nativeJointBitEffect_right_projection {n : ℕ} (B : RoundStep n) (q : Str) (z : Bool) :
    conditionedRightProjection (nativeJointBitEffect B q) z = B.responseEffect q (fun r => r.getD 1 false == z) := by
  have h := B.responseEffect_partition q (fun r => r.getD 0 false) (fun r => r.getD 1 false == z)
  simpa [conditionedRightProjection,nativeJointBitEffect,cvqcPrivate14_bool_beq_false,cvqcPrivate14_bool_beq_true] using h

private theorem cvqcPrivate14_nativeJointBitEffect_left_projection {n : ℕ} (B : RoundStep n) (q : Str) (a : Bool) :
    nativeJointBitEffect B q a false + nativeJointBitEffect B q a true =
      B.responseEffect q (fun r => r.getD 0 false == a) := by
  have h := B.responseEffect_partition q (fun r => r.getD 1 false) (fun r => r.getD 0 false == a)
  simpa [nativeJointBitEffect,cvqcPrivate14_bool_beq_true,cvqcPrivate14_bool_beq_false,Bool.and_comm] using h

theorem nativeJointBitEffect_total {n : ℕ} (B : RoundStep n) (q : Str) :
    (nativeJointBitEffect B q false false + nativeJointBitEffect B q false true) +
      (nativeJointBitEffect B q true false + nativeJointBitEffect B q true true) = 1 := by
  rw [cvqcPrivate14_nativeJointBitEffect_left_projection,cvqcPrivate14_nativeJointBitEffect_left_projection]
  simp only [cvqcPrivate14_bool_beq_false,cvqcPrivate14_bool_beq_true,B.responseEffect_compl,sub_add_cancel]

theorem nativeJointBitEffect_left_sign {n : ℕ} (B : RoundStep n) (q : Str) :
    conditionedLeftSign (nativeJointBitEffect B q) = B.responseSign q (fun r => r.getD 0 false) := by
  rw [conditionedLeftSign,cvqcPrivate14_nativeJointBitEffect_left_projection,cvqcPrivate14_nativeJointBitEffect_left_projection]
  simp only [cvqcPrivate14_bool_beq_false,cvqcPrivate14_bool_beq_true,B.responseEffect_compl,RoundStep.responseSign,two_smul]
  abel

theorem nativeJointBitEffect_right_sign {n : ℕ} (B : RoundStep n) (q : Str) :
    conditionedRightProjection (nativeJointBitEffect B q) false -
      conditionedRightProjection (nativeJointBitEffect B q) true = B.responseSign q (fun r => r.getD 1 false) := by
  rw [nativeJointBitEffect_right_projection,nativeJointBitEffect_right_projection]
  simp only [cvqcPrivate14_bool_beq_false,cvqcPrivate14_bool_beq_true,B.responseEffect_compl,RoundStep.responseSign,two_smul]
  abel

/-- Equation (4.8) or (4.9) for the actual pulled-back two-bit answer,
without replacing the wrong-cell predicate by an abstract joint measurement. -/
theorem native_conditioned_signed_block_transfer {n : ℕ} {J : Type*} [Fintype J]
    (B : RoundStep n) (q : Str) (A P : Matrix (Qubits n) (Qubits n) ℂ) (flag : Bool)
    (answer : J → Bool) (ψ : J → QState n) :
    (∑ j, bornWeight ((A * P) *ᵥ ψ j - answerSign (answer j) • (P *ᵥ ψ j))) ≤ 4 * (
      familyBornWeight ((A - B.responseSign q (fun r => r.getD 0 false)) * P) ψ +
      4 * familyBornWeight (P - B.responseEffect q (fun r => r.getD 1 false == flag)) ψ +
      4 * ∑ j, bornWeight (nativeJointBitEffect B q (!(answer j)) flag *ᵥ ψ j)) := by
  simpa only [nativeJointBitEffect_left_sign,nativeJointBitEffect_right_projection] using
    conjugation_conditioned_marginal_transfer (nativeJointBitEffect B q) (nativeJointBitEffect_total B q)
      (nativeJointBitEffect_selfadjoint B q) (nativeJointBitEffect_mul B q) A P flag answer ψ

/-- For the actual joint Z marginal, its selected projector has one quarter
of the defect of its signed observable on the same encrypted report family. -/
theorem native_conditioned_right_marginal_mass {n : ℕ} {J : Type*} [Fintype J]
    (B : RoundStep n) (q : Str) (P₀ P₁ : Matrix (Qubits n) (Qubits n) ℂ) (hP : P₀+P₁=1)
    (flag : Bool) (ψ : J → QState n) :
    4 * familyBornWeight ((if flag then P₁ else P₀)-B.responseEffect q (fun r => r.getD 1 false == flag)) ψ =
      familyBornWeight ((P₀-P₁)-B.responseSign q (fun r => r.getD 1 false)) ψ := by
  have h := conjugation_right_marginal_projection_mass (nativeJointBitEffect B q) (nativeJointBitEffect_total B q)
    P₀ P₁ hP flag ψ
  rw [nativeJointBitEffect_right_sign,nativeJointBitEffect_right_projection] at h
  exact h

end HNTest

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNConjugationBudget


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem cvqcPrivate15_matrix_family_weight_neg (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (-M) ψ = familyBornWeight M ψ := by
  simp [familyBornWeight,bornWeight,Matrix.neg_mulVec,Pi.neg_apply,norm_neg]

private theorem cvqcPrivate15_matrix_family_weight_two (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight ((2 : ℂ) • M) ψ = 4 * familyBornWeight M ψ := by
  have h (x : I → ℂ) : bornWeight ((2 : ℂ) • x) = 4 * bornWeight x := by
    simp [bornWeight,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    norm_num
  simp only [familyBornWeight,Matrix.smul_mulVec,h,Finset.mul_sum]

private theorem cvqcPrivate15_matrix_family_weight_half_right (A B T : Matrix I I ℂ) (h : (2 : ℂ) • A = B)
    (ψ : J → I → ℂ) : familyBornWeight (A*T) ψ = familyBornWeight (B*T) ψ / 4 := by
  have hh : (2 : ℂ) • (A*T) = B*T := by rw [← Matrix.smul_mul,h]
  have hw := congrArg (fun M => familyBornWeight M ψ) hh
  rw [cvqcPrivate15_matrix_family_weight_two] at hw
  linarith

private theorem cvqcPrivate15_matrix_family_weight_half (A B : Matrix I I ℂ) (h : (2 : ℂ) • A = B)
    (ψ : J → I → ℂ) : familyBornWeight A ψ = familyBornWeight B ψ / 4 := by
  have hw := congrArg (fun M => familyBornWeight M ψ) h
  rw [cvqcPrivate15_matrix_family_weight_two] at hw
  linarith

private theorem cvqcPrivate15_matrix_family_weight_left [DecidableEq I] (R M : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (ψ : J → I → ℂ) : familyBornWeight (R*M) ψ = familyBornWeight M ψ := by
  unfold familyBornWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mulVec_mulVec,bornWeight_isometry R hR]

private theorem cvqcPrivate15_matrix_family_weight_sub (M N : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (M-N) ψ ≤ 2 * familyBornWeight M ψ + 2 * familyBornWeight N ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_mulVec]
  exact bornWeight_sub_le _ _

variable [DecidableEq I]

/-- The controlled replacement has squared action norm
at most two, even before either observable is known to commute with Z. -/
theorem conjugation_controlled_block_weight (A B P₀ P₁ M : Matrix I I ℂ)
    (hA : Aᴴ*A=1) (hB : Bᴴ*B=1) (hP₀ : P₀ᴴ=P₀) (hP₁ : P₁ᴴ=P₁)
    (hP₀₂ : P₀*P₀=P₀) (hP₁₂ : P₁*P₁=P₁) (hSum : P₀+P₁=1) (ψ : J → I → ℂ) :
    familyBornWeight ((A*P₀+B*P₁)*M) ψ ≤ 2 * familyBornWeight M ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Matrix.mulVec_mulVec,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have h := bornWeight_add_le (A *ᵥ (P₀ *ᵥ (M *ᵥ ψ j))) (B *ᵥ (P₁ *ᵥ (M *ᵥ ψ j)))
  rw [bornWeight_isometry A hA,bornWeight_isometry B hB,← mul_add,
    bornWeight_control_projection_split P₀ P₁ hP₀ hP₁ hP₀₂ hP₁₂ hSum] at h
  exact h

/-- The missing-block commutation error in Lemma 4.9 is bounded by two
right-inserted errors of the original tested commutator with Z. -/
theorem conjugation_missing_block_commutation_bound (R M N P₀ P₁ : Matrix I I ℂ)
    (hSum : P₀+P₁=1) (flag : Bool) (ψ : J → I → ℂ) :
    let P := if flag then P₁ else P₀
    let Z := P₀-P₁
    familyBornWeight ((R*P-P*R)*(M-N)) ψ ≤
      (familyBornWeight ((R*Z-Z*R)*M) ψ + familyBornWeight ((R*Z-Z*R)*N) ψ) / 2 := by
  dsimp only
  let P := if flag then P₁ else P₀
  let Z := P₀-P₁
  let D := R*P-P*R
  let E := R*Z-Z*R
  have hZ := conjugation_control_commutator_exact R Z P₀ P₁ hSum rfl
  have hQuarter (T : Matrix I I ℂ) : familyBornWeight (D*T) ψ = familyBornWeight (E*T) ψ / 4 := by
    cases flag
    · exact cvqcPrivate15_matrix_family_weight_half_right D E T hZ.1 ψ
    · have ht := cvqcPrivate15_matrix_family_weight_half_right D (-E) T hZ.2 ψ
      rw [Matrix.neg_mul,cvqcPrivate15_matrix_family_weight_neg] at ht
      exact ht
  have h := cvqcPrivate15_matrix_family_weight_sub (D*M) (D*N) ψ
  rw [← Matrix.mul_sub,hQuarter M,hQuarter N] at h
  change familyBornWeight (D*(M-N)) ψ ≤ _
  linarith

/-- Bound the expansion error using the native characterized differences,
the control anticommutator, and each actual right insertion. -/
theorem conjugation_expansion_weight_by_clauses (U C A B R X P₀ P₁ : Matrix I I ℂ)
    (hA : Aᴴ*A=1) (hB : Bᴴ*B=1) (hR : Rᴴ*R=1) (hX : Xᴴ*X=1)
    (hP₀ : P₀ᴴ=P₀) (hP₁ : P₁ᴴ=P₁) (hP₀₂ : P₀*P₀=P₀) (hP₁₂ : P₁*P₁=P₁)
    (hSum : P₀+P₁=1) (ψ : J → I → ℂ) :
    let μ := fun M => familyBornWeight M ψ
    let Z := P₀-P₁
    let D := U-R*X
    let E := C-(A*P₀+B*P₁)
    let FA := A*Z-Z*A
    let FB := B*Z-Z*B
    let FR := R*Z-Z*R
    μ (conjugation_expansion_error U C A B R X P₀ P₁) ≤ 14 * (
      μ (D*C) + μ E + μ (E*U) + 2*μ D +
      μ ((X*A-A*X)*P₀) + μ ((X*B-B*X)*P₁) + μ (X*Z+Z*X)/2 +
      (μ (FA*X) + μ (FR*(A*X)) + μ (FB*X) + μ (FR*(B*X)) + μ (FA*(R*X)) + μ (FB*(R*X)))/4) := by
  dsimp only
  let μ := fun M => familyBornWeight M ψ
  let Z := P₀-P₁
  let D := U-R*X
  let E := C-(A*P₀+B*P₁)
  let FA := A*Z-Z*A
  let FB := B*Z-Z*B
  let FR := R*Z-Z*R
  let H := X*Z+Z*X
  have hAhalf := conjugation_control_commutator_exact A Z P₀ P₁ hSum rfl
  have hBhalf := conjugation_control_commutator_exact B Z P₀ P₁ hSum rfl
  have hRhalf := conjugation_control_commutator_exact R Z P₀ P₁ hSum rfl
  have hXhalf := conjugation_control_switch_exact X Z P₀ P₁ hSum rfl
  have hNeg (M : Matrix I I ℂ) : μ (-M) = μ M := cvqcPrivate15_matrix_family_weight_neg M ψ
  have hLeft (S M : Matrix I I ℂ) (h : Sᴴ*S=1) : μ (S*M) = μ M := cvqcPrivate15_matrix_family_weight_left S M h ψ
  have h2 : μ (R*X*E) = μ E := by rw [Matrix.mul_assoc,hLeft R _ hR,hLeft X _ hX]
  have h4 := conjugation_controlled_block_weight A B P₀ P₁ D hA hB hP₀ hP₁ hP₀₂ hP₁₂ hSum ψ
  have h5 : μ (R*(X*A-A*X)*P₀) = μ ((X*A-A*X)*P₀) := by rw [Matrix.mul_assoc,hLeft R _ hR]
  have h6 : μ (R*(X*B-B*X)*P₁) = μ ((X*B-B*X)*P₁) := by rw [Matrix.mul_assoc,hLeft R _ hR]
  have h7 : μ (R*A*(X*P₀-P₁*X)) = μ H/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR,hLeft A _ hA]
    exact cvqcPrivate15_matrix_family_weight_half _ H hXhalf.1 ψ
  have h8 : μ (R*B*(X*P₁-P₀*X)) = μ H/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR,hLeft B _ hB]
    exact (cvqcPrivate15_matrix_family_weight_half _ (-H) hXhalf.2 ψ).trans (congrArg (· / 4) (hNeg H))
  have h9 : μ (R*(A*P₁-P₁*A)*X) = μ (FA*X)/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR]
    have h := cvqcPrivate15_matrix_family_weight_half_right _ (-FA) X hAhalf.2 ψ
    rw [Matrix.neg_mul,cvqcPrivate15_matrix_family_weight_neg] at h
    exact h
  have h10 : μ ((R*P₁-P₁*R)*A*X) = μ (FR*(A*X))/4 := by
    rw [Matrix.mul_assoc]
    have h := cvqcPrivate15_matrix_family_weight_half_right _ (-FR) (A*X) hRhalf.2 ψ
    rw [Matrix.neg_mul,cvqcPrivate15_matrix_family_weight_neg] at h
    exact h
  have h11 : μ (R*(B*P₀-P₀*B)*X) = μ (FB*X)/4 := by
    rw [Matrix.mul_assoc,hLeft R _ hR]
    exact cvqcPrivate15_matrix_family_weight_half_right _ FB X hBhalf.1 ψ
  have h12 : μ ((R*P₀-P₀*R)*B*X) = μ (FR*(B*X))/4 := by
    rw [Matrix.mul_assoc]
    exact cvqcPrivate15_matrix_family_weight_half_right _ FR (B*X) hRhalf.1 ψ
  have h13 : μ ((A*P₀-P₀*A)*R*X) = μ (FA*(R*X))/4 := by
    rw [Matrix.mul_assoc]
    exact cvqcPrivate15_matrix_family_weight_half_right _ FA (R*X) hAhalf.1 ψ
  have h14 : μ ((B*P₁-P₁*B)*R*X) = μ (FB*(R*X))/4 := by
    rw [Matrix.mul_assoc]
    have h := cvqcPrivate15_matrix_family_weight_half_right _ (-FB) (R*X) hBhalf.2 ψ
    rw [Matrix.neg_mul,cvqcPrivate15_matrix_family_weight_neg] at h
    exact h
  refine (conjugation_expansion_error_family_weight U C A B R X P₀ P₁ ψ).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 14))
  simp only [conjugation_expansion_terms,Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  dsimp only [μ,D,E,Z,FA,FB,FR,H] at h2 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [cvqcPrivate15_matrix_family_weight_neg,h2,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,add_zero]
  linarith

/-- The literal half-reflection formulas used for the control projectors in
Protocol 4 form a complementary pair with exactly the original signed Z. -/
theorem conjugation_control_half_projections (Z : Matrix I I ℂ)
    (hAdj : Zᴴ = Z) (hSquare : Z*Z = 1) :
    let P₀ := (1 / 2 : ℂ) • (1+Z)
    let P₁ := (1 / 2 : ℂ) • (1-Z)
    P₀ᴴ=P₀ ∧ P₁ᴴ=P₁ ∧ P₀*P₀=P₀ ∧ P₁*P₁=P₁ ∧ P₀+P₁=1 ∧ P₀-P₁=Z := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,hAdj]
  · simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hAdj]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,hSquare]
    module
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,hSquare]
    module
  · module
  · module

end

end QSampVerif.HNTest

end


