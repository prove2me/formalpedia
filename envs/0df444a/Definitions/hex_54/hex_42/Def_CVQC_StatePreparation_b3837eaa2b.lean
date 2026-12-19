-- Prove2me | Definitions.hex_54.hex_42.Def_CVQC_StatePreparation_b3837eaa2b
-- name    : CVQC_StatePreparation_b3837eaa2b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:40:47.551679+00:00
-- url     : https://prove2.me/theorems/54426af7-b1d4-5d61-8488-03510743a345
-- title:
--   RSP Marked Quantum Prefix
-- statement:
--   - **RSP Marked Quantum Prefix.** The selected control after learning the original attempt type. A test does not consult its next retained-position mark.
--   - **RSP Independent Marked Static Continuation.** Continuation uses the original outer request and its tag coins. Its Pauli and phase bits are a separate independent field from the inner diagnosis axes and the retained mark tape.
--   - **RSP Native Marked Static Policy.** The control formatter uses the original private keep bit. Tests emit inactive controls even when the next unused retained slot is marked.
--   - **Source Scheduled Format.** The compiled diagnosis reads the original clipped ordered ciphertext reply, and the same diagnosis coins as the original message prepass.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPMarkedQuantumPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedQuantumPrefix.lean), [Lem_QSampVerif_RSPIndependentMarkedStaticContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedStaticContinuation.lean), [Lem_QSampVerif_RSPNativeMarkedStaticPolicy](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedStaticPolicy.lean), [Lem_QSampVerif_NativeSourceScheduledFormat](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledFormat.lean), [Lem_QSampVerif_NativeSourceFormatWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFormatWords.lean), [Lem_QSampVerif_NativeSourceFormattedHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFormattedHistory.lean), [Lem_QSampVerif_NativeSourceScheduledCausality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledCausality.lean), [Lem_QSampVerif_NativeSourceScheduledSeedLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledSeedLaw.lean), [Lem_QSampVerif_NativeSourceTestCoinAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTestCoinAverage.lean), [Lem_QSampVerif_RSPMarkedCurrentAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedCurrentAverage.lean), [Lem_QSampVerif_NativeSourceFailureCoinAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFailureCoinAverage.lean), [Lem_QSampVerif_NativeSourceScheduledClean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledClean.lean), [Lem_QSampVerif_NativeSourceScheduledBranchMarginals](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceScheduledBranchMarginals.lean), [Lem_QSampVerif_NativeSourceMarkedIndexedSides](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedIndexedSides.lean), [Lem_QSampVerif_NativeSourceStoppedCounterPayoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceStoppedCounterPayoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedQuantumPrefix.lean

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

import Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
import Definitions.hex_55.hex_80.Def_CVQC_QuantumCircuits_0c4a2a1f24
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_0a.hex_48.Def_CVQC_StatePreparation_63e1b17c21
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_47.hex_cb.Def_CVQC_Compiler_7bbbddfeba
import Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
import Definitions.hex_cf.hex_07.Def_CVQC_StatePreparation_6ed65f16c2
import Definitions.hex_36.hex_45.Def_CVQC_StatePreparation_d58239e72c
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedQuantumPrefix


set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The selected control after learning the original attempt type.
A test does not consult its next retained-position mark. -/
def rspIndexedMarkedPolicy (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (tape : RSPMarkedTape modes.length) (i : ℕ) : SourceSubstitution SourceDefectFamily :=
  if rspIndexedChoice C₀ modes.length d coins i then
    tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) else .real

/-- The protected slot record is available even once substitutions stop,
so the run can continue to count marks. -/
def rspIndexedMarkedSlot (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (tape : RSPMarkedTape modes.length) (i : ℕ) : Bool × Option SourceDefectFamily :=
  if rspIndexedChoice C₀ modes.length d coins i then
    let kept := rspIndexedMarkedKept C₀ modes.length d coins i
    (SourceCounters.nextTapeMark tape.marks kept, tape.familyAt kept)
  else (false, none)

/-- The compiled chronological prefix, with the history and live state
carried together. Each stage receives only the current decoded control,
request and original independent coin block. -/
def rspRunMarkedPrefix {X : Type*} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) : ℕ → X
  | 0 => initial
  | i+1 => stage i (rspIndexedRequest C₀ d modes coins i) (coins i)
      (rspIndexedMarkedSlot C₀ d modes coins tape i) (rspIndexedMarkedPolicy C₀ d modes coins tape i)
      (rspRunMarkedPrefix C₀ d modes coins tape stage initial i)

private theorem cvqcPrivate1_keptCongr (C₀ K d i : ℕ) (a b : ℕ → RSPAttemptCoins S κ L bits) (h : ∀ j < i, a j = b j) :
    rspIndexedMarkedKept C₀ K d a i = rspIndexedMarkedKept C₀ K d b i := by
  unfold rspIndexedMarkedKept rspKeptIndices
  congr 2
  apply List.filter_congr
  intro j hj
  simp only [rspIndexedChoice, h j (List.mem_range.mp hj)]

/-- A prefix over these actual attempt controls cannot depend on an unused
original coin block, even when each stage updates entangled quantum memory. -/
theorem rspRunMarkedPrefix_coins_congr {X : Type*} (C₀ d n : ℕ) (modes : List RSPComputationMode)
    (a b : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (hCoins : ∀ j < n, a j = b j) :
    rspRunMarkedPrefix C₀ d modes a tape stage initial n = rspRunMarkedPrefix C₀ d modes b tape stage initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hCurrent := hCoins n (Nat.lt_succ_self n)
    have hPrevious (k : ℕ) (hk : k < n) := hCoins k (hk.trans (Nat.lt_succ_self n))
    have hKept := cvqcPrivate1_keptCongr C₀ modes.length d n a b hPrevious
    have hRequest := rspIndexedRequest_prefix_congr C₀ d n modes a b (fun j hj => hCoins j (Nat.lt_succ_of_le hj))
    have hPolicy : rspIndexedMarkedPolicy C₀ d modes a tape n = rspIndexedMarkedPolicy C₀ d modes b tape n := by
      simp only [rspIndexedMarkedPolicy, hKept, rspIndexedChoice, hCurrent]
      rfl
    have hSlot : rspIndexedMarkedSlot C₀ d modes a tape n = rspIndexedMarkedSlot C₀ d modes b tape n := by
      simp only [rspIndexedMarkedSlot, hKept, rspIndexedChoice, hCurrent]
      rfl
    simp only [rspRunMarkedPrefix, hRequest, hCurrent, hPolicy, hSlot, ih hPrevious]

/-- If a retained slot has not yet been reached, changing its mark or
family cannot alter any preceding quantum or classical state. -/
theorem rspRunMarkedPrefix_unreached_slots {X : Type*} (C₀ d cut n : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (hMarks : ∀ j : Fin modes.length, j.val < cut → aux₀.marks j = aux₁.marks j)
    (hFamily : ∀ j : Fin modes.length, j.val < cut → aux₀.families j = aux₁.families j)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ cut) :
    rspRunMarkedPrefix C₀ d modes coins aux₀ stage initial n = rspRunMarkedPrefix C₀ d modes coins aux₁ stage initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let choose := rspIndexedChoice C₀ modes.length d coins
    let slots := rspKeptIndices choose modes.length
    have hGrow : (slots n).length ≤ (slots (n+1)).length := by
      dsimp only [slots]
      rw [rspKeptIndices_succ]
      split <;> simp
    have hPrevious := ih (hGrow.trans hLimit)
    suffices hControls :
      rspIndexedMarkedPolicy C₀ d modes coins aux₀ n = rspIndexedMarkedPolicy C₀ d modes coins aux₁ n ∧
      rspIndexedMarkedSlot C₀ d modes coins aux₀ n = rspIndexedMarkedSlot C₀ d modes coins aux₁ n by
      simp only [rspRunMarkedPrefix, hPrevious, hControls.1, hControls.2]
    unfold rspIndexedMarkedPolicy rspIndexedMarkedSlot
    by_cases hChoose : rspIndexedChoice C₀ modes.length d coins n = true
    · simp only [hChoose, if_true]
      change aux₀.substitution d (slots n).length = aux₁.substitution d (slots n).length ∧
        (SourceCounters.nextTapeMark aux₀.marks (slots n).length, aux₀.familyAt (slots n).length) =
        (SourceCounters.nextTapeMark aux₁.marks (slots n).length, aux₁.familyAt (slots n).length)
      by_cases hFit : (slots n).length < modes.length
      · have hNext : (slots (n+1)).length = (slots n).length + 1 := by
          dsimp only [slots] at hFit ⊢
          rw [rspKeptIndices_succ]
          have hc : choose n = true := hChoose
          simp [hc, hFit]
        have hBelow : (slots n).length < cut := by
          change (slots (n+1)).length ≤ cut at hLimit
          omega
        refine ⟨aux₀.substitution_prefix_congr aux₁ d _ (fun j hj => hMarks j (hj.trans_lt hBelow))
          (fun j hj => hFamily j (hj ▸ hBelow)), ?_⟩
        simp only [SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit, dite_true,
          hMarks ⟨(slots n).length, hFit⟩ hBelow, hFamily ⟨(slots n).length, hFit⟩ hBelow]
      · simp [RSPMarkedTape.substitution, SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit]
    · simp [hChoose]

/-- Reading the actual completed source cycle by cycle, the branch mass
from its native operator depends only on original coin blocks already used. -/
theorem rspRunMarkedPrefix_update_future {X : Type*} (S : QFHEScheme) (κ L bits C₀ d n N : ℕ)
    (modes : List RSPComputationMode) (blocks : Fin N → Qubits (rspAttemptCoinWidth S κ L bits))
    (j : Fin N) (new : Qubits (rspAttemptCoinWidth S κ L bits)) (h : n ≤ j.val) (aux : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) :
    let e := rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits)
    let a := fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm (Function.update blocks j new)))
    let b := fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))
    rspRunMarkedPrefix C₀ d modes a aux stage initial n = rspRunMarkedPrefix C₀ d modes b aux stage initial n := by
  dsimp only
  apply rspRunMarkedPrefix_coins_congr
  intro k hk
  let i : Fin N := ⟨k, ((hk.trans_le h).trans j.isLt)⟩
  rw [← show i.val = k from rfl, rspAttemptCoinsAt_block S κ L bits N _ i, rspAttemptCoinsAt_block S κ L bits N _ i,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne]
  exact fun he => (Nat.ne_of_lt (hk.trans_le h)) (congrArg Fin.val he)

private theorem cvqcPrivate1_sourceKeepBlock_mean (S : QFHEScheme) (κ L bits C₀ K d : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    ((2 : ℝ) ^ rspAttemptCoinWidth S κ L bits)⁻¹ *
      (∑ block : Qubits (rspAttemptCoinWidth S κ L bits),
        if rspChoosePreparation C₀ K d (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep then 1 else 0) =
      (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits := by
  let W := rspAttemptCoinWidth S κ L bits
  let tail := (2 : ℝ) ^ ((bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L +
    S.encCoins κ (Question.frameWidth 9))
  have hCard (u : ℕ) : Fintype.card (Qubits u) = 2 ^ u := (Fintype.card_congr (bitsEquivFin u)).trans (Fintype.card_fin _)
  have hSplit (g : Qubits bits → ℝ) :
      (∑ block : Qubits W, g (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep) =
        tail * ∑ keep : Qubits bits, g keep := by
    rw [rspAttemptCoinBlock_sum S κ L bits (fun r => g r.keep)]
    simp only [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, tail, pow_add,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro keep _
    ring
  have hKeep : (∑ coin : Qubits bits, if rspChoosePreparation C₀ K d coin then (1 : ℝ) else 0) =
      (rspKeepThreshold C₀ K d bits : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, rspChoosePreparation_count C₀ K d bits hC hd hdK, mul_one]
  change ((2 : ℝ)^W)⁻¹ * (∑ block : Qubits W,
    (fun coin => if rspChoosePreparation C₀ K d coin then (1 : ℝ) else 0)
      (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep) = _
  rw [hSplit (fun coin => if rspChoosePreparation C₀ K d coin then (1 : ℝ) else 0), hKeep]
  have hWidth : (2 : ℝ)^W = (2 : ℝ)^bits * tail := by
    dsimp only [W, tail, rspAttemptCoinWidth]
    simp only [pow_add]
    ring
  rw [hWidth]
  have hPos : 0 < tail := by unfold tail; positivity
  field_simp

/-- For a chronological quantum or classical prefix on the original fair
seed, the next keep branch has its exact implemented probability. The
prefix observable can use every occupied old record and the full memory. -/
theorem rspRunMarkedPrefix_keep_factor {X : Type*} (S : QFHEScheme) (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (j : Fin N) (aux : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (value : X → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let e := rspCoinTapeBlocks N W
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let mass := fun blocks => value (rspRunMarkedPrefix C₀ d modes
      (fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))) aux stage initial j.val)
    (∑ blocks : Fin N → Qubits W, (∏ i, μ (blocks i)) * mass blocks *
        (if rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits 0 (List.ofFn (blocks j))).keep then 1 else 0)) =
      (rspKeepThreshold C₀ modes.length d bits : ℝ) / (2 : ℝ)^bits *
        ∑ blocks : Fin N → Qubits W, (∏ i, μ (blocks i)) * mass blocks := by
  dsimp only
  let W := rspAttemptCoinWidth S κ L bits
  let e := rspCoinTapeBlocks N W
  let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
  let mass := fun blocks => value (rspRunMarkedPrefix C₀ d modes
    (fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))) aux stage initial j.val)
  let isKeep (block : Qubits W) : ℝ :=
    if rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep then 1 else 0
  have hBlind (a b : Fin N → Qubits W) (hSame : ∀ i, i ≠ j → a i = b i) : mass a = mass b := by
    have hUpdate : Function.update b j (a j) = a := by
      funext i
      by_cases hi : i = j
      · subst i
        simp
      · rw [Function.update_of_ne hi, hSame i hi]
    have hRun := rspRunMarkedPrefix_update_future S κ L bits C₀ d j.val N modes b j (a j) le_rfl aux stage initial
    dsimp only at hRun
    rw [hUpdate] at hRun
    exact congrArg value hRun
  have hNorm : ∑ a, μ a = 1 := by
    have hc : Fintype.card (Qubits W) = 2 ^ W := (Fintype.card_congr (bitsEquivFin W)).trans (Fintype.card_fin _)
    simp [μ, Finset.sum_const, hc, nsmul_eq_mul]
  change (∑ blocks, (∏ i, μ (blocks i)) * mass blocks * isKeep (blocks j)) = _
  rw [independentTapeCoordinate_factor j μ isKeep mass hNorm hBlind]
  congr 1
  rw [show (∑ a, μ a * isKeep a) = ((2 : ℝ)^W)⁻¹ * ∑ a, isKeep a from (Finset.mul_sum ..).symm]
  exact cvqcPrivate1_sourceKeepBlock_mean S κ L bits C₀ modes.length d hC hd hdK

/-- For a fixed original source tape, conditioning on a chronological
prefix leaves the next unused dyadic mark and family at their original
law, even for a prefix observable on the entire entangled memory. -/
theorem rspRunMarkedPrefix_roundedFamily_factor {X : Type*} {families : ℕ}
    (C₀ d n : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (decodeFamily : Fin families → SourceDefectFamily) (coeff : Fin families → ℝ) (C r : ℝ) (precision : ℕ)
    (hC : 0 < C) (hCoeff : (∑ j, |coeff j|) ≤ C) (hr : r ∈ Set.Icc 0 1) (j : Fin modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (value : X → ℝ) (v : Option (Fin families) → ℝ)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ j.val) :
    let μ := sourceMarkRounded coeff C r precision
    let m := FiniteDyadicRounding.law (2 ^ precision) (sourceMarkCoin r) false
    let f := FiniteDyadicRounding.law (2 ^ precision) (sourceFamilyCoin coeff C) none
    let mass := fun z : Fin modes.length → Bool × Option (Fin families) => value (rspRunMarkedPrefix C₀ d modes coins
      ⟨fun i => (z i).1, fun i => (z i).2.map decodeFamily⟩ stage initial n)
    (∑ z : Fin modes.length → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z *
        (if (z j).1 then v (z j).2 else 0)) =
      (m true * ∑ a, f a * v a) * ∑ z : Fin modes.length → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z := by
  dsimp only
  apply markedFreshRoundedFamily_factor coeff C r precision hC hCoeff hr j _ _ v
  intro a b hSame
  apply congrArg value
  apply rspRunMarkedPrefix_unreached_slots C₀ d j.val n modes coins _ _ stage initial _ _ hLimit
  · intro i hi
    exact congrArg Prod.fst (hSame i (Fin.ne_of_lt hi))
  · intro i hi
    exact congrArg (fun p => p.2.map decodeFamily) (hSame i (Fin.ne_of_lt hi))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticContinuation


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate HonestSourceEval UnaryTupleArithmetic Turing

private theorem cvqcPrivate2_staticContinuation_modeIndex (m : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (m,c)).val = 4*m.codeBit.toNat+c.val := by
  have h : (finTwoEquiv.symm m.codeBit).val = m.codeBit.toNat := by cases m <;> rfl
  change c.val + 4 * (finTwoEquiv.symm m.codeBit).val = _
  rw [h,Nat.add_comm]

/-- Continuation uses the original outer request and its tag coins. Its
Pauli and phase bits are a separate independent field from the inner
diagnosis axes and the retained mark tape. -/
def independentMarkedStaticContinuationSetting {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d i : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (aux : RSPMarkedTape modes.length) (twirl : Qubits 19) (phase : Bool) : MarkedContinuationSetting :=
  let ordinal := rspIndexedCodeIndex C₀ d modes coins i
  let mode := markedModeIndex.symm ⟨ordinal.val-1,by have := ordinal.isLt; omega⟩
  ⟨rspIndexedMarkedPolicy C₀ d modes coins aux i,
    rspPreparationAxes mode.1 mode.2 (sampleRSPTagAxes bits (coins i).tags),twirl,phase⟩

theorem independentMarkedStaticContinuation_axes {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d i : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (aux : RSPMarkedTape modes.length) (twirl : Qubits 19) (phase : Bool) (W : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes coins i = .prepare W) :
    (independentMarkedStaticContinuationSetting C₀ d i modes coins aux twirl phase).axes = W := by
  let pick := rspIndexedChoice C₀ modes.length d coins
  let rank := (rspKeptIndices pick modes.length i).length
  let m := modes.getD rank .computational
  let c := bitsEquivFin 2 (coins i).equatorial
  have hReq : (if pick i then .prepare (rspPreparationAxes m c (sampleRSPTagAxes bits (coins i).tags))
      else .test (sourceTrial (sampleSourceCoins (bits+120) (coins i).test))) = RSPAttemptRequest.prepare W := hRequest
  by_cases hKeep : pick i = true
  · rw [if_pos hKeep] at hReq
    have hOrdinal : rspIndexedCodeIndex C₀ d modes coins i = (markedModeIndex (m,c)).succ := by
      change rspRequestCodeIndex (pick i) m c = _
      apply Fin.ext
      rw [hKeep,rspRequestCodeIndex_value,Fin.val_succ,cvqcPrivate2_staticContinuation_modeIndex]
      simp only [Bool.toNat_true,one_ne_zero,if_false]
      omega
    have hMode : (⟨(rspIndexedCodeIndex C₀ d modes coins i).val-1,by
        have := (rspIndexedCodeIndex C₀ d modes coins i).isLt; omega⟩ : Fin 8) = markedModeIndex (m,c) := by
      apply Fin.ext
      change (rspIndexedCodeIndex C₀ d modes coins i).val-1 = _
      simpa only [Fin.val_succ,Nat.add_sub_cancel] using congrArg (fun j : Fin 9 => j.val-1) hOrdinal
    simp only [independentMarkedStaticContinuationSetting]
    rw [hMode,Equiv.symm_apply_apply]
    exact RSPAttemptRequest.prepare.inj hReq
  · rw [if_neg hKeep] at hReq
    cases hReq

/-- One uniform bounded-stack program writes the native continuation
record from the same presampled source and marked tape. -/
theorem independentMarkedStaticContinuation_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (original : Str)
        (aux : RSPMarkedTape modes.length) (twirl : Qubits 19) (phase : Bool),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j original
        f (tup [rspIndexedMarkedStaticInput C₀ d κ L bits (2*i) modes original aux,List.ofFn twirl ++ [phase]]) =
          List.ofFn (independentMarkedStaticContinuationSetting C₀ d i modes coins aux twirl phase).record := by
  obtain ⟨pack,hPack,hPacked⟩ := rspIndexedMarkedStaticPacking_polytime hS
  obtain ⟨ordinal,hOrdinal,hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins,hCoins,hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨emit,hEmit,hEmitted⟩ := rspMarkedContinuationRecord_polytime
  obtain ⟨isKeep,hIsKeep,hKeepVal⟩ := min (constant 1) (argument (0 : Fin 1))
  obtain ⟨mode,hMode,hModeVal⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨request,hRequest,hReadRequest⟩ := tupField_polytime (0 : Fin 6)
  obtain ⟨tag,hTag,hReadTag⟩ := tupField_polytime (2 : Fin 6)
  let indexed := request ∘ field 0
  let order := selfDelim ∘ ordinal ∘ indexed
  have hIndexed : PolyTimeComputable indexed := hRequest.comp (hField 0)
  have hOrder : PolyTimeComputable order := StringTransducers.selfDelim_polytime.comp (hOrdinal.comp hIndexed)
  let getTags := tag ∘ coins ∘ field 0 ∘ indexed
  have hGetTags : PolyTimeComputable getTags := hTag.comp (hCoins.comp ((hField 0).comp hIndexed))
  let selected := field 1 ∘ field 1 ∘ pack ∘ field 0
  have hSelected : PolyTimeComputable selected := (hField 1).comp ((hField 1).comp (hPack.comp (hField 0)))
  let idle := StringTransducers.rewriteBits (rspMarkedPolicyWord 0 0 false none) [] (fun _ => [])
  let choice : Fin 2 → Str → Str := ![idle,selected]
  have hChoice (j : Fin 2) : PolyTimeComputable (choice j) := by
    fin_cases j
    · exact StringTransducers.rewriteBits_polytime ..
    · exact hSelected
  obtain ⟨pick,hPick,hPicked⟩ := finiteProgramChoice_polytime choice hChoice
  have hId : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  let policy (w : Str) := pick (tup [isKeep (order w),w])
  have hPolicy : PolyTimeComputable policy := hPick.comp ((hIsKeep.comp hOrder).tup2 hId)
  let args (w : Str) := tup [policy w,mode (order w),getTags w,field 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [policy,mode ∘ order,getTags,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hPolicy
    · exact hMode.comp hOrder
    · exact hGetTags
    · exact hField 1
  refine ⟨emit ∘ args,hEmit.comp hArgs,?_⟩
  intro C₀ d κ L bits i modes original aux twirl phase hC hd hK cs
  let static := rspIndexedMarkedStaticInput C₀ d κ L bits (2*i) modes original aux
  let extra := List.ofFn twirl ++ [phase]
  let w := tup [static,extra]
  let src := rspIndexedRequestInput C₀ d κ L bits i modes original
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits original,unary i]
  let rank := rspIndexedMarkedKept C₀ modes.length d cs i
  let idx := rspIndexedCodeIndex C₀ d modes cs i
  let me := markedModeIndex.symm ⟨idx.val-1,by have := idx.isLt; omega⟩
  let go := rspIndexedChoice C₀ modes.length d cs i
  let prior := if rank < modes.length then SourceCounters.tapeCount aux.marks rank else d
  let mark := SourceCounters.nextTapeMark aux.marks rank
  let member := aux.familyAt rank
  have hFirst : field 0 w = static := hRead 0 ![static,extra]
  have hLast : field 1 w = extra := hRead 1 ![static,extra]
  have hSrc : indexed w = src := by
    have hWord : static = tup [src,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary 0] := by
      simp only [static,rspIndexedMarkedStaticInput,src,Nat.mul_div_cancel_left i (by decide : 0 < 2),Nat.mul_mod_right]
    have hReadSrc : request (tup [src,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary 0]) = src :=
      hReadRequest ![src,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary 0]
    exact (congrArg request (hFirst.trans hWord)).trans hReadSrc
  have hRow : field 0 src = row := hRead 0 ![row,rspModeWord modes]
  have hOrderVal : order w = input (![idx.val] : Fin 1 → ℕ) := by
    have hOrdVal : ordinal src = unary idx.val := hOrd C₀ d κ L bits i modes original hC hd hK
    have hOne : selfDelim (unary idx.val) = input (![idx.val] : Fin 1 → ℕ) := by simp [input,tup]
    exact (congrArg (selfDelim ∘ ordinal) hSrc).trans ((congrArg selfDelim hOrdVal).trans hOne)
  have hModeRead : mode (order w) = unary (markedModeIndex me).val := by
    rw [hOrderVal,hModeVal,Equiv.apply_symm_apply]
    rfl
  have hTags : getTags w = List.ofFn (cs i).tags := by
    have h := hCoin C₀ modes.length d κ L bits i original
    have hTagField : tag (cs i).encode = List.ofFn (cs i).tags := by
      rw [RSPAttemptCoins.encode_fields]
      exact hReadTag (cs i).fields
    exact (congrArg (tag ∘ coins ∘ field 0) hSrc).trans
      ((congrArg (tag ∘ coins) hRow).trans ((congrArg tag h).trans hTagField))
  have hPackedVal : pack static = tup [unary 0,tup [src,rspMarkedPolicyWord prior d mark member]] := by
    have h := hPacked C₀ d κ L bits (2*i) modes original aux hC hd hK
    simpa only [static,rank,cs,prior,mark,member,src,rspMarkedRuntimeInput,
      Nat.mul_div_cancel_left i (by decide : 0 < 2),Nat.mul_mod_right] using h
  have hPolicyVal : selected w = rspMarkedPolicyWord prior d mark member := by
    let word := rspMarkedPolicyWord prior d mark member
    have hp₀ : field 1 (tup [unary 0,tup [src,word]]) = tup [src,word] := hRead 1 ![unary 0,tup [src,word]]
    have hp₁ : field 1 (tup [src,word]) = word := hRead 1 ![src,word]
    exact (congrArg (field 1 ∘ field 1 ∘ pack) hFirst).trans
      ((congrArg (field 1 ∘ field 1) hPackedVal).trans ((congrArg (field 1) hp₀).trans hp₁))
  have hGo : isKeep (order w) = unary (finTwoEquiv.symm go).val := by
    rw [hOrderVal,hKeepVal]
    change unary (min 1 idx.val) = _
    have hIdx : idx.val = if go then 1 + 4 * (modes.getD rank .computational).codeBit.toNat +
        (bitsEquivFin 2 (cs i).equatorial).val else 0 := by
      change (rspRequestCodeIndex go (modes.getD rank .computational) (bitsEquivFin 2 (cs i).equatorial)).val = _
      rw [rspRequestCodeIndex_value]
      cases go <;> rfl
    rw [hIdx]
    cases go
    · rfl
    · change unary (min 1 (1+4*(modes.getD rank .computational).codeBit.toNat+
          (bitsEquivFin 2 (cs i).equatorial).val)) = unary 1
      rw [min_eq_left (by omega)]
  have hRun (seen budget : ℕ) (marked : Bool) (family : Option SourceDefectFamily) :
      emit (tup [rspMarkedPolicyWord seen budget marked family,unary (markedModeIndex me).val,
        List.ofFn (cs i).tags,extra]) =
      List.ofFn (MarkedContinuationSetting.mk (sourceSubstitution seen budget marked family)
        (rspPreparationAxes me.1 me.2 (sampleRSPTagAxes bits (cs i).tags)) twirl phase).record :=
    hEmitted seen budget marked family me.1 me.2 (cs i).tags twirl phase
  change emit (args w) = _
  have hArgsVal : args w = tup [policy w,unary (markedModeIndex me).val,List.ofFn (cs i).tags,extra] := by
    simp only [args,hModeRead,hTags,hLast]
  rw [hArgsVal,show policy w = choice (finTwoEquiv.symm go) w by
    unfold policy; rw [hGo,hPicked]]
  change emit _ = List.ofFn (MarkedContinuationSetting.mk (if go then aux.substitution d rank else .real)
    (rspPreparationAxes me.1 me.2 (sampleRSPTagAxes bits (cs i).tags)) twirl phase).record
  cases go with
  | false =>
    have hIdle : choice (finTwoEquiv.symm false) w = rspMarkedPolicyWord 0 0 false none := by
      change idle w = _
      simp [idle,StringTransducers.rewriteBits]
    exact (congrArg (fun word => emit (tup [word,unary (markedModeIndex me).val,List.ofFn (cs i).tags,extra])) hIdle).trans
      (hRun 0 0 false none)
  | true =>
    have hSub : sourceSubstitution prior d mark member = aux.substitution d rank := aux.substitution_eq_static d rank
    have hh := (congrArg (fun word => emit (tup [word,unary (markedModeIndex me).val,List.ofFn (cs i).tags,extra]))
      hPolicyVal).trans (hRun prior d mark member)
    exact hh.trans (congrArg (fun p => List.ofFn
      (MarkedContinuationSetting.mk p (rspPreparationAxes me.1 me.2 (sampleRSPTagAxes bits (cs i).tags)) twirl phase).record) hSub)

/-- Read the original mark and family banks and the independent native
twirl and phase wires of the current attempt. -/
def independentMarkedStaticContinuationFields {size width : ℕ} (C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (twirl : Fin 19 ↪ Fin width) (phase : Fin width) : Template width :=
  tuple [rspMarkedStaticTemplate C₀ d κ L bits (2*i) modes A,
    List.ofFn (Sum.inr ∘ twirl) ++ [Sum.inr phase]]

theorem independentMarkedStaticContinuation_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode)
        (A : NativeMarkedTapeLayout size modes.length width) (twirl : Fin 19 ↪ Fin width) (phase : Fin width)
        (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ j, x (A.mark j) = aux.marks j) →
        (∀ j l, x (A.family j l) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ A.original))
        f (instantiate x (independentMarkedStaticContinuationFields C₀ d κ L bits i modes A twirl phase)) =
          List.ofFn (independentMarkedStaticContinuationSetting C₀ d i modes coins aux (x ∘ twirl) (x phase)).record := by
  obtain ⟨f,⟨M⟩,hM⟩ := independentMarkedStaticContinuation_polytime hS
  refine ⟨f,M,?_⟩
  intro size width C₀ d κ L bits i modes A twirl phase x aux hC hd hK hMark hFamily
  have hStatic := rspMarkedStaticTemplate_instantiate C₀ d κ L bits (2*i) modes A x aux hMark hFamily
  have hFresh : instantiate x (List.ofFn (Sum.inr ∘ twirl) ++ [Sum.inr phase]) =
      List.ofFn (x ∘ twirl) ++ [x phase] := by
    simp only [instantiate,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  simp only [independentMarkedStaticContinuationFields,instantiate_tuple,List.map_cons,List.map_nil,hStatic,hFresh]
  exact hM C₀ d κ L bits i modes (List.ofFn (x ∘ A.original)) aux (x ∘ twirl) (x phase) hC hd hK

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedStaticPolicy


set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate Turing

/-- The control formatter uses the original private keep bit. Tests emit
inactive controls even when the next unused retained slot is marked. -/
theorem rspIndexedMarkedPolicyRecord_polytime {S : QFHEScheme} (hS : S.Efficient) (right : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        f (rspIndexedMarkedStaticInput C₀ d κ L bits round modes tape marked) =
          List.ofFn (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins marked (round/2))) := by
  obtain ⟨pack,hPack,hp⟩ := rspIndexedMarkedStaticPacking_polytime hS
  obtain ⟨keep,hKeep,hk⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨policy,hPolicy,hpCode⟩ := markedPolicyRecord_polytime right
  obtain ⟨first,hFirst,hf⟩ := tupField_polytime (0 : Fin 6)
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let clip := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hClip : PolyTimeComputable clip := StringTransducers.rewriteBits_polytime ..
  let picked := field 1 ∘ field 1 ∘ pack
  let pick := clip ∘ keep ∘ field 0 ∘ first
  let no : Str → Str := StringTransducers.rewriteBits (List.ofFn (markedPolicyRecord right .real)) [] (fun _ => [])
  let cases : Fin 2 → Str → Str := ![no,policy]
  have hCases (j : Fin 2) : PolyTimeComputable (cases j) := by
    fin_cases j
    · exact StringTransducers.rewriteBits_polytime ..
    · exact hPolicy
  obtain ⟨emit,hEmit,he⟩ := finiteProgramChoice_polytime cases hCases
  refine ⟨fun w => emit (tup [pick w,picked w]),
    hEmit.comp ((hClip.comp (hKeep.comp ((hField 0).comp hFirst))).tup2 ((hField 1).comp ((hField 1).comp hPack))), ?_⟩
  intro C₀ d κ L bits round modes tape marked hC hd hK coins
  let i := round / 2
  let w := rspIndexedMarkedStaticInput C₀ d κ L bits round modes tape marked
  let request := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let keepInput := tup [rspReplayHeader C₀ modes.length d κ L bits tape,unary i]
  let kept := rspIndexedMarkedKept C₀ modes.length d coins i
  let prior := if kept < modes.length then SourceCounters.tapeCount marked.marks kept else d
  let mark := SourceCounters.nextTapeMark marked.marks kept
  let member := marked.familyAt kept
  let policyWord := rspMarkedPolicyWord prior d mark member
  let retain := rspIndexedChoice C₀ modes.length d coins i
  have hRequest : first w = request :=
    hf ![request,marked.markWord,tup marked.familyWords,unary modes.length,unary d,unary (round % 2)]
  have hKeepInput : field 0 request = keepInput :=
    hRead 0 ![keepInput,rspModeWord modes]
  have hPacked : pack w = tup [unary (round%2),tup [request,policyWord]] :=
    hp C₀ d κ L bits round modes tape marked hC hd hK
  have hPicked : picked w = policyWord := by
    change field 1 (field 1 (pack w)) = _
    rw [hPacked,show field 1 (tup [unary (round%2),tup [request,policyWord]]) = _ from hRead 1 ![_,_]]
    exact hRead 1 ![request,policyWord]
  have hPick : pick w = unary retain.toNat := by
    change clip (keep (field 0 (first w))) = _
    rw [hRequest,hKeepInput]
    have hk' : keep keepInput = [retain] := hk C₀ modes.length d κ L bits i tape hC hd hK
    rw [hk']
    cases retain <;> rfl
  have hSub : sourceSubstitution prior d mark member = marked.substitution d kept :=
    marked.substitution_eq_static d kept
  change emit (tup [pick w,picked w]) = _
  rw [hPick,hPicked]
  change emit (tup [unary retain.toNat,policyWord]) =
    List.ofFn (markedPolicyRecord right (if retain then marked.substitution d kept else .real))
  cases retain
  · rw [show unary false.toNat = unary (0 : Fin 2).val from rfl,he 0]
    simp [cases,no,StringTransducers.rewriteBits]
  · rw [show unary true.toNat = unary (1 : Fin 2).val from rfl,he 1]
    change policy policyWord = List.ofFn (markedPolicyRecord right (marked.substitution d kept))
    exact (hpCode prior d mark member).trans (congrArg (List.ofFn ∘ markedPolicyRecord right) hSub)

/-- The executable controller reads the same original seed and sampled
mark and family records as the physical marked message prepass. -/
theorem rspIndexedMarkedPolicyRecord_machine {S : QFHEScheme} (hS : S.Efficient) (right : Bool) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode)
        (A : NativeMarkedTapeLayout size modes.length width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ j, x (A.mark j) = aux.marks j) →
        (∀ j l, x (A.family j l) = decide (sourceDefectFamilyIndex (aux.families j) = l)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ A.original))
        f (instantiate x (rspMarkedStaticTemplate C₀ d κ L bits (2*i) modes A)) =
          List.ofFn (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins aux i)) := by
  obtain ⟨f,⟨M⟩,hM⟩ := rspIndexedMarkedPolicyRecord_polytime hS right
  refine ⟨f,M,?_⟩
  intro size width C₀ d κ L bits i modes A x aux hC hd hK hMark hFamily coins
  rw [rspMarkedStaticTemplate_instantiate C₀ d κ L bits (2*i) modes A x aux hMark hFamily]
  simpa only [Nat.mul_div_cancel_left i (by decide : 0 < 2)] using
    hM C₀ d κ L bits (2*i) modes (List.ofFn (x ∘ A.original)) aux hC hd hK

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceScheduledFormat


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout HonestSourceEval
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def diagnosisWord {original rounds rawWidth : ℕ} (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (i : Fin rounds) (code : Str) (clip : ℕ) : Template (width original rounds modes.length bits + rawWidth) :=
  let K := modes.length
  let e := coreWire (width original rounds K bits) rawWidth
  let raw : Template (width original rounds K bits + rawWidth) :=
    List.ofFn (fun j => Sum.inr (packetWire (width original rounds K bits) rawWidth j))
  independentMarkedStaticDiagnosisFields ((originalCoins original rounds K bits).trans e) C₀ d κ L bits i.val modes
    ((marks original rounds K bits).trans e) ((families original rounds K bits).trans e)
    ((diagnosisCoins original rounds K bits i).trans e) code (raw.take clip)

def continuationWord {original rounds : ℕ} (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) :
    Template (width original rounds modes.length bits) :=
  independentMarkedStaticContinuationFields C₀ d κ L bits i.val modes (tapeLayout original rounds modes.length bits)
    (twirlCoins original rounds modes.length bits i) (phaseCoin original rounds modes.length bits i)

def policyWord {original rounds : ℕ} (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) :
    Template (width original rounds modes.length bits) :=
  rspMarkedStaticTemplate C₀ d κ L bits (2*i.val) modes (tapeLayout original rounds modes.length bits)

/-- The compiled diagnosis reads the original clipped ordered ciphertext
reply, and the same diagnosis coins as the original message prepass. -/
theorem diagnosisWord_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
    ∀ (original rounds rawWidth bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
      (code : Str) (clip : ℕ) (x : Qubits (width original rounds modes.length bits + rawWidth))
      (tape : RSPMarkedTape modes.length),
    1 ≤ C₀ → 0 < d → d ≤ modes.length →
    let K := modes.length
    let coins := x ∘ coreWire (width original rounds K bits) rawWidth
    let reply := (List.ofFn (x ∘ packetWire (width original rounds K bits) rawWidth)).take clip
    (∀ j, coins (marks original rounds K bits j) = tape.marks j) →
    (∀ j k, coins (families original rounds K bits (j,k)) = decide (sourceDefectFamilyIndex (tape.families j) = k)) →
    f (instantiate x (diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip)) =
      markedDefectPayload (independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes
        (List.ofFn (coins ∘ originalCoins original rounds K bits)) tape
        (coins ∘ diagnosisCoins original rounds K bits i) reference code reply) := by
  obtain ⟨f,D,hD⟩ := independentMarkedStaticDiagnosis_settingMachine hS reference
  refine ⟨f,D,?_⟩
  intro original rounds rawWidth bits C₀ d κ L modes i code clip x tape hC hd hK K coins reply hMark hFamily
  let e := coreWire (width original rounds K bits) rawWidth
  let raw : Template (width original rounds K bits+rawWidth) :=
    List.ofFn fun j => Sum.inr (packetWire (width original rounds K bits) rawWidth j)
  have hRaw : instantiate x (raw.take clip) = reply := by
    simp only [instantiate,raw,List.map_take,List.map_ofFn]
    rfl
  have hValue := hD ((originalCoins original rounds K bits).trans e) C₀ d κ L bits i.val modes
    ((marks original rounds K bits).trans e) ((families original rounds K bits).trans e)
    ((diagnosisCoins original rounds K bits i).trans e) code (raw.take clip) x tape hC hd hK hMark hFamily
  rw [hRaw] at hValue
  exact hValue

private noncomputable def cvqcPrivate4_outputPort {n size cap time : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (work : Fin (Padded.width M.toTM2ComputableAux cap time) ↪ Fin n) (hFit : size ≤ cap) : Fin size ↪ Fin n :=
  (Fin.castLEEmb hFit).trans ((payloadWire cap).trans ((Padded.outputWire M.toTM2ComputableAux cap time).trans work))

/-- The format stage of a concrete original attempt uses three distinct
bounded-stack programs for the diagnosis, continuation, and stopped policy. -/
noncomputable def placedFormat {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)+reserved)))
    (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)) reserved)) :
    PlacedMarkedFormat i (formatPlace n original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂) reserved i) :=
  let K := modes.length
  let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
  let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
  let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
  let base := baseWidth original rounds K bits w₀ w₁ w₂
  let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let c := policyWork w₀ w₁ w₂
  let L₀ := diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
    (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw
  let L₁ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i b
  let L₂ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i c
  let ports : MarkedFormatterPorts (base+reserved) := {
    defect := cvqcPrivate4_outputPort D (a.trans work) hFit₀
    continuation := cvqcPrivate4_outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  (PlacedMarkedFormat.abort i bank).append
    ((PlacedMarkedFormat.diagnosis ports i D C cap₀ t₀ cap₁ t₁ L₀ L₁
        (diagnosisWord (original := original) bits C₀ d κ L modes i code clip)
        (continuationWord (original := original) bits C₀ d κ L modes i) bank
        (fun j => ⟨a j,rfl⟩) (fun j => ⟨b j,rfl⟩)).append
      (PlacedMarkedFormat.controls i (cvqcPrivate4_outputPort P (c.trans work) hFit₂) P L₂
        (policyWord (original := original) bits C₀ d κ L modes i) bank (fun j => ⟨c j,rfl⟩)))

/-- The scheduled formatter preserves every initialized extraction
coordinate between the original first reply and the signed instrument. -/
theorem placedFormat_chartTarget_free {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)+reserved)))
    (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)) reserved))
    (j : Fin (regularTagWidth n)) :
    let extra := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂) + reserved
    let circuit := (placedFormat (original := original) D C P cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit
    ∀ l ∈ circuit, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n rounds extra i ((defect n).data j)) := by
  intro extra formatter l hl g hg he
  simp only [formatter,placedFormat,PlacedMarkedFormat.append,PlacedMarkedFormat.abort,PlacedMarkedFormat.diagnosis,
    PlacedMarkedFormat.controls,List.mem_append] at hl
  have hTail (a : Fin extra) : attemptPlacement n rounds extra i ((defect n).data j) ≠ arenaTail n rounds extra a :=
    fun h => arenaTail_off_attempt n rounds extra i a ⟨(defect n).data j,h⟩
  rcases hl with hAbort | hPrograms | hPolicy
  · exact priorAbortLoad_chartTarget_free i j l hAbort g hg he
  · apply MarkedFormatterPorts.programCircuit_chartTarget_free _ i D C _ _ _ _ _ _ _ _ j _ _ l hPrograms g hg he
    · rintro ⟨k,hk⟩
      exact hTail _ hk.symm
    · rintro ⟨k,hk⟩
      exact hTail _ hk.symm
  · apply markedPolicyProgramCircuit_chartTarget_free i _ P _ _ j _ l hPolicy g hg he
    rintro ⟨k,hk⟩
    exact hTail _ hk.symm

/-- The whole formatter only mixes its designated machine work and its
explicit local record destinations. All counter outputs remain blank. -/
theorem placedFormat_targets {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    ∀ (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds extra))
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved)),
    let circuit := (placedFormat (original := original) D C P cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit
    ∀ l ∈ circuit, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      u ∈ Set.range bank ∨ ∃ w ∈ formatRecordWires n, attemptPlacement n rounds extra i w = u := by
  intro K w₀ w₁ w₂ base extra bank raw hRaw formatter l hl g hg u hu
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let S : MarkedFormatterPorts extra := {
    defect := cvqcPrivate4_outputPort D (a.trans work) hFit₀
    continuation := cvqcPrivate4_outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  simp only [formatter,placedFormat,PlacedMarkedFormat.append,PlacedMarkedFormat.abort,PlacedMarkedFormat.diagnosis,
    PlacedMarkedFormat.controls,List.mem_append] at hl
  rcases hl with hAbort | hPrograms | hPolicy
  · exact Or.inr ⟨outcome n .priorAbort,Or.inr (Or.inr (Or.inr rfl)),priorAbortLoad_target_eq i hAbort hg hu⟩
  · rcases S.programCircuit_target_record i D C cap₀ t₀ cap₁ t₁ _ _ _ _ hPrograms hg hu with
      ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨diagnosisWork w₀ w₁ w₂ j,hj⟩
    · exact Or.inl ⟨continuationWork w₀ w₁ w₂ j,hj⟩
    · obtain ⟨a,ha⟩ | ⟨a,ha⟩ := S.output_cases i j
      · exact Or.inr ⟨(defect n).record (.inr a),Or.inl (Or.inl ⟨.inr a,rfl⟩),ha.symm.trans hj⟩
      · exact Or.inr ⟨(continuation n).record a,Or.inl (Or.inr ⟨a,rfl⟩),ha.symm.trans hj⟩
  · rcases markedPolicyProgramCircuit_target_record i _ P _ _ hPolicy hg hu with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨policyWork w₀ w₁ w₂ j,hj⟩
    · obtain ⟨w,hw,he⟩ := markedPolicyTarget_cases (n := n) (extra := extra) i j
      apply Or.inr
      refine ⟨outcome n w,?_,he.symm.trans hj⟩
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨.inl 0,(outcome_active n).symm⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)

/-- On each occupied input branch the formatter installs all three
machine records and the previous abort bit on that branch's own wires. -/
theorem placedFormat_occupied {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    let place := initialPlace n original rounds K bits w₀ w₁ w₂ reserved
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    ∀ (raw : Fin rawWidth ↪ Fin area)
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved))
      (_hRawChart : ∀ j, raw j ∉ Set.range e)
      (measured : Qubits (width original rounds K bits) → Qubits rawWidth → DefectSetting)
      (selected : Qubits (width original rounds K bits) → MarkedContinuationSetting)
      (policy : Qubits (width original rounds K bits) → SourceSubstitution SourceDefectFamily) (right : Bool)
      (ψ : QState area),
    let source₀ := (diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
      (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw).source
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → P.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax P.tm.m ≤ cap₂ →
    (∀ x, ψ x ≠ 0 → (∀ j, x (bank j) = false) ∧
      ∀ w, w ∉ Set.range (proverCore n) → x (e w) = false) →
    (∀ x, ψ x ≠ 0 → f₀ (instantiate (x ∘ source₀) word₀) = markedDefectPayload (measured (x ∘ place) (x ∘ raw))) →
    (∀ x, ψ x ≠ 0 → f₁ (instantiate (x ∘ place) word₁) = List.ofFn (selected (x ∘ place)).record) →
    (∀ x, ψ x ≠ 0 → f₂ (instantiate (x ∘ place) word₂) = List.ofFn (markedPolicyRecord right (policy (x ∘ place)))) →
    ∀ y, runLayered ((placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
      bits C₀ d κ L modes i code clip raw hRaw).circuit) ψ y ≠ 0 →
    ∃ x, ψ x ≠ 0 ∧ y ∘ place = x ∘ place ∧ y ∘ raw = x ∘ raw ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (e ((defect n).record (.inr q))) =
        defectRecordBit (measured (x ∘ place) (x ∘ raw)) (.inr q)) ∧
      y ∘ e ∘ (continuation n).record = (selected (x ∘ place)).record ∧
      y ∘ markedPolicyTarget n rounds extra i = markedPolicyRecord right (policy (x ∘ place)) ∧
      y (priorAbortPort n rounds extra i) = priorAbortRead i x ∧
      ∀ j, j ∉ Set.range bank → j ∉ Set.range e → y j = x j := by
  intro K w₀ w₁ w₂ base extra area e bank place word₀ word₁ word₂ raw hRaw hRawChart measured selected policy right ψ
    source₀ hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hReady hValue₀ hValue₁ hValue₂ y hy
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let c := policyWork w₀ w₁ w₂
  let T₀ := diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
    (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw
  let T₁ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i b
  let T₂ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i c
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let S : MarkedFormatterPorts extra := {
    defect := cvqcPrivate4_outputPort D (a.trans work) hFit₀
    continuation := cvqcPrivate4_outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  let port := cvqcPrivate4_outputPort P (c.trans work) hFit₂
  let δ := S.programCircuit i D C cap₀ t₀ cap₁ t₁ T₀ T₁ word₀ word₁
  let σ := markedPolicyProgramCircuit i port P T₂ word₂
  let old := priorAbortPort n rounds extra i
  let ψ₁ := runLayered (priorAbortLoad n rounds extra i) ψ
  let ψ₂ := runLayered δ ψ₁
  have hRun : runLayered σ ψ₂ y ≠ 0 := by
    change runLayered (priorAbortLoad n rounds extra i ++ (δ ++ σ)) ψ y ≠ 0 at hy
    simpa only [show ∀ u v : Layered area, ∀ φ, runLayered (u++v) φ = runLayered v (runLayered u φ) from
      fun _ _ _ => List.foldl_append ..] using hy
  have hBankTail (u : _) (j : _) : bank j ≠ e u :=
    fun h => arenaTail_off_attempt n rounds extra i (work j) ⟨u,h.symm⟩
  have hPlaceBank (j : _) : place j ∉ Set.range bank :=
    initialPlace_off_formatPlace n original rounds K bits w₀ w₁ w₂ reserved i j
  have hPlaceChart (j : _) : place j ∉ Set.range e :=
    arenaTail_off_attempt n rounds extra i (coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂ j))
  have hRawBank (j : _) : raw j ∉ Set.range bank := by
    rintro ⟨k,hk⟩
    exact hRaw j ⟨formatInBase original rounds K bits w₀ w₁ w₂ i k,hk⟩
  have hDWork (j : _) : T₀.work j = bank (a j) := rfl
  have hCWork (j : _) : T₁.work j = bank (b j) := rfl
  have hPWork (j : _) : T₂.work j = bank (c j) := rfl
  have hControl (j : Fin 3) : ∃ w : NativeMarkedOutcome.Wire,
      (w = .active ∨ w = .missing ∨ w = .expectedBad) ∧ markedPolicyTarget n rounds extra i j = e (outcome n w) :=
    markedPolicyTarget_cases i j
  have hPolicyOff (u : _) (hu : ∀ j, u ≠ markedPolicyTarget n rounds extra i j) :
      u ∉ Set.range (markedPolicyTarget n rounds extra i) := fun ⟨j,hj⟩ => hu j hj.symm
  have hPolicyOffOld : old ∉ Set.range (markedPolicyTarget n rounds extra i) := by
    apply hPolicyOff
    intro j hj
    obtain ⟨w,hw,he⟩ := hControl j
    have h := (outcome n).injective (e.injective (hj.trans he))
    rcases hw with rfl | rfl | rfl <;> cases h
  have hGatherOffOld : old ∉ Set.range (S.layout i).output := fun ⟨j,hj⟩ => S.output_off_outcome i j .priorAbort hj
  have hZeroOutcome (x : Qubits area) (hx : ψ x ≠ 0) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) :
      x (e (outcome n w)) = false := by
    apply (hReady x hx).2
    rintro ⟨j,hj⟩
    exact (kept n).outcomeOff w hw ⟨regularTagInputWire n j,hj⟩
  have hAbortBlank (x : Qubits area) (hx : x old = true) : ψ x = 0 := by
    by_contra hn
    exact Bool.false_ne_true ((hZeroOutcome x hn .priorAbort (by decide)).symm.trans hx)
  have hAbort (x : Qubits area) (hx : ψ₁ x ≠ 0) := priorAbortLoad_predecessor i ψ hAbortBlank x hx
  have hAbortSeed (x z : Qubits area) (hSame : ∀ j, j ≠ old → z j = x j) : z ∘ place = x ∘ place :=
    funext fun j => hSame _ (fun h => hPlaceChart j ⟨outcome n .priorAbort,h.symm⟩)
  have hAbortRaw (x z : Qubits area) (hSame : ∀ j, j ≠ old → z j = x j) : z ∘ raw = x ∘ raw :=
    funext fun j => hSame _ (fun h => hRawChart j ⟨outcome n .priorAbort,h.symm⟩)
  have hAbortSrc (x z : Qubits area) (hSame : ∀ j, j ≠ old → z j = x j) : z ∘ source₀ = x ∘ source₀ := by
    funext j
    rcases hj : (finSumFinEquiv.symm j : Fin (width original rounds K bits) ⊕ Fin rawWidth) with k | k
    · change z (Sum.elim place raw (finSumFinEquiv.symm j)) = x (Sum.elim place raw (finSumFinEquiv.symm j))
      rw [hj]
      exact congrFun (hAbortSeed x z hSame) k
    · change z (Sum.elim place raw (finSumFinEquiv.symm j)) = x (Sum.elim place raw (finSumFinEquiv.symm j))
      rw [hj]
      exact congrFun (hAbortRaw x z hSame) k
  have hBlankPayload (z : Qubits area) (hz : ψ₁ z ≠ 0) (j : Fin 90) : z ((S.layout i).output j) = false := by
    obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
    rw [hSame _ (S.output_off_outcome i j .priorAbort)]
    rcases S.output_cases i j with ⟨q,hq⟩ | ⟨q,hq⟩
    · rw [hq]
      apply (hReady x hx).2
      rintro ⟨k,hk⟩
      exact (defect n).recordOff (.inr q) ⟨regularTagInputWire n k,hk⟩
    · rw [hq]
      apply (hReady x hx).2
      rintro ⟨k,hk⟩
      exact (continuation n).recordOff q ⟨regularTagInputWire n k,hk⟩
  have hDestBank (j : Fin 90) : (S.layout i).output j ∉ Set.range bank := by
    obtain ⟨q,hq⟩ | ⟨q,hq⟩ := S.output_cases i j
    · exact fun ⟨k,hk⟩ => hBankTail _ k (hk.trans hq)
    · exact fun ⟨k,hk⟩ => hBankTail _ k (hk.trans hq)
  have hDiagnosis (z : Qubits area) (hz : ψ₂ z ≠ 0) :=
    S.programCircuit_occupied_records i D C cap₀ t₀ cap₁ t₁ T₀ T₁ word₀ word₁
      (fun x => measured (x ∘ place) (x ∘ raw)) (fun x => selected (x ∘ place))
      hFit₀ hFit₁ hTime₀ hTime₁ hCap₀ hCap₁ rfl rfl
      (fun j ⟨k,hk⟩ => diagnosisWork_ne_continuationWork w₀ w₁ w₂ k j (bank.injective hk))
      (fun j ⟨k,hk⟩ => hPlaceBank j ⟨a k,hk⟩)
      (fun j ⟨k,hk⟩ => hDestBank j ⟨a k,hk⟩) (fun j ⟨k,hk⟩ => hDestBank j ⟨b k,hk⟩) ψ₁
      (fun z hz => by
        obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
        exact ⟨fun j => (hSame _ (hBankTail _ (a j))).trans ((hReady x hx).1 (a j)),
          fun j => (hSame _ (hBankTail _ (b j))).trans ((hReady x hx).1 (b j)),hBlankPayload z hz⟩)
      (fun z hz => by
        obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
        rw [show z ∘ T₀.source = x ∘ T₀.source from hAbortSrc x z hSame,hAbortSeed x z hSame,hAbortRaw x z hSame]
        exact hValue₀ x hx)
      (fun z hz => by
        obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
        change f₁ (instantiate (z ∘ place) word₁) = _
        rw [hAbortSeed x z hSame]
        exact hValue₁ x hx) z hz
  have hOutSeed {z x : Qubits area}
      (hSame : ∀ j, j ∉ Set.range T₀.work → j ∉ Set.range T₁.work → j ∉ Set.range (S.layout i).output → z j = x j) :
      z ∘ place = x ∘ place := by
    funext j
    apply hSame _ (fun ⟨k,hk⟩ => hPlaceBank j ⟨a k,hk⟩) (fun ⟨k,hk⟩ => hPlaceBank j ⟨b k,hk⟩)
    rintro ⟨k,hk⟩
    rcases S.output_cases i k with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact hPlaceChart j ⟨_,hq.symm.trans hk⟩
    · exact hPlaceChart j ⟨_,hq.symm.trans hk⟩
  have hPolicyReady (z : Qubits area) (hz : ψ₂ z ≠ 0) :
      (∀ j, z (T₂.work j) = false) ∧ ∀ j, z (markedPolicyTarget n rounds extra i j) = false := by
    obtain ⟨u,hu,hSame,_,_⟩ := hDiagnosis z hz
    obtain ⟨x,hx,hEarlier,_⟩ := hAbort u hu
    constructor
    · intro j
      calc
        z (T₂.work j) = u (T₂.work j) := hSame _
          (fun ⟨k,hk⟩ => diagnosisWork_ne_policyWork w₀ w₁ w₂ k j (bank.injective hk))
          (fun ⟨k,hk⟩ => continuationWork_ne_policyWork w₀ w₁ w₂ k j (bank.injective hk))
          (fun ⟨k,hk⟩ => hDestBank k ⟨c j,hk.symm⟩)
        _ = x (T₂.work j) := hEarlier _ (hBankTail _ (c j))
        _ = false := (hReady x hx).1 _
    · intro j
      obtain ⟨w,hw,he⟩ := hControl j
      rw [he]
      have hBefore : e (outcome n w) ≠ old := by
        intro hh
        exact hPolicyOffOld ⟨j,he.trans hh⟩
      rw [hSame _ (fun ⟨k,hk⟩ => hBankTail _ (a k) hk) (fun ⟨k,hk⟩ => hBankTail _ (b k) hk)
        (fun ⟨k,hk⟩ => S.output_off_outcome i k w hk),hEarlier _ hBefore]
      exact hZeroOutcome x hx w (by rcases hw with rfl | rfl | rfl <;> decide)
  have hPolicyValue (z : Qubits area) (hz : ψ₂ z ≠ 0) :
      f₂ (instantiate (z ∘ T₂.source) word₂) = List.ofFn (markedPolicyRecord right (policy (z ∘ place))) := by
    obtain ⟨u,hu,hSame,_,_⟩ := hDiagnosis z hz
    obtain ⟨x,hx,hEarlier,_⟩ := hAbort u hu
    change f₂ (instantiate (z ∘ place) word₂) = _
    rw [hOutSeed hSame,hAbortSeed x u hEarlier]
    exact hValue₂ x hx
  obtain ⟨z,hz,hLast,hPolicy⟩ := markedPolicyProgramCircuit_occupied i port P T₂ word₂ right (policy ∘ (· ∘ place))
    hFit₂ hTime₂ hCap₂ rfl (fun j ⟨k,hk⟩ => by
      obtain ⟨w,_,hw⟩ := hControl j
      exact hBankTail _ (c k) (hk.trans hw)) ψ₂ hPolicyReady hPolicyValue y hRun
  obtain ⟨u,hu,hMid,hDefect,hCont⟩ := hDiagnosis z hz
  obtain ⟨x,hx,hFirst,hAbortBit⟩ := hAbort u hu
  have hSeed₁ := hAbortSeed x u hFirst
  have hSeed₂ := hOutSeed hMid
  have hOutside (j : Fin area) (hBank : j ∉ Set.range bank) (hChart : j ∉ Set.range e) : y j = x j := by
    have hOut : j ∉ Set.range (S.layout i).output := by
      rintro ⟨k,hk⟩
      rcases S.output_cases i k with ⟨q,hq⟩ | ⟨q,hq⟩
      · exact hChart ⟨_,hq.symm.trans hk⟩
      · exact hChart ⟨_,hq.symm.trans hk⟩
    have hPol : j ∉ Set.range (markedPolicyTarget n rounds extra i) := by
      rintro ⟨k,hk⟩
      obtain ⟨w,_,hw⟩ := hControl k
      exact hChart ⟨_,hw.symm.trans hk⟩
    have hp : j ∉ Set.range T₂.work := by
      rintro ⟨k,hk⟩
      exact hBank ⟨c k,(hPWork k).symm.trans hk⟩
    have hd : j ∉ Set.range T₀.work := by
      rintro ⟨k,hk⟩
      exact hBank ⟨a k,(hDWork k).symm.trans hk⟩
    have hc : j ∉ Set.range T₁.work := by
      rintro ⟨k,hk⟩
      exact hBank ⟨b k,(hCWork k).symm.trans hk⟩
    have hb : j ≠ old := fun h => hChart ⟨outcome n .priorAbort,h.symm⟩
    calc
      y j = z j := hLast j hp hPol
      _ = u j := hMid j hd hc hOut
      _ = x j := hFirst j hb
  have hRaw₁ := hAbortRaw x u hFirst
  have hLastLocal (v : _) (hv : e v ∉ Set.range (markedPolicyTarget n rounds extra i)) : y (e v) = z (e v) :=
    hLast _ (fun ⟨k,hk⟩ => hBankTail _ (c k) hk) hv
  refine ⟨x,hx,funext fun j => hOutside _ (hPlaceBank j) (hPlaceChart j),
    funext fun j => hOutside _ (hRawBank j) (hRawChart j),?_,?_,?_,?_,hOutside⟩
  · intro q
    rw [hLastLocal _ (fun ⟨j,hj⟩ => by
      obtain ⟨w,_,hw⟩ := hControl j
      exact defect_payload_off_outcome n q w (e.injective (hj.symm.trans hw))),hDefect q,hSeed₁,hRaw₁]
  · funext q
    change y (e ((continuation n).record q)) = _
    rw [hLastLocal _ (fun ⟨j,hj⟩ => by
      obtain ⟨w,_,hw⟩ := hControl j
      exact continuation_record_off_outcome n q w (e.injective (hj.symm.trans hw)))]
    exact (congrFun hCont q).trans (congrArg (fun v => (selected v).record q) hSeed₁)
  · exact hPolicy.trans (congrArg (markedPolicyRecord right ∘ policy) (hSeed₂.trans hSeed₁))
  · exact (hLastLocal _ hPolicyOffOld).trans
      ((hMid _ (fun ⟨k,hk⟩ => hBankTail _ (a k) hk) (fun ⟨k,hk⟩ => hBankTail _ (b k) hk) hGatherOffOld).trans hAbortBit)

/-- The current diagnosis reads the original first reply, on the
unmodified report embedding allocated by the scheduled source prepass. -/
noncomputable def scheduledReplyFormat {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    PlacedMarkedFormat i (formatPlace P.n original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂) reserved i) :=
  let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
    (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  let ports := MarkedReplyPorts.scheduledPorts (time := time) P base M hWidth i false
  let raw := ports.report.trans (arenaTail P.n rounds (base+reserved))
  placedFormat (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw
    (MarkedReplyPorts.scheduledReport_off_formatterBase (time := time) P base M hWidth i false)

noncomputable def scheduledFormattedAttempt {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) (anchor : Fin 9) :
    let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    MarkedRuntimeAttempt P.n rounds (base+reserved) :=
  let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
    (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
  let format := scheduledReplyFormat (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip
  MarkedReplyPorts.scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor

/-- Run the actual marked source arena, with the independent native
prepass and every original pair of replies in its prescribed order. -/
noncomputable def scheduledFormattedTrajectory {S : QFHEScheme} {cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (original rounds : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9) :
    let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    NativeMarkedCounterTrajectory (arenaWidth P.n rounds (base+reserved)) modes.length d :=
  let K := modes.length
  let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
  let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
  let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
  let base := baseWidth original rounds K bits w₀ w₁ w₂
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  let A := fun i => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁
    cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
  let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
  let position := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
  let seed := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits w₀ w₁ w₂)).trans
    (coreWire base reserved)
  nativeMarkedRunTrajectory (S := S) A prepass (sourceFirstDecoder code) C₀ d κ L bits clip modes seed
    (fun x => (tapeLayout original rounds K bits).read (x ∘ position))

/-- At a fixed seed and raw history, every machine computation in the
actual formatter transports only classical spectator coordinates. -/
theorem placedFormat_spectatorAmplitude {n original rounds rawWidth reserved k : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    ∀ (raw : Fin rawWidth ↪ Fin area)
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved)) (live : Fin k ↪ Fin area),
    (∀ j, arenaTail n rounds extra j ∉ Set.range live) →
    (∀ j : Fin rounds, ∀ w, w ∉ Set.range (defect n).data → attemptPlacement n rounds extra j w ∉ Set.range live) →
    (∀ j, raw j ∉ Set.range live) →
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → P.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax P.tm.m ≤ cap₂ →
    ∀ x, (∀ j, x (bank j) = false) →
    ∃ y, (∀ j, j ∉ Set.range bank → j ∉ Set.range e → y j = x j) ∧
      ∀ φ, runLayered ((placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
        bits C₀ d κ L modes i code clip raw hRaw).circuit) (Steane.spectatorAmplitude live x φ) =
        Steane.spectatorAmplitude live y φ := by
  intro K w₀ w₁ w₂ base extra area e bank word₀ word₁ word₂ raw hRaw live hTail hAttempt hRawLive
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ x hBlank
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let c := policyWork w₀ w₁ w₂
  let P₀ := diagnosisProgramLayout i raw hRaw
  let P₁ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i b
  let P₂ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i c
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let S : MarkedFormatterPorts extra := {
    defect := cvqcPrivate4_outputPort D (a.trans work) hFit₀
    continuation := cvqcPrivate4_outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  let G := S.layout (n := n) i
  let J := markedPolicyGather (n := n) i (cvqcPrivate4_outputPort P (c.trans work) hFit₂)
  let old := priorAbortPort n rounds extra i
  let x₁ := Function.update x old (xor (x old) (priorAbortRead i x))
  have hBankTail (j : Fin (formatWidth w₀ w₁ w₂)) : bank j = arenaTail n rounds extra (work j) := rfl
  have hBankLive (j : _) : bank j ∉ Set.range live := by rw [hBankTail]; exact hTail _
  have hBankChart (j : _) (u : _) : bank j ≠ e u := by
    rw [hBankTail]
    exact fun h => arenaTail_off_attempt n rounds extra i (work j) ⟨u,h.symm⟩
  have hOutcome (j : Fin rounds) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) :
      attemptPlacement n rounds extra j (outcome n w) ∉ Set.range live :=
    hAttempt j _ ((kept n).outcomeOff w hw)
  have hAbort : ∀ φ, runLayered (priorAbortLoad n rounds extra i) (Steane.spectatorAmplitude live x φ) =
      Steane.spectatorAmplitude live x₁ φ :=
    priorAbortLoad_spectatorAmplitude i live (fun j _ => hOutcome j .abortNext (by decide)) (hOutcome i .priorAbort (by decide)) x
  have hBlank₁ (j : _) : x₁ (bank j) = false := (Function.update_of_ne (hBankChart j _) _ _).trans (hBlank j)
  have hSource₀ (j : _) : P₀.source j ∉ Set.range live := by
    change Sum.elim (initialPlace n original rounds K bits w₀ w₁ w₂ reserved) raw (finSumFinEquiv.symm j) ∉ Set.range live
    rcases finSumFinEquiv.symm j with u | u
    · exact hTail _
    · exact hRawLive u
  obtain ⟨z₀,_,hRun₀⟩ := programCircuit_spectatorAmplitude D P₀ word₀ live x₁ hSource₀
    (fun j => hBankLive (a j)) (fun j => hBlank₁ (a j)) hTime₀ hCap₀
  let x₂ := Steane.replaceBits P₀.work x₁ z₀
  have hCWork (j : Fin w₁) : P₁.work j ∉ Set.range P₀.work := fun ⟨u,hu⟩ =>
    diagnosisWork_ne_continuationWork w₀ w₁ w₂ u j (bank.injective hu)
  have hBlank₂ (j : Fin w₁) : x₂ (P₁.work j) = false :=
    (Steane.replaceBits_outside _ _ _ _ (hCWork j)).trans (hBlank₁ (b j))
  obtain ⟨z₁,_,hRun₁⟩ := programCircuit_spectatorAmplitude C P₁ word₁ live x₂ (fun j => hTail _)
    (fun j => hBankLive (b j)) hBlank₂ hTime₁ hCap₁
  let x₃ := Steane.replaceBits P₁.work x₂ z₁
  let x₄ := NativeWireGather.gatherBasis G x₃
  have hGChart (j : Fin 90) : G.output j ∈ Set.range e := by
    obtain ⟨u,hu⟩ | ⟨u,hu⟩ := S.output_cases i j
    · exact ⟨(defect n).record (.inr u),hu.symm⟩
    · exact ⟨(continuation n).record u,hu.symm⟩
  have hGOut (j : Fin 90) : G.output j ∉ Set.range live := by
    obtain ⟨u,hu⟩ | ⟨u,hu⟩ := S.output_cases i j
    · rw [show G.output j = _ from hu]
      exact hAttempt i _ ((defect n).recordOff (.inr u))
    · have hOff : (continuation n).record u ∉ Set.range (defect n).data := by
        rintro ⟨v,hv⟩
        exact (continuation n).recordOff u ⟨v,hv⟩
      rw [show G.output j = _ from hu]
      exact hAttempt i _ hOff
  have hGp (j : Fin 90) : G.input j ∉ Set.range live := hTail _
  have hPWork₀ (j : Fin w₂) : P₂.work j ∉ Set.range P₀.work := fun ⟨u,hu⟩ =>
    diagnosisWork_ne_policyWork w₀ w₁ w₂ u j (bank.injective hu)
  have hPWork₁ (j : Fin w₂) : P₂.work j ∉ Set.range P₁.work := fun ⟨u,hu⟩ =>
    continuationWork_ne_policyWork w₀ w₁ w₂ u j (bank.injective hu)
  have hBlank₄ (j : Fin w₂) : x₄ (P₂.work j) = false := by
    have hOff : ¬∃ u, G.output u = P₂.work j := fun ⟨u,hu⟩ =>
      let ⟨v,hv⟩ := hGChart u
      hBankChart (c j) v (hu.symm.trans hv.symm)
    exact (NativeWireGather.gatherBasis_outside G x₃ _ hOff).trans
      ((Steane.replaceBits_outside _ _ _ _ (hPWork₁ j)).trans
        ((Steane.replaceBits_outside _ _ _ _ (hPWork₀ j)).trans (hBlank₁ (c j))))
  obtain ⟨z₂,_,hRun₂⟩ := programCircuit_spectatorAmplitude P P₂ word₂ live x₄ (fun j => hTail _)
    (fun j => hBankLive (c j)) hBlank₄ hTime₂ hCap₂
  let x₅ := Steane.replaceBits P₂.work x₄ z₂
  let y := NativeWireGather.gatherBasis J x₅
  have hJChart (j : Fin 3) : J.output j ∈ Set.range e := by
    obtain ⟨u,_,hu⟩ := markedPolicyTarget_cases i j
    exact ⟨outcome n u,hu.symm⟩
  have hJOut (j : Fin 3) : J.output j ∉ Set.range live := by
    obtain ⟨u,hu,hj⟩ := markedPolicyTarget_cases i j
    have hn : u ≠ .good := by rcases hu with rfl | rfl | rfl <;> decide
    rw [show J.output j = _ from hj]
    exact hOutcome i u hn
  refine ⟨y,?_,fun φ => ?_⟩
  · intro j hBank hLoc
    have hG : ¬∃ u, G.output u = j := fun ⟨u,hu⟩ => hLoc (hu ▸ hGChart u)
    have hJ : ¬∃ u, J.output u = j := fun ⟨u,hu⟩ => hLoc (hu ▸ hJChart u)
    exact (NativeWireGather.gatherBasis_outside J x₅ j hJ).trans
      ((Steane.replaceBits_outside P₂.work _ _ _ (fun ⟨u,hu⟩ => hBank ⟨c u,hu⟩)).trans
        ((NativeWireGather.gatherBasis_outside G x₃ j hG).trans
          ((Steane.replaceBits_outside P₁.work _ _ _ (fun ⟨u,hu⟩ => hBank ⟨b u,hu⟩)).trans
            ((Steane.replaceBits_outside P₀.work _ _ _ (fun ⟨u,hu⟩ => hBank ⟨a u,hu⟩)).trans
              (Function.update_of_ne (fun h => hLoc ⟨outcome n .priorAbort,h.symm⟩) _ _)))))
  · change runLayered (priorAbortLoad n rounds extra i ++
        (((programCircuit D cap₀ t₀ P₀ word₀ ++ programCircuit C cap₁ t₁ P₁ word₁) ++ NativeWireGather.circuit G) ++
          (programCircuit P cap₂ t₂ P₂ word₂ ++ NativeWireGather.circuit J))) (Steane.spectatorAmplitude live x φ) = _
    have hAppend (u v : Layered area) (ψ : QState area) :
        runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append ..
    simp only [hAppend,hAbort,hRun₀]
    let finish (ψ : QState area) := runLayered (NativeWireGather.circuit J)
      (runLayered (programCircuit P cap₂ t₂ P₂ word₂) ψ)
    calc
      _ = finish (runLayered (NativeWireGather.circuit G) (Steane.spectatorAmplitude live x₃ φ)) :=
        congrArg (fun ψ => finish (runLayered (NativeWireGather.circuit G) ψ)) (hRun₁ φ)
      _ = finish (Steane.spectatorAmplitude live x₄ φ) :=
        congrArg finish (NativeWireGather.run_spectatorAmplitude G live hGp hGOut x₃ φ)
      _ = runLayered (NativeWireGather.circuit J) (Steane.spectatorAmplitude live x₅ φ) :=
        congrArg (runLayered (NativeWireGather.circuit J)) (hRun₂ φ)
      _ = _ := NativeWireGather.run_spectatorAmplitude J live (fun j => hTail _) hJOut x₅ φ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFormatWords


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate SourceMarkNativeTicket
open Turing BoundedStackExecution E261Clock

def validTape {original rounds K bits : ℕ} (x : Qubits (width original rounds K bits)) : Prop :=
  let A := tapeLayout original rounds K bits
  let aux := A.read x
  (∀ j, x (A.mark j) = aux.marks j) ∧
    ∀ j q, x (A.family j q) = decide (sourceDefectFamilyIndex (aux.families j) = q)

noncomputable def readDiagnosis {original rounds rawWidth : ℕ} (S : QFHEScheme) (reference : Question 9)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (x : Qubits (width original rounds modes.length bits)) (raw : Qubits rawWidth) : DefectSetting :=
  let K := modes.length
  independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes
    (List.ofFn (x ∘ originalCoins original rounds K bits)) ((tapeLayout original rounds K bits).read x)
    (x ∘ diagnosisCoins original rounds K bits i) reference code ((List.ofFn raw).take clip)

noncomputable def readContinuation {original rounds : ℕ} (S : QFHEScheme)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
    (x : Qubits (width original rounds modes.length bits)) : MarkedContinuationSetting :=
  let K := modes.length
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ originalCoins original rounds K bits))
  independentMarkedStaticContinuationSetting C₀ d i.val modes coins ((tapeLayout original rounds K bits).read x)
    (x ∘ twirlCoins original rounds K bits i) (x (phaseCoin original rounds K bits i))

noncomputable def readPolicy {original rounds : ℕ} (S : QFHEScheme) (bits C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (i : Fin rounds) (x : Qubits (width original rounds modes.length bits)) :
    SourceSubstitution SourceDefectFamily :=
  let K := modes.length
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ originalCoins original rounds K bits))
  rspIndexedMarkedPolicy C₀ d modes coins ((tapeLayout original rounds K bits).read x) i.val

def FormatWordSpec {original rounds rawWidth : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (f₀ f₁ f₂ : Str → Str) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
    (code : Str) (clip : ℕ) : Prop :=
    let K := modes.length
    let size := width original rounds K bits
    ∀ z : Qubits (size+rawWidth), let x := z ∘ coreWire size rawWidth
    validTape (original := original) (rounds := rounds) (K := K) (bits := bits) x →
    f₀ (instantiate z (diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip)) =
      markedDefectPayload (readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip x
        (z ∘ packetWire size rawWidth)) ∧
    f₁ (instantiate x (continuationWord (original := original) bits C₀ d κ L modes i)) =
      List.ofFn (readContinuation (original := original) S bits C₀ d κ L modes i x).record ∧
    f₂ (instantiate x (policyWord (original := original) bits C₀ d κ L modes i)) =
      List.ofFn (markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i x))

/-- The actual diagnosis, continuation and policy loaders have one
uniform choice of machines for all original source attempts. -/
theorem scheduledFormat_wordMachines {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) (right : Bool) :
    ∃ f₀ f₁ f₂ : Str → Str,
      ∃ (_ : TM2ComputableInPolyTime (id : Str → Str) id f₀)
        (_ : TM2ComputableInPolyTime (id : Str → Str) id f₁) (_ : TM2ComputableInPolyTime (id : Str → Str) id f₂),
    ∀ (original rounds rawWidth bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
      (code : Str) (clip : ℕ),
    1 ≤ C₀ → 0 < d → d ≤ modes.length →
    FormatWordSpec (original := original) (rawWidth := rawWidth) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip := by
  obtain ⟨f₀,D,hD⟩ := diagnosisWord_machine hS reference
  obtain ⟨f₁,C,hC⟩ := independentMarkedStaticContinuation_machine hS
  obtain ⟨f₂,P,hP⟩ := rspIndexedMarkedPolicyRecord_machine hS right
  refine ⟨f₀,f₁,f₂,D,C,P,?_⟩
  intro original rounds rawWidth bits C₀ d κ L modes i code clip hOne hd hK
  unfold FormatWordSpec
  intro K size z x hValid
  let A := tapeLayout original rounds K bits
  let aux := A.read x
  obtain ⟨hMark,hFamily⟩ := hValid
  exact ⟨hD original rounds rawWidth bits C₀ d κ L modes i code clip z aux hOne hd hK hMark hFamily,
    hC C₀ d κ L bits i.val modes A (twirlCoins original rounds K bits i) (phaseCoin original rounds K bits i) x aux
      hOne hd hK hMark hFamily,
    hP C₀ d κ L bits i.val modes A x aux hOne hd hK hMark hFamily⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFormattedHistory


set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The fixed-history formatter produces the three exact logical records
and the previous abort while preserving the complete live chart. -/
theorem placedFormat_recordedHistory {n original rounds rawWidth reserved k : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    let place := initialPlace n original rounds K bits w₀ w₁ w₂ reserved
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    ∀ (raw : Fin rawWidth ↪ Fin area)
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved))
      (_hRawChart : ∀ j, raw j ∉ Set.range e) (live : Fin k ↪ Fin area) (used : Set (Fin rounds)),
    nativeArenaChartSupport live used → i ∉ used → (∀ j, raw j ∉ Set.range live) →
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → P.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax P.tm.m ≤ cap₂ →
    ∀ (x : Qubits area) (decoded : DefectSetting) (selected : MarkedContinuationSetting)
      (policy : SourceSubstitution SourceDefectFamily) (right : Bool),
    let source₀ := (diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
      (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw).source
    (∀ j, x (bank j) = false) → (∀ w, w ∉ Set.range (proverCore n) → x (e w) = false) →
    f₀ (instantiate (x ∘ source₀) word₀) = markedDefectPayload decoded →
    f₁ (instantiate (x ∘ place) word₁) = List.ofFn selected.record →
    f₂ (instantiate (x ∘ place) word₂) = List.ofFn (markedPolicyRecord right policy) →
    ∃ y : Qubits area,
      (∀ φ, runLayered ((placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
        bits C₀ d κ L modes i code clip raw hRaw).circuit) (Steane.spectatorAmplitude live x φ) =
          Steane.spectatorAmplitude live y φ) ∧
      (∀ j, j ∉ Set.range bank → j ∉ Set.range e → y j = x j) ∧
      (∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → y (e w) = false) ∧
      (∀ j, j ∉ Set.range (regularTagInputWire n) → y (e ((defect n).data j)) = false) ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (e ((defect n).record (.inr q))) = defectRecordBit decoded (.inr q)) ∧
      y ∘ e ∘ (continuation n).record = selected.record ∧
      y ∘ markedPolicyTarget n rounds extra i = markedPolicyRecord right policy ∧
      y (priorAbortPort n rounds extra i) = priorAbortRead i x := by
  intro K w₀ w₁ w₂ base extra area e bank place word₀ word₁ word₂ raw hRaw hRawChart live used hLive hi hRawLive
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ x decoded selected policy right source₀ hWork hLocal hVal₀ hVal₁ hVal₂
  classical
  let fmt := (placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit
  let F := basisAmplitudes (x ∘ live)
  obtain ⟨y,hSame,hRun⟩ := placedFormat_spectatorAmplitude (n := n) (original := original) (reserved := reserved)
    D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw live
    (nativeArenaChartSupport_tail hLive) (nativeArenaChartSupport_record hLive) hRawLive
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ x hWork
  let y' := Steane.replaceBits live y (x ∘ live)
  have hOutput : runLayered fmt (basisAmplitudes x) = Steane.spectatorAmplitude live y F :=
    (congrArg (runLayered fmt) (Steane.spectatorAmplitude_basis live x).symm).trans (hRun F)
  have hOff (j : Fin area) (hj : j ∉ Set.range live) : y' j = y j := Steane.replaceBits_outside _ _ _ j hj
  have hy' : runLayered fmt (basisAmplitudes x) y' ≠ 0 := by
    rw [hOutput,Steane.spectatorAmplitude_apply,if_pos hOff]
    have hRead : y' ∘ live = x ∘ live := funext (Steane.replaceBits_inside _ _ _)
    rw [hRead]
    simp [F,basisAmplitudes]
  have hIn (z : Qubits area) (hz : basisAmplitudes x z ≠ 0) : z = x := by
    by_contra h
    exact hz (if_neg h)
  obtain ⟨z,hz,_,_,hD,hC,hP,hOld,_⟩ := placedFormat_occupied (n := n) (original := original) (reserved := reserved)
    D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw hRawChart
    (fun _ _ => decoded) (fun _ => selected) (fun _ => policy) right (basisAmplitudes x)
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ (fun z hz => hIn z hz ▸ ⟨hWork,hLocal⟩)
    (fun z hz => hIn z hz ▸ hVal₀) (fun z hz => hIn z hz ▸ hVal₁) (fun z hz => hIn z hz ▸ hVal₂) y' hy'
  have hOldInput : z = x := hIn z hz
  have hSlotOff (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (proverCore n)) : e w ∉ Set.range live := by
    by_cases hd : w ∈ Set.range (defect n).data
    · obtain ⟨u,rfl⟩ := hd
      exact nativeArenaChartSupport_fresh hLive i hi u (fun ⟨v,hv⟩ => hw ⟨v,congrArg (defect n).data hv⟩)
    · exact nativeArenaChartSupport_record hLive i w hd
  have hOriginalBlank (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (proverCore n)) :
      ∀ z : Qubits area, z (e w) = true → basisAmplitudes x z = 0 := by
    intro z hz
    by_contra hn
    exact Bool.false_ne_true ((hLocal w hw).symm.trans ((hIn z hn) ▸ hz))
  have hReady (w : Fin (NativeMarkedKeepLayout.width n)) (hCore : w ∉ Set.range (proverCore n)) (hFormat : w ∉ formatRecordWires n) :
      y (e w) = false := by
    have hTargets (l : List (Instr area)) (hl : l ∈ fmt) (g : Instr area) (hg : g ∈ l) : historyMixingWire g ≠ some (e w) := by
      intro hm
      obtain ⟨j,hj⟩ | ⟨w',hw',he⟩ := placedFormat_targets (n := n) (original := original) (reserved := reserved)
        D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw l hl g hg _ hm
      · exact arenaTail_off_attempt n rounds extra i (coreWire base reserved (formatInBase original rounds K bits w₀ w₁ w₂ i j))
          ⟨w,hj.symm⟩
      · exact hFormat (e.injective he ▸ hw')
    by_contra hy
    exact hy' (runLayered_blank_targets fmt (e w) hTargets (basisAmplitudes x) (hOriginalBlank w hCore) y'
      ((hOff _ (hSlotOff w hCore)).trans (Bool.eq_true_of_not_eq_false hy)))
  refine ⟨y,hRun,hSame,hReady,?_,?_,?_,?_,?_⟩
  · intro j hj
    let w := (defect n).data j
    have hCore : w ∉ Set.range (proverCore n) := fun ⟨u,hu⟩ => hj ⟨u,(defect n).data.injective hu⟩
    have hTargets := placedFormat_chartTarget_free (n := n) (original := original) (reserved := reserved)
      D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw j
    by_contra hy
    exact hy' (runLayered_blank_targets fmt (e w) hTargets (basisAmplitudes x) (hOriginalBlank w hCore) y'
      ((hOff _ (hSlotOff w hCore)).trans (Bool.eq_true_of_not_eq_false hy)))
  · intro q
    exact (hOff _ (nativeArenaChartSupport_record hLive i _ ((defect n).recordOff (.inr q)))).symm.trans (hD q)
  · funext j
    exact (hOff _ (nativeArenaChartSupport_record hLive i _ ((continuation n).recordOff j))).symm.trans (congrFun hC j)
  · funext j
    obtain ⟨w,hw,he⟩ := markedPolicyTarget_cases i j
    have hn : w ≠ .good := by rcases hw with rfl | rfl | rfl <;> decide
    have h := nativeArenaChartSupport_record hLive i _ ((kept n).outcomeOff w hn)
    exact (hOff _ (he.symm ▸ h)).symm.trans (congrFun hP j)
  · exact (hOff _ (nativeArenaChartSupport_record hLive i _ ((kept n).outcomeOff .priorAbort (by decide)))).symm.trans
      (hOld.trans (congrArg (priorAbortRead i) hOldInput))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceScheduledCausality


set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel HonestSourceEval

theorem rspIndexedMarkedKept_prefix_congr {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d i : ℕ)
    (a b : ℕ → RSPAttemptCoins S κ L bits) (h : ∀ j < i, a j = b j) :
    rspIndexedMarkedKept C₀ K d a i = rspIndexedMarkedKept C₀ K d b i := by
  unfold rspIndexedMarkedKept rspKeptIndices
  congr 2
  apply List.filter_congr
  intro j hj
  simp only [rspIndexedChoice,h j (List.mem_range.mp hj)]

/-- All machine outputs used by a literal marked attempt depend on
its current original coin block, its chosen request, and the mark slots
already reached by that attempt. Tests read no new marked slot. -/
theorem independentMarkedStatic_controls_rank_congr (S : QFHEScheme) (κ L bits C₀ d i : ℕ)
    (modes : List RSPComputationMode) (a b : Str) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (diagnostic : Qubits (tagSampleBits bits)) (twirl : Qubits 19) (phase : Bool) (reference : Question 9) (code : Str) :
    let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j a
    let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j b
    let reach := rspIndexedMarkedKept C₀ modes.length d coins₀ i
    coins₀ i = coins₁ i →
    rspIndexedMarkedKept C₀ modes.length d coins₀ i = rspIndexedMarkedKept C₀ modes.length d coins₁ i →
    (rspIndexedChoice C₀ modes.length d coins₀ i = true →
      (∀ j : Fin modes.length, j.val ≤ reach → aux₀.marks j = aux₁.marks j) ∧
      (∀ j : Fin modes.length, j.val = reach → aux₀.families j = aux₁.families j)) →
    (∀ p : Bool, independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes a reference aux₀ diagnostic =
      independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes b reference aux₁ diagnostic) ∧
    (∀ raw, independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes a aux₀ diagnostic reference code raw =
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes b aux₁ diagnostic reference code raw) ∧
    independentMarkedStaticContinuationSetting C₀ d i modes coins₀ aux₀ twirl phase =
      independentMarkedStaticContinuationSetting C₀ d i modes coins₁ aux₁ twirl phase ∧
    rspIndexedMarkedPolicy C₀ d modes coins₀ aux₀ i = rspIndexedMarkedPolicy C₀ d modes coins₁ aux₁ i := by
  intro coins₀ coins₁ reach hCurrent hRank hTape
  have hChoice : rspIndexedChoice C₀ modes.length d coins₀ i = rspIndexedChoice C₀ modes.length d coins₁ i := by
    unfold rspIndexedChoice
    rw [hCurrent]
  have hCount : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins₀) modes.length i).length =
      (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins₁) modes.length i).length := hRank
  have hRequest : rspIndexedRequest C₀ d modes coins₀ i = rspIndexedRequest C₀ d modes coins₁ i := by
    unfold rspIndexedRequest
    rw [hCount,hCurrent]
  have hOrdinal : rspIndexedCodeIndex C₀ d modes coins₀ i = rspIndexedCodeIndex C₀ d modes coins₁ i := by
    simp only [rspIndexedCodeIndex,hChoice,hCount,hCurrent]
  have hHalf (p : Bool) : (2*i+p.toNat)/2 = i := by cases p <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have hMessage₀ (p : Bool) : independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes a reference aux₀ diagnostic =
      if (2*i+p.toNat)%2 = 0 then independentMarkedFirstPacket (rspIndexedRequest C₀ d modes coins₀ i) reference
        (aux₀.substitution d reach) (sampleRSPTagAxes bits diagnostic) (coins₀ i)
      else (rspIndexedRequest C₀ d modes coins₀ i).secondMessage := by
    simp only [independentMarkedStaticMessage,hHalf,coins₀,reach]
  have hMessage₁ (p : Bool) : independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes b reference aux₁ diagnostic =
      if (2*i+p.toNat)%2 = 0 then independentMarkedFirstPacket (rspIndexedRequest C₀ d modes coins₁ i) reference
        (aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i)) (sampleRSPTagAxes bits diagnostic) (coins₁ i)
      else (rspIndexedRequest C₀ d modes coins₁ i).secondMessage := by
    simp only [independentMarkedStaticMessage,hHalf,coins₁]
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes coins₀ aux₀ i = rspIndexedMarkedPolicy C₀ d modes coins₁ aux₁ i := by
    by_cases hc : rspIndexedChoice C₀ modes.length d coins₀ i = true
    · have agree := hTape hc
      have hs := aux₀.substitution_prefix_congr aux₁ d reach agree.1 agree.2
      simp only [rspIndexedMarkedPolicy,← hChoice,hc,if_true,← hRank]
      exact hs
    · simp only [rspIndexedMarkedPolicy,← hChoice,hc,Bool.false_eq_true,if_false]
  have hCont : independentMarkedStaticContinuationSetting C₀ d i modes coins₀ aux₀ twirl phase =
      independentMarkedStaticContinuationSetting C₀ d i modes coins₁ aux₁ twirl phase := by
    let build (ord : Fin 9) (policy : SourceSubstitution SourceDefectFamily) (coin : RSPAttemptCoins S κ L bits) :=
      let mode := markedModeIndex.symm ⟨ord.val-1,by have := ord.isLt; omega⟩
      (⟨policy,rspPreparationAxes mode.1 mode.2 (sampleRSPTagAxes bits coin.tags),twirl,phase⟩ : MarkedContinuationSetting)
    change build _ _ _ = build _ _ _
    rw [hOrdinal,hPolicy,hCurrent]
  let diagnosis (A : RSPAttemptRequest) (policy : SourceSubstitution SourceDefectFamily) (coin : RSPAttemptCoins S κ L bits)
      (raw : Str) : DefectSetting :=
    let axes := sampleRSPTagAxes bits diagnostic
    let sk := (S.gen κ L (List.ofFn coin.keygen)).1
    let label := decodeFirstReply S sk code (independentMarkedFirstPacket A reference policy axes coin) raw
    match A with
    | .test _ => (fun _ => Z,fun _ => false)
    | .prepare W => (independentMarkedAxes (markedPreparationChoice policy) W axes,markedDefectLabels label)
  have hD₀ (raw : Str) : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes a aux₀ diagnostic reference code raw =
      diagnosis (rspIndexedRequest C₀ d modes coins₀ i) (aux₀.substitution d reach) (coins₀ i) raw := rfl
  have hD₁ (raw : Str) : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes b aux₁ diagnostic reference code raw =
      diagnosis (rspIndexedRequest C₀ d modes coins₁ i)
        (aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i)) (coins₁ i) raw := rfl
  by_cases hc : rspIndexedChoice C₀ modes.length d coins₀ i = true
  · have agree := hTape hc
    have hs := aux₀.substitution_prefix_congr aux₁ d reach agree.1 agree.2
    have hs' : aux₀.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₀ i) =
        aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i) := hs.trans (congrArg (aux₁.substitution d) hRank)
    refine ⟨?_,?_,hCont,hPolicy⟩
    · intro p
      rw [hMessage₀,hMessage₁,hRequest,hCurrent,show aux₀.substitution d reach = _ from hs']
    · intro raw
      rw [hD₀,hD₁,hRequest,hCurrent,show aux₀.substitution d reach = _ from hs']
  · have hTest : rspIndexedRequest C₀ d modes coins₀ i = .test (sourceTrial (sampleSourceCoins (bits+120) (coins₀ i).test)) := by
      change (if rspIndexedChoice C₀ modes.length d coins₀ i then _ else _) = _
      rw [if_neg hc]
    have hTest₁ := hRequest.symm.trans hTest
    refine ⟨?_,?_,hCont,hPolicy⟩
    · intro p
      rw [hMessage₀,hMessage₁,hTest,hTest₁,hCurrent]
      rfl
    · intro raw
      simp only [hD₀,hD₁,hTest,hTest₁,diagnosis]

/-- Equal consumed coin prefixes determine the same literal marked controls. -/
theorem independentMarkedStatic_controls_congr (S : QFHEScheme) (κ L bits C₀ d i : ℕ)
    (modes : List RSPComputationMode) (a b : Str) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (diagnostic : Qubits (tagSampleBits bits)) (twirl : Qubits 19) (phase : Bool) (reference : Question 9) (code : Str) :
    let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j a
    let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j b
    let reach := rspIndexedMarkedKept C₀ modes.length d coins₀ i
    (∀ j ≤ i, coins₀ j = coins₁ j) →
    (rspIndexedChoice C₀ modes.length d coins₀ i = true →
      (∀ j : Fin modes.length, j.val ≤ reach → aux₀.marks j = aux₁.marks j) ∧
      (∀ j : Fin modes.length, j.val = reach → aux₀.families j = aux₁.families j)) →
    (∀ p : Bool, independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes a reference aux₀ diagnostic =
      independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes b reference aux₁ diagnostic) ∧
    (∀ raw, independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes a aux₀ diagnostic reference code raw =
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes b aux₁ diagnostic reference code raw) ∧
    independentMarkedStaticContinuationSetting C₀ d i modes coins₀ aux₀ twirl phase =
      independentMarkedStaticContinuationSetting C₀ d i modes coins₁ aux₁ twirl phase ∧
    rspIndexedMarkedPolicy C₀ d modes coins₀ aux₀ i = rspIndexedMarkedPolicy C₀ d modes coins₁ aux₁ i := by
  intro coins₀ coins₁ reach hCoins hTape
  have hRank := rspIndexedMarkedKept_prefix_congr C₀ modes.length d i coins₀ coins₁ (fun j hj => hCoins j hj.le)
  exact independentMarkedStatic_controls_rank_congr S κ L bits C₀ d i modes a b aux₀ aux₁ diagnostic twirl phase reference code
    (hCoins i le_rfl) hRank hTape

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceScheduledSeedLaw


set_option autoImplicit false
set_option maxRecDepth 8100
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts SourceMarkNativeTicket
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Loading the original public messages leaves the joint law of all
initial private coins and decoded mark tickets unchanged. -/
theorem scheduledCircuit_seedEvent {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (event : Qubits (width original rounds modes.length bits) → Bool) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let ψ := runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth)
      (zeroState area)
    (∑ y, if event (y ∘ place) then ‖ψ y‖^2 else 0) = ∑ x, if event x then
      ‖runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) x‖^2 else 0 := by
  intro K base reserved area place ψ
  let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  let loader := programListCircuit M cap time layout words
  let init := runLayered (placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d) (zeroState area)
  have hRun : ψ = runLayered loader init := List.foldl_append ..
  have hOff (l : List (Instr area)) (hl : l ∈ loader) (g : Instr area) (hg : g ∈ l) (j : Fin area)
      (hj : historyMixingWire g = some j) (u : Fin (width original rounds K bits)) : place u ≠ j := by
    obtain ⟨v,hv⟩ := programListCircuit_target_mem M cap time layout words hl hg hj
    intro he
    exact layout.disjoint (initialInBase original rounds K bits diagnosis continuation policy u) v (he.trans hv.symm)
  rw [hRun]
  calc
    _ = ∑ y, if event (y ∘ place) then ‖init y‖^2 else 0 :=
      runLayered_preserves_readout_mass place event true loader hOff init
    _ = _ := by
      rw [show init = _ from placedCircuit_run P.n original rounds K bits diagnosis continuation policy reserved d]
      exact onRegister_event place _ event

/-- The exact original consumed coin blocks and the independently
rounded mark and family entries have their intended joint law. -/
theorem scheduledCircuit_seedTape_mass {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length) (s : Qubits (protectedWidth original rounds bits)) (target : Fin modes.length → Bool × Option SourceDefectFamily) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let A := tapeLayout original rounds K bits
    let ψ := runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth)
      (zeroState area)
    (∑ y, if decide ((y ∘ place) ∘ protectedCoins original rounds K bits = s ∧
        ∀ i, ((A.read (y ∘ place)).marks i,(A.read (y ∘ place)).families i) = target i) then ‖ψ y‖^2 else 0) =
      (2^protectedWidth original rounds bits : ℝ)⁻¹ * ∏ i,
        FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
          ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  intro K base reserved area place A ψ
  let event (x : Qubits (width original rounds K bits)) := decide (x ∘ protectedCoins original rounds K bits = s ∧
    ∀ i, ((A.read x).marks i,(A.read x).families i) = target i)
  exact (scheduledCircuit_seedEvent P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth event).trans
    (circuit_mass original rounds K bits d hd s target)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTestCoinAverage


set_option autoImplicit false
set_option maxRecDepth 7300
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped BigOperators Classical Matrix

theorem bornWeight_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) : bornWeight (Steane.onRegister e φ) = bornWeight φ := by
  simpa only [bornWeight,Bool.true_eq,if_true] using onRegister_event e φ (fun _ => true)

/-- The original test win with fixed generation and encryption coins,
before averaging their independent fair blocks. -/
noncomputable def nativeTestWinMassAtKeys {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (trial : Trial 9) (ψ : QState n)
    (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) : ℝ :=
  let req := RSPAttemptRequest.test trial
  let q := req.first.fixedCode (Question.frameWidth 9)
  let keys := S.gen κ L (List.ofFn g)
  let packet := tup [keys.2,S.enc κ keys.1 q (List.ofFn e)]
  ∑ u : Qubits first.outW.length, ∑ v : Qubits second.outW.length,
    if trial.acceptsReport (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (g,e,u) q decode) (List.ofFn v) then
      bornWeight (response (some second) req.secondMessage
        (response (some first) packet ψ (show Outcome (some first) from u)) (show Outcome (some second) from v)) else 0

/-- The original test experiment splits exactly into the two fair
cryptographic coin blocks and the literal two-reply Born masses. -/
theorem nativeMarkedTestWinMass_keys_average {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (trial : Trial 9) (ψ : QState n) :
    nativeMarkedTestWinMass S κ L first second decode trial ψ =
      rspFairAverage (fun g => rspFairAverage (fun e => nativeTestWinMassAtKeys S κ L first second decode trial ψ g e)) := by
  classical
  let req := RSPAttemptRequest.test trial
  let q := req.first.fixedCode (Question.frameWidth 9)
  let c := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹
  let packet (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :=
    let keys := S.gen κ L (List.ofFn g)
    tup [keys.2,S.enc κ keys.1 q (List.ofFn e)]
  have hMass (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (u : Qubits first.outW.length) (v : Qubits second.outW.length) :
      bornWeight ((nativeUnretainedAttempt S κ L first second req).op ((g,e,u),v) *ᵥ ψ) =
        c * bornWeight (response (some second) req.secondMessage
          (response (some first) (packet g e) ψ (show Outcome (some first) from u)) (show Outcome (some second) from v)) := by
    let input := response (some first) (packet g e) ψ (show Outcome (some first) from u)
    let w : Outcome (some second) := v
    let endMap := response (some second) req.secondMessage
    have hF : compiledCHSHFirstState S κ L (Question.frameWidth 9) first q ψ (g,e,u) = (Real.sqrt c : ℂ) • input := rfl
    have hS : endMap ((Real.sqrt c : ℂ) • input) w = (Real.sqrt c : ℂ) • endMap input w := by
      have h₀ := answerOperator_apply second req.secondMessage v ((Real.sqrt c : ℂ) • input)
      have h₁ := answerOperator_apply second req.secondMessage v input
      exact h₀.symm.trans ((Matrix.mulVec_smul _ _ _).trans (congrArg ((Real.sqrt c : ℂ) • ·) h₁))
    have hState := (nativeUnretainedAttempt_mulVec S κ L first second req ((g,e,u),v) ψ).trans
      ((congrArg (fun input => endMap input w) hF).trans hS)
    exact (congrArg bornWeight hState).trans (bornWeight_scaleSqrt c (by dsimp only [c]; positivity) _)
  unfold nativeMarkedTestWinMass
  simp only [Fintype.sum_prod_type,rspFairAverage,Finset.mul_sum,nativeTestWinMassAtKeys]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hMass g e u v]
  let pass := trial.acceptsReport (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (g,e,u) q decode) (List.ofFn v)
  let mass := bornWeight (response (some second) req.secondMessage
    (response (some first) (packet g e) ψ (show Outcome (some first) from u)) (show Outcome (some second) from v))
  change (if pass then c * mass else 0) =
    ((2 : ℝ)^S.genCoins κ L)⁻¹ * (((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * (if pass then mass else 0))
  by_cases h : pass = true
  · simp only [if_pos h,c,mul_assoc]
  · simp only [if_neg h,mul_zero]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedCurrentAverage


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

theorem independentTapeCurrent_average {I A X : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (j : I) (μ : A → ℝ) (hNorm : ∑ a, μ a = 1) (state : (I → A) → X) (score : X → A → ℝ)
    (hState : ∀ x y, (∀ i, i ≠ j → x i = y i) → state x = state y) :
    (∑ x, (∏ i, μ (x i)) * score (state x) (x j)) =
      ∑ x, (∏ i, μ (x i)) * ∑ a, μ a * score (state x) a := by
  let p (x : I → A) := ∏ i, μ (x i)
  let f (x : I → A) (a : A) := score (state x) a
  let g (a b : A) : ℝ := if b = a then 1 else 0
  have hFactor (a : A) : (∑ x, p x * f x a * g a (x j)) = ∑ x, p x * (μ a * f x a) := by
    rw [independentTapeCoordinate_factor j μ (g a) (f · a) hNorm
      (fun x y h => congrArg (fun s => score s a) (hState x y h))]
    simp only [g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hPoint (x : I → A) : (∑ a, p x * f x a * g a (x j)) = p x * f x (x j) := by
    simp only [g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change (∑ x, p x * f x (x j)) = ∑ x, p x * ∑ a, μ a * f x a
  simp_rw [← hPoint,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hFactor]
  rw [Finset.sum_comm]

/-- The entire fresh original attempt block is independent of the
carried chronological state. The current score may use both the actual
state and all six parsed fields, including both cryptographic seeds. -/
theorem rspRunMarkedPrefix_currentBlock_average {X : Type*} (S : QFHEScheme) (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (j : Fin N) (aux : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (score : X → RSPAttemptCoins S κ L bits → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let e := rspCoinTapeBlocks N W
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let state (blocks : Fin N → Qubits W) := rspRunMarkedPrefix C₀ d modes
      (fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))) aux stage initial j.val
    (∑ blocks, (∏ i, μ (blocks i)) * score (state blocks)
      (rspAttemptCoinsAt S κ L bits 0 (List.ofFn (blocks j)))) =
      ∑ blocks, (∏ i, μ (blocks i)) *
        (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags =>
          rspFairAverage fun equatorial => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
            score (state blocks) ⟨keep,test,tags,equatorial,keygen,encrypt⟩) := by
  intro W e μ state
  have hNorm : ∑ a, μ a = 1 := by
    simpa only [μ,rspFairAverage,Finset.mul_sum,mul_one] using (rspFairAverage_const W 1)
  have hState (a b : Fin N → Qubits W) (h : ∀ i, i ≠ j → a i = b i) : state a = state b := by
    have hUpdate : Function.update b j (a j) = a := by
      funext i
      by_cases hi : i = j
      · subst i
        rw [Function.update_self]
      · rw [Function.update_of_ne hi, h i hi]
    have he := rspRunMarkedPrefix_update_future S κ L bits C₀ d j.val N modes b j (a j) le_rfl aux stage initial
    dsimp only at he
    rw [hUpdate] at he
    exact he
  rw [independentTapeCurrent_average j μ hNorm state
    (fun x a => score x (rspAttemptCoinsAt S κ L bits 0 (List.ofFn a))) hState]
  apply Finset.sum_congr rfl
  intro blocks _
  apply congrArg ((∏ i, μ (blocks i)) * ·)
  have hAverage (g : Qubits W → ℝ) : (∑ a, μ a * g a) = rspFairAverage g := by
    simp only [μ,rspFairAverage,Finset.mul_sum]
  rw [hAverage]
  exact rspAttemptCoinBlock_average S κ L bits (score (state blocks))

/-- The same exact factorization holds for the next unused rounded
mark and family at its original retained rank. -/
theorem rspRunMarkedPrefix_roundedCurrent_average {X : Type*} {S : QFHEScheme} {κ L bits families : ℕ}
    (C₀ d n : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (decodeFamily : Fin families → SourceDefectFamily) (coeff : Fin families → ℝ) (C r : ℝ) (precision : ℕ)
    (hC : 0 < C) (hCoeff : (∑ j, |coeff j|) ≤ C) (hr : r ∈ Set.Icc 0 1) (j : Fin modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (score : X → Bool × Option (Fin families) → ℝ)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ j.val) :
    let μ := sourceMarkRounded coeff C r precision
    let state (z : Fin modes.length → Bool × Option (Fin families)) := rspRunMarkedPrefix C₀ d modes coins
      ⟨fun i => (z i).1, fun i => (z i).2.map decodeFamily⟩ stage initial n
    (∑ z, (∏ i, μ (z i)) * score (state z) (z j)) =
      ∑ z, (∏ i, μ (z i)) * ∑ a, μ a * score (state z) a := by
  intro μ state
  refine independentTapeCurrent_average j μ (sourceMarkRounded_sum coeff C r hC hCoeff hr.1 hr.2 precision)
    state score ?_
  intro a b hSame
  apply rspRunMarkedPrefix_unreached_slots C₀ d j.val n modes coins _ _ stage initial _ _ hLimit
  · intro i hi
    exact congrArg Prod.fst (hSame i (Fin.ne_of_lt hi))
  · intro i hi
    exact congrArg (fun p => p.2.map decodeFamily) (hSame i (Fin.ne_of_lt hi))

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFailureCoinAverage


set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped BigOperators Classical Matrix

/-- The counted bad projector before averaging the original two
cryptographic seed blocks. The following reentry is trace preserving
when the copied answer and literal second raw reply are forgotten. -/
noncomputable def nativeBadMassAtKeys {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n)
    (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) : ℝ :=
  let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let keys := S.gen κ L (List.ofFn g)
  let packet := tup [keys.2,S.enc κ keys.1 question (List.ofFn e)]
  ∑ u : Qubits first.outW.length,
    let lab := compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (g,e,u) question decode
    bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ
      (sourceSignedDilation second anchor *ᵥ response (some first) packet ψ u))

/-- Forgetting the exact original first ciphertext outcomes and averaging
their independent generation and encryption coins recovers the physical
failure effect used by the rigidity inequality. -/
theorem nativeBadMassAtKeys_average {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n) :
    (rspFairAverage fun g => rspFairAverage fun e => nativeBadMassAtKeys S κ L first second decode anchor axes ψ g e) =
      sourceEffectValue (physicalSourceBadEffect S κ L first second decode anchor axes) ψ := by
  rw [physicalSourceBadEffect_value]
  let w := Question.frameWidth 9
  let c := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ w)⁻¹
  let q := (preparationQuestion 9 axes).fixedCode w
  let lab (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ w)) (u : Qubits first.outW.length) :=
    compiledCHSHFirstLabel S κ L w (g,e,u) q decode
  let input (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ w)) (u : Qubits first.outW.length) :=
    let keys := S.gen κ L (List.ofFn g)
    response (some first) (tup [keys.2,S.enc κ keys.1 q (List.ofFn e)]) ψ u
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hScale (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ w)) (u : Qubits first.outW.length) :
      bornWeight (physicalBadAmplitude axes (lab g e u)
        (sourceSignedDilation second anchor *ᵥ compiledCHSHFirstState S κ L w first q ψ (g,e,u))) =
      c * bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes (lab g e u)) *ᵥ
        (sourceSignedDilation second anchor *ᵥ input g e u)) := by
    rw [physicalBadAmplitude_bornWeight]
    have hFirst : compiledCHSHFirstState S κ L w first q ψ (g,e,u) = (Real.sqrt c : ℂ) • input g e u := rfl
    rw [hFirst,Matrix.mulVec_smul,Matrix.mulVec_smul,bornWeight_scaleSqrt c hc]
  unfold physicalSourceFailure
  simp only [nativeBadMassAtKeys,rspFairAverage,Finset.mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro u _
  exact (mul_assoc ..).symm.trans (hScale g e u).symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceScheduledClean


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original-message prepass keeps every coordinate blank outside
the initial sampler and the scheduled message workspaces. -/
theorem scheduledCircuit_blank {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    ∀ j : Fin area, j ∉ Set.range (initialPlace P.n original rounds K bits diagnosis continuation policy reserved) →
      j ∉ Set.range layout.workspace → ∀ x, x j = true →
      runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L
        modes M hWidth) (zeroState area) x = 0 := by
  intro K base reserved area layout j hInit hWorkspace
  let init := placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  let loader := programListCircuit M cap time layout words
  have hRun : runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L
      modes M hWidth) (zeroState area) = runLayered loader (runLayered init (zeroState area)) :=
    List.foldl_append ..
  rw [hRun]
  apply runLayered_blank_targets loader j
  · intro l hl g hg hMix
    exact hWorkspace (programListCircuit_target_mem M cap time layout words hl hg hMix)
  · intro x hOne
    by_contra hNonzero
    exact Bool.false_ne_true ((placedCircuit_blank P.n original rounds K bits diagnosis continuation policy reserved
      d x j hNonzero hInit).symm.trans hOne)

/-- The workspace of a scheduled format is still zero after the
first prover reply at its designated attempt. -/
theorem scheduledFirstReply_formatBlank {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let bank := formatPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i (bank i)) (anchor : Fin rounds → Fin 9)
      (future : Fin rounds) (j : Fin (formatWidth diagnosis continuation policy)),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchor i)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ x : Qubits area, x (bank future j) = true →
      runLayered ((A future).firstPorts.circuit rounds) (prefixState A prepass future.val) x = 0 := by
  intro K base reserved area bank formats anchor future j A prepass
  let work := formatInBase original rounds K bits diagnosis continuation policy
  let baseWire := markedFormatterBaseWire P.n rounds base reserved
  let wire := bank future j
  let inspect (x : Qubits area) := x wire
  have hPrefix (t : ℕ) (ht : t ≤ future.val) : ∀ x, prefixState A prepass t x ≠ 0 → inspect x = false := by
    induction t with
    | zero =>
      intro x hx
      by_contra h
      have hInit : wire ∉ Set.range (initialPlace P.n original rounds K bits diagnosis continuation policy reserved) := by
        rintro ⟨k,hk⟩
        exact initialPlace_off_formatPlace P.n original rounds K bits diagnosis continuation policy reserved future k ⟨j,hk.symm⟩
      let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
      have hWorkspace : wire ∉ Set.range layout.workspace := by
        rintro ⟨k,hk⟩
        exact layout.disjoint (work future j) k hk.symm
      exact hx (scheduledCircuit_blank P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
        wire hInit hWorkspace x (Bool.eq_true_of_not_eq_false h))
    | succ t ih =>
      have ht' : t < future.val := ht
      let i : Fin rounds := ⟨t,ht'.trans future.isLt⟩
      have hOff : work future j ∉ Set.range (work i) := by
        intro hi
        exact Set.disjoint_left.mp (formatInBase_disjoint original rounds K bits diagnosis continuation policy
          future i (fun h => ht'.ne (congrArg Fin.val h).symm)) ⟨j,rfl⟩ hi
      have hComm (b : Bool) : markedHistoryFiber inspect b (runLayered ((A i).circuit i) (prefixState A prepass t)) =
          runLayered ((A i).circuit i) (markedHistoryFiber inspect b (prefixState A prepass t)) :=
        scheduledMarkedAttempt_baseFiber (time := time) P base M hWidth i (work i) (fun (_ : Unit) => work future j)
          (fun _ => hOff) (fun z => z ()) b (formats i) (anchor i) _
      rw [prefixState_succ A prepass t i.isLt]
      exact historySupport_of_commutes _ inspect (fun b => b = false) _ hComm (ih ht'.le)
  have hReply : wire ∉ Set.range ((A future).firstPorts.placement rounds) :=
    scheduledPorts_off_formatterBase (time := time) P base M hWidth future false (work future j)
  intro x hx
  change runLayered (Steane.embedCircuit ((A future).firstPorts.placement rounds) _) (prefixState A prepass future.val) x = 0
  rw [Steane.runEmbedded_apply]
  have hZero : (fun y => prefixState A prepass future.val (Steane.replaceBits ((A future).firstPorts.placement rounds) x y)) =
      fun _ => 0 := by
    funext y
    by_contra h
    have hFalse := hPrefix future.val le_rfl _ h
    change Steane.replaceBits ((A future).firstPorts.placement rounds) x y wire = false at hFalse
    rw [Steane.replaceBits_outside _ _ _ _ hReply,hx] at hFalse
    cases hFalse
  rw [hZero,Steane.runLayered_zero]

/-- The original first reply leaves the current auxiliary chart blank
on every basis branch of the literal scheduled prefix. -/
theorem scheduledFirstReply_auxBlank {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (future : Fin rounds) (w : Fin (NativeMarkedKeepLayout.width P.n)), w ∉ Set.range (proverCore P.n) →
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchor i)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ x : Qubits area, x (attemptPlacement P.n rounds extra future w) = true →
      runLayered ((A future).firstPorts.circuit rounds) (prefixState A prepass future.val) x = 0 := by
  intro K base reserved extra area baseWire work formats anchor future w hw A prepass
  let init := placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  have hInit (x : Qubits area) (hx : x (attemptPlacement P.n rounds extra future w) = true) :
      runLayered init (zeroState area) x = 0 := by
    by_contra h
    have hOff : attemptPlacement P.n rounds extra future w ∉
        Set.range (initialPlace P.n original rounds K bits diagnosis continuation policy reserved) := by
      rintro ⟨j,hj⟩
      exact arenaTail_off_attempt P.n rounds extra future (coreWire base reserved (initialInBase original rounds K bits
        diagnosis continuation policy j)) ⟨w,hj.symm⟩
    exact Bool.false_ne_true ((placedCircuit_blank P.n original rounds K bits diagnosis continuation policy reserved
      d x _ h hOff).symm.trans hx)
  have hBanks (i : Fin rounds) : Set.range ((work i).trans baseWire) ⊆ Set.range baseWire := by
    rintro u ⟨j,rfl⟩
    exact ⟨work i j,rfl⟩
  exact scheduledMarkedAttempt_firstReply_blank_aux (time := time) P base M hWidth words future w hw
    (fun i => (formats i).inBank (hBanks i)) anchor init hInit

/-- The actual first reply and all three installed programs leave every
unused current auxiliary coordinate initialized before extraction. -/
theorem scheduledFormatted_beforeKeep_blank {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (i : Fin rounds)
    (anchor : Fin rounds → Fin 9) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let e := attemptPlacement P.n rounds extra i
    let A := fun j => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    let formatted := runLayered (A i).formatRecord (runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val))
    ∀ x : Qubits area, formatted x ≠ 0 → ∀ w, w ∉ Set.range (proverCore P.n) → w ∉ formatRecordWires P.n → x (e w) = false := by
  intro K w₀ w₁ w₂ base reserved extra area e A prepass formatted x hx w hCore hOff
  let formats := fun j : Fin rounds => scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  let raw := (A i).firstPorts.report.trans (arenaTail P.n rounds extra)
  let input := runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val)
  have hInitial := scheduledFirstReply_auxBlank P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth formats anchor i w hCore
  have hTargets (l : List (Instr area)) (hl : l ∈ (formats i).circuit) (g : Instr area) (hg : g ∈ l) :
      historyMixingWire g ≠ some (e w) := by
    intro hm
    rcases placedFormat_targets (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
        hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw
        (scheduledReport_off_formatterBase (time := time) P base M hWidth i false) l hl g hg (e w) hm with
      ⟨j,hj⟩ | ⟨w',hw',he⟩
    · exact arenaTail_off_attempt P.n rounds extra i (coreWire base reserved (formatInBase original rounds K bits w₀ w₁ w₂ i j))
        ⟨w,hj.symm⟩
    · exact hOff (e.injective he ▸ hw')
  by_contra ht
  exact hx (runLayered_blank_targets (formats i).circuit (e w) hTargets input hInitial x (Bool.eq_true_of_not_eq_false ht))

/-- Immediately before extraction the current chart contains exactly
the incoming live prover fiber, with all non-input chart bits zero. -/
theorem scheduledBeforeExtraction_input {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (i : Fin rounds),
    let chart := (defect P.n).data.trans (attemptPlacement P.n rounds extra i)
    (∀ j l, l ∈ (formats i).circuit → ∀ g ∈ l, historyMixingWire g ≠ some (chart j)) →
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let ψ := runLayered (formats i).circuit (runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val))
    ∀ x : Qubits area,
    let φ : QState P.n := fun v => ψ (Steane.replaceBits chart x
      (Steane.replaceBits (regularTagInputWire P.n) (fun _ => false) v))
    ∀ z, ψ (Steane.replaceBits chart x z) = Steane.onRegister (regularTagInputWire P.n) φ z := by
  intro K base reserved extra area baseWire work formats anchor i chart hChart A prepass ψ x φ
  have hBlank (j : Fin (regularTagWidth P.n)) (hj : j ∉ Set.range (regularTagInputWire P.n)) :
      ∀ x, x (chart j) = true → ψ x = 0 := by
    apply runLayered_blank_targets (formats i).circuit (chart j) (hChart j)
    apply scheduledFirstReply_auxBlank P original rounds bits diagnosis continuation policy C₀ d κ L
      modes M hWidth formats anchor i ((defect P.n).data j)
    rintro ⟨k,hk⟩
    exact hj ⟨k,(defect P.n).data.injective hk⟩
  exact markedKeepInput_of_chartBlank chart ψ hBlank x

/-- The coherent scheduled prefix preserves any condition on the
initialized source tape, including at the end of the attempt clock. -/
theorem scheduledPrefix_initial_support {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (t : ℕ) (valid : Qubits (MarkedSourcePrepass.width original rounds K bits) → Prop),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → valid (x ∘ place)) →
    ∀ x, prefixState A prepass t x ≠ 0 → valid (x ∘ place) := by
  intro K base reserved area baseWire work place formats anchor t valid A prepass hInitial
  classical
  let seed := initialInBase original rounds K bits diagnosis continuation policy
  let word := prefixCircuit A [] t
  let φ := runLayered prepass (zeroState area)
  have hState : prefixState A prepass t = runLayered word φ := by
    rw [← prefixCircuit_run A prepass t,prefixCircuit_run_from]
    exact (prefixCircuit_run_from A [] t φ).symm
  have hComm (b : Qubits (MarkedSourcePrepass.width original rounds K bits)) :
      markedHistoryFiber (fun x => x ∘ place) b (runLayered word φ) =
        runLayered word (markedHistoryFiber (fun x => x ∘ place) b φ) :=
    scheduledPrefix_baseFiber (time := time) P base M hWidth work seed
      (fun i j => initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy i j)
      id b t formats anchor φ
  rw [hState]
  exact historySupport_of_commutes word (fun x => x ∘ place) valid φ hComm hInitial

/-- The first ciphertext reply and all earlier calls preserve validity
of the actual initialized source tape on occupied branches. -/
theorem scheduledFirstReply_initial_support {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (i : Fin rounds) (valid : Qubits (MarkedSourcePrepass.width original rounds K bits) → Prop),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → valid (x ∘ place)) →
    ∀ x, runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val) x ≠ 0 → valid (x ∘ place) := by
  intro K base reserved area baseWire work place formats anchor i valid A prepass hInitial
  let seed := initialInBase original rounds K bits diagnosis continuation policy
  have hPrefix (x : Qubits area) (hx : prefixState A prepass i.val x ≠ 0) : valid (x ∘ place) :=
    scheduledPrefix_initial_support P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
      formats anchor i.val valid hInitial x hx
  let ports := (A i).firstPorts
  let e := ports.placement rounds
  have hOff (j : Fin (MarkedSourcePrepass.width original rounds K bits)) : place j ∉ Set.range e :=
    scheduledPorts_off_formatterBase (time := time) P base M hWidth i false (seed j)
  intro x hx
  by_contra h
  change runLayered (Steane.embedCircuit e _) (prefixState A prepass i.val) x ≠ 0 at hx
  rw [Steane.runEmbedded_apply] at hx
  have hZero : (fun y => prefixState A prepass i.val (Steane.replaceBits e x y)) = fun _ => 0 := by
    funext y
    by_contra hy
    have hSame : Steane.replaceBits e x y ∘ place = x ∘ place :=
      funext fun j => Steane.replaceBits_outside _ _ _ _ (hOff j)
    exact h (hSame ▸ hPrefix _ hy)
  rw [hZero,Steane.runLayered_zero] at hx
  exact hx rfl

/-- The physical mark bank and the zero abort input remain correct
through each occupied prefix, including the terminal prefix. -/
theorem scheduledPrefix_counterInputs {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9) (t : ℕ),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ x : Qubits area, prefixState A prepass t x ≠ 0 →
    let v := x ∘ place
    let tape := (tapeLayout original rounds K bits).read v
    (∀ j, v (marks original rounds K bits j) = tape.marks j) ∧ v (zeroWire original rounds K bits) = false := by
  intro K base reserved area baseWire work place formats anchor t A prepass
  let valid (v : Qubits (MarkedSourcePrepass.width original rounds K bits)) : Prop :=
    (∀ j, v (marks original rounds K bits j) = ((tapeLayout original rounds K bits).read v).marks j) ∧
      v (zeroWire original rounds K bits) = false
  apply scheduledPrefix_initial_support P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth formats anchor t valid
  intro y hy
  have hMark := (scheduledCircuit_records P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    hd hTime hCap y hy).1
  obtain ⟨x,hx,hSame⟩ := scheduledCircuit_occupied P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    hTime hCap y hy
  exact ⟨hMark,(congrFun hSame _).trans (placedCircuit_zeroWire P.n original rounds K bits diagnosis continuation policy reserved d hd x hx)⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceScheduledBranchMarginals


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMarkedKeepLayout MarkedRuntimeAttempt
open NativeTapeTemplate Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- In an original scheduled attempt, the keep and test marginals can
be evaluated on the preceding state, before the current prover reply
or private G/B measurement has taken place. -/
theorem scheduledMarked_branchMass {S : QFHEScheme} {rounds cap time privateWidth tapeWidth original : ℕ}
    {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (work : Fin rounds → Fin privateWidth ↪ Fin base)
    (tapeInBase : Fin tapeWidth ↪ Fin base) (hOff : ∀ j, tapeInBase j ∉ Set.range (work i))
    (seedInTape : Fin original ↪ Fin tapeWidth) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits tapeWidth → RSPMarkedTape modes.length)
    (c : SourceCounters i.val modes.length d) (b : Bool) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9) (prepass : Layered area),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let seed := (seedInTape.trans tapeInBase).trans (coreWire base reserved)
    let readTape (x : Qubits area) := x ∘ baseWire ∘ tapeInBase
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed (tape ∘ readTape)
    let branch (x : Qubits area) := rspIndexedChoice C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (readTape x ∘ seedInTape))) i.val
    (if b then X.tagMass i.val c .keep + X.tagMass i.val c .keepFailure else
      X.tagMass i.val c .testLoss + X.tagMass i.val c .testWin) =
      ∑ x : Qubits area, if X.counts i.val x = c ∧ branch x = b then ‖X.state i.val x‖^2 else 0 := by
  intro W reserved extra area baseWire formats anchors prepass A seed readTape X branch
  let choose (raw : Qubits tapeWidth) := rspIndexedChoice C₀ modes.length d
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (raw ∘ seedInTape))) i.val
  have hState : X.state (i.val+1) = runLayered ((A i).circuit i) (X.state i.val) :=
    prefixState_succ A prepass i.val i.isLt
  have hRead (x : Qubits area) (_hx : X.state (i.val+1) x ≠ 0) :
      NativeMarkedCounterTrajectory.isKeep (X.attempt i.val x) = branch x :=
    nativeMarkedRunAttempt_isKeep (S := S) A decode C₀ d κ L bits clip modes seed (tape ∘ readTape) i.val x
  have hComm := scheduled_priorCounterFiber (S := S) (time := time) P base M hWidth i (le_refl i.val) work tapeInBase
    hOff seedInTape decode C₀ d κ L bits clip modes tape (fun counter raw => (counter,choose raw)) (c,b)
    formats anchors (X.state i.val)
  exact X.tagMass_branch_of_commutes i.val c branch ((A i).circuit i) hState (fun _ => rfl) hRead b hComm

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedIndexedSides


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

def markedSidePolicyMode : SourceSubstitution SourceDefectFamily → Option (Bool ⊕ SourceDefectFamily)
  | .ideal => some (.inl true)
  | .real => some (.inl false)
  | .paired f => some (.inr f)
  | .abort => none

private noncomputable def cvqcPrivate14_markedSidePolicy {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (P : Prover) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (i : ℕ) (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (_slot : Bool × Option SourceDefectFamily) (policy : SourceSubstitution SourceDefectFamily)
    (state : Σ k, NativeSourceKetHistory P.n k) : Σ k, NativeSourceKetHistory P.n k := by
  classical
  exact if rspChoosePreparation C₀ K d coins.keep && decide (state.1 < K) then
    ⟨state.1+1,match markedSidePolicyMode policy with
      | none => 0
      | some m => nativeSourceMarkedSideRetained P S κ L anchor choose right state.1 i m state.2⟩
  else ⟨state.1,nativeSourceMarkedSideOrdinary P S κ L decode (fun _ _ => request) right state.1 i state.2⟩

/-- The selected physical side follows the actual mark policy online,
in the original attempt clock. Disallowed branches have no surviving
side mass, while the retained-position count follows the physical keep. -/
noncomputable def nativeSourceIndexedMarkedSide {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (right : Bool) : ℕ → Σ k, NativeSourceKetHistory P.n k :=
  rspRunMarkedPrefix C₀ d modes coins tape (cvqcPrivate14_markedSidePolicy C₀ modes.length d P anchor decode choose right)
    ⟨0,Finsupp.single ([],ψ) 1⟩

private theorem cvqcPrivate14_retainedLength_mono (choose : ℕ → Bool) (K : ℕ) :
    Monotone (fun i => (rspKeptIndices choose K i).length) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [rspKeptIndices_succ]
  split <;> simp

/-- The marked chronology and the exact online retained-rank policy
produce the same surviving positive side, including shortage cases. -/
theorem nativeSourceIndexedMarkedSide_eq_windows {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d attempts : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (right : Bool) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length attempts
    let request := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    ∀ mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily,
      (∀ k : Fin windows.before.length, markedSidePolicyMode (tape.substitution d k.val) = some (mode k)) →
      nativeSourceIndexedMarkedSide P C₀ d modes coins tape anchor decode choose ψ right attempts =
        (⟨windows.before.length,nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right⟩ :
          Σ k, NativeSourceKetHistory P.n k) := by
  classical
  intro pick windows request mode hMode
  let K := modes.length
  let m := windows.before.length
  let count (i : ℕ) := (rspKeptIndices pick K i).length
  let R (k i : ℕ) := nativeSourceMarkedSideRetained P S κ L anchor choose right k i
    (if h : k < m then mode ⟨k,h⟩ else .inl false)
  let U := nativeSourceMarkedSideOrdinary P S κ L decode request right
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  let tag (i : ℕ) : ℕ × Bool := (i,decide (i ∈ rspKeptIndices pick K attempts))
  let X := nativeSourceIndexedMarkedSide P C₀ d modes coins tape anchor decode choose ψ right
  have hLength : m = count attempts := by
    have h := (rspSourceKeepWindows_spec pick K attempts).1
    simpa only [List.length_map,count,m] using congrArg List.length h
  have hRun (j : ℕ) (hj : j ≤ attempts) :
      ((List.range j).map tag).foldl (dependentSourceTaggedStep U R) ⟨0,initial⟩ = X j ∧ (X j).1 = count j := by
    induction j with
    | zero =>
      refine ⟨rfl,?_⟩
      change 0 = count 0
      simp only [count,rspKeptIndices,List.range_zero,List.filter_nil,List.take_nil,List.length_nil]
    | succ i ih =>
      have hOld := ih (Nat.le_of_succ_le hj)
      have hAt := rspKeptIndices_mem_at pick K (show i < attempts from hj)
      rw [List.range_succ,List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil,hOld.1]
      change dependentSourceTaggedStep U R (X i) (tag i) = X (i+1) ∧ (X (i+1)).1 = count (i+1)
      have hRec : X (i+1) = cvqcPrivate14_markedSidePolicy (S := S) (κ := κ) (L := L) (bits := bits) C₀ K d P anchor decode choose right i
          (rspIndexedRequest C₀ d modes coins i) (coins i)
          (rspIndexedMarkedSlot C₀ d modes coins tape i) (rspIndexedMarkedPolicy C₀ d modes coins tape i) (X i) := by
        simp only [X,nativeSourceIndexedMarkedSide,rspRunMarkedPrefix,K]
      rw [hRec]
      by_cases hKeep : pick i = true ∧ count i < K
      · have hFlag : (tag i).2 = true := decide_eq_true (hAt.mpr hKeep)
        have hControl : (rspChoosePreparation C₀ K d (coins i).keep && decide ((X i).1 < K)) = true := by
          rw [hOld.2]
          exact Bool.and_eq_true_iff.mpr ⟨hKeep.1,decide_eq_true hKeep.2⟩
        have hKept : count (i+1) = count i + 1 := by
          unfold count
          rw [rspKeptIndices_succ,if_pos (Bool.and_eq_true_iff.mpr ⟨hKeep.1,decide_eq_true hKeep.2⟩)]
          simp only [List.length_append,List.length_singleton]
        have hRank : count i < m := by
          rw [hLength]
          exact (Nat.lt_of_succ_le hKept.ge).trans_le (cvqcPrivate14_retainedLength_mono pick K hj)
        have hPolicy : markedSidePolicyMode (rspIndexedMarkedPolicy C₀ d modes coins tape i) =
            some (mode ⟨count i,hRank⟩) := by
          rw [rspIndexedMarkedPolicy,if_pos hKeep.1]
          exact hMode ⟨count i,hRank⟩
        have hActualRank : (X i).1 < m := hOld.2.symm ▸ hRank
        have hModeEq : mode ⟨(X i).1,hActualRank⟩ = mode ⟨count i,hRank⟩ :=
          congrArg mode (Fin.ext hOld.2)
        simp only [dependentSourceTaggedStep,cvqcPrivate14_markedSidePolicy]
        rw [if_pos hFlag,if_pos hControl]
        simp only [hPolicy,hKept,R,dif_pos hActualRank,hModeEq,tag]
        exact ⟨trivial,congrArg (·+1) hOld.2⟩
      · have hFlag : (tag i).2 = false := decide_eq_false (fun h => hKeep (hAt.mp h))
        have hControl : (rspChoosePreparation C₀ K d (coins i).keep && decide ((X i).1 < K)) = false := by
          rw [hOld.2]
          apply Bool.eq_false_of_not_eq_true
          intro h
          obtain ⟨hp,hk⟩ := Bool.and_eq_true_iff.mp h
          exact hKeep ⟨hp,of_decide_eq_true hk⟩
        have hLocal : (pick i && decide (count i < K)) ≠ true := by
          intro h
          obtain ⟨hp,hk⟩ := Bool.and_eq_true_iff.mp h
          exact hKeep ⟨hp,of_decide_eq_true hk⟩
        have hSame : count (i+1) = count i := by
          unfold count
          rw [rspKeptIndices_succ,if_neg hLocal]
        have hNoFlag : ¬ (tag i).2 = true := by rw [hFlag]; decide
        have hNoCtrl : ¬ (rspChoosePreparation C₀ K d (coins i).keep && decide ((X i).1 < K)) = true := by
          rw [hControl]
          decide
        simp only [dependentSourceTaggedStep,cvqcPrivate14_markedSidePolicy]
        rw [if_neg hNoFlag,if_neg hNoCtrl]
        exact ⟨rfl,hOld.2.trans hSame.symm⟩
  have hTagged : windows.tagged = (List.range attempts).map tag :=
    rspSourceKeepWindows_tagged pick K attempts
  exact (hRun attempts le_rfl).1.symm.trans
    ((congrArg (fun tags => tags.foldl (dependentSourceTaggedStep U R) ⟨0,initial⟩) hTagged.symm).trans
      (nativeSourceMarkedSideWindows_tagged P S κ L windows anchor decode request choose ψ mode right))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceStoppedCounterPayoff


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity SourceMarkNativeTicket
open scoped Classical

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- A surviving original history at the marked cutoff determines
exactly the stopped mark set and a family at every marked position. -/
theorem nativeSourceStoppedCounter_selectedFamilies
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N
    let log := rspIndexedLog decode C₀ d modes coins reply N
    let A := Finset.univ.filter fun i => tape.marks i = true
    C.aborted = false → rspAttemptChecks C₀ d modes.length log = true → C.marks.val = d →
      A.card = d ∧ ∀ i : ↥A, (tape.families i.val).isSome = true := by
  intro C log A hLive hCheck hD
  let K := modes.length
  let pick := rspIndexedChoice C₀ K d coins
  let rows := rspKeptIndices pick K N
  have hEnough : K ≤ log.retained.length := by
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hCheck
    exact hCheck.1
  have hLog : log.retained.length = min K C.keeps.val :=
    (rspIndexedMarkedCounters_log decode C₀ d modes coins reply tape bad expectedBad N).2.2.2
  have hKept : K ≤ C.keeps.val := hEnough.trans (hLog.le.trans (min_le_right _ _))
  have hLen : rows.length = K := by
    have he : rows.length = log.retained.length := by
      simp only [log,rspIndexedLog,List.length_reverse,List.length_map,rows,pick,K]
    rw [he,hLog,min_eq_left hKept]
  have hPrefix (j : ℕ) :
      SourceCounters.tapeCount tape.marks j = (A.filter fun i => i.val < j).card := by
    unfold SourceCounters.tapeCount
    let V := A.filter fun i => i.val < j
    calc
      _ = ∑ i : Fin K, if i ∈ V then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val < j <;> cases ht : tape.marks i <;> simp [V,A,hi,ht]
      _ = _ := by
        rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i ∈ V) = V by ext i; simp]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,V]
  have hA : A.card = d := by
    have hM : C.marks.val = SourceCounters.tapeCount tape.marks C.keeps.val :=
      (rspIndexedMarkedCounters_tape decode C₀ d modes coins reply tape bad expectedBad N).1
    rw [hPrefix,Finset.filter_eq_self.mpr (fun i _ => i.isLt.trans_le hKept)] at hM
    exact hM.symm.trans hD
  refine ⟨hA,?_⟩
  intro i
  have hAt : i.val.val < rows.length := hLen.symm ▸ i.val.isLt
  let j := rows[i.val.val]
  have hRank := rspKeptIndices_rank pick K N i.val.val hAt
  change j < N ∧ pick j = true ∧ (rspKeptIndices pick K j).length = i.val.val at hRank
  have hIndex : rspIndexedMarkedKept C₀ K d coins j = i.val.val := hRank.2.2
  have hBelow : rspIndexedMarkedKept C₀ modes.length d coins j < modes.length := by
    change rspIndexedMarkedKept C₀ K d coins j < K
    rw [hIndex]
    exact i.val.isLt
  have hNot := rspMarkedCounter_no_abort_policy decode C₀ d N modes coins reply tape bad expectedBad
    hLive j hRank.1 hRank.2.1 hBelow
  have hHere : tape.marks i.val = true := (Finset.mem_filter.mp i.property).2
  have hEarlier : SourceCounters.tapeCount tape.marks i.val.val < d := by
    rw [hPrefix,← hA]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _,fun he => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (show i.val ∈ A.filter (fun p => p.val < i.val.val) from he.symm ▸ i.property)).2
  cases hFamily : tape.families i.val with
  | some f => rfl
  | none =>
    exfalso
    apply hNot
    change tape.substitution d (rspIndexedMarkedKept C₀ K d coins j) = .abort
    rw [hIndex]
    have hi : i.val.val < modes.length := i.val.isLt
    simp only [RSPMarkedTape.substitution,if_pos hi,sourceSubstitution,if_pos hEarlier,
      SourceCounters.nextTapeMark,dif_pos hi,RSPMarkedTape.familyAt,Fin.eta,hHere,if_true,hFamily]

/-- At the physical end of the run, take the original retained windows
with the exact stopped marked substitution at each reached position. -/
theorem nativeSourceIndexedStoppedSide_eq_window
    (P : Prover) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (right : Bool) (A : Finset (Fin modes.length)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i)) :
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length N
    let request := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    ∀ hFull : windows.before.length = modes.length,
      nativeSourceIndexedMarkedSide P C₀ d modes coins tape anchor decode choose ψ right N =
        (⟨windows.before.length,nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ
          (nativeStoppedMarkedMode A family ∘ Fin.cast hFull) right⟩ : Σ k, NativeSourceKetHistory P.n k) := by
  intro windows request hFull
  apply nativeSourceIndexedMarkedSide_eq_windows
  intro i
  let j := Fin.cast hFull i
  change markedSidePolicyMode (tape.substitution d j.val) = some (nativeStoppedMarkedMode A family j)
  rw [nativeStoppedMarkedMode_eq_static A hA family tape hMark hFamily j]
  cases nativeStoppedMarkedMode A family j with
  | inl b => cases b <;> rfl
  | inr f => rfl

/-- When the original score and shortage checks pass, the terminal
weighted counter readout uses precisely the selected-family count in
the stopped expansion. Every aborting or original rejecting branch
contributes zero. -/
theorem nativeSourceCounter_payoff_of_slots
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (right : Bool) (s : ℝ)
    (A : Finset (Fin modes.length)) (family : ↥A → SourceDefectFamily)
    (hSlot : ∀ i : Fin modes.length,
      (match tape.substitution d i.val with
      | .paired f => (expectedBadSide right (some f)).toNat
      | _ => 0) = if h : i ∈ A then (expectedBadSide right (some (family ⟨i,h⟩))).toNat else 0)
    (hSide : ∀ i < N, ∀ f : SourceDefectFamily,
      rspIndexedChoice C₀ modes.length d coins i = true →
      rspIndexedMarkedKept C₀ modes.length d coins i < modes.length →
      tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) = .paired f →
      expectedBad i = expectedBadSide right (some f)) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N
    let log := rspIndexedLog decode C₀ d modes coins reply N
    let accept := !C.aborted && rspAttemptChecks C₀ d modes.length log
    (if accept then Real.exp (s*C.failures.val) else 0) =
      if accept then Real.exp (s * nativeMarkedFamilyFailures A family right) else 0 := by
  intro C log accept
  by_cases hPass : accept = true
  · rw [if_pos hPass,if_pos hPass]
    have hAccept : (!C.aborted && rspAttemptChecks C₀ d modes.length log) = true := hPass
    have hLive : C.aborted = false := by
      have h := (Bool.and_eq_true_iff.mp hAccept).1
      simpa using h
    have hChecked := (Bool.and_eq_true_iff.mp hAccept).2
    have hEnough : modes.length ≤ log.retained.length := by
      simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hChecked
      exact hChecked.1
    have hRank : rspIndexedMarkedKept C₀ modes.length d coins N = modes.length := by
      have hLen : rspIndexedMarkedKept C₀ modes.length d coins N = log.retained.length := by
        simp only [log,rspIndexedLog,List.length_reverse,List.length_map,rspIndexedMarkedKept]
      have hBound : rspIndexedMarkedKept C₀ modes.length d coins N ≤ modes.length := by
        simp only [rspIndexedMarkedKept,rspKeptIndices_count,min_le_left]
      omega
    have hf := rspMarkedCounters_failureCount decode C₀ d N modes coins reply tape bad expectedBad
      (fun f => expectedBadSide right (some f)) hLive hSide
    rw [hRank,← Fin.sum_univ_eq_sum_range] at hf
    change C.failures.val = _ at hf
    have hF : C.failures.val = nativeMarkedFamilyFailures A family right := by
      refine hf.trans ?_
      have hSum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin modes.length)) = Finset.univ)
        (fun i _ => hSlot i)
      refine hSum.trans ?_
      rw [← Finset.sum_attach_eq_sum_dite A (fun i => (expectedBadSide right (some (family i))).toNat),
        ← Finset.univ_eq_attach]
      unfold nativeMarkedFamilyFailures
      apply Finset.sum_congr rfl
      intro i _
      cases right
      · cases h : (sourceDefectPair (family i).2).1 <;> simp [expectedBadSide,h]
      · cases h : (sourceDefectPair (family i).2).2 <;> simp [expectedBadSide,h]
    rw [hF]
  · rw [if_neg hPass,if_neg hPass]

/-- A tape at the cutoff counts failures at its designated retained slots. -/
theorem nativeSourceStoppedCounter_slot {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (tape : RSPMarkedTape K) (right : Bool)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i)) (i : Fin K) :
    (match tape.substitution d i.val with
    | .paired f => (expectedBadSide right (some f)).toNat
    | _ => 0) = if h : i ∈ A then (expectedBadSide right (some (family ⟨i,h⟩))).toNat else 0 := by
  rw [nativeStoppedMarkedMode_eq_static A hA family tape hMark hFamily i]
  by_cases hi : i ∈ A
  · have he : nativeStoppedMarkedMode A family i = .inr (family ⟨i,hi⟩) := dif_pos hi
    rw [he,dif_pos hi]
  · have he : nativeStoppedMarkedMode A family i = .inl (decide (∃ j ∈ A, i < j)) := dif_neg hi
    rw [he,dif_neg hi]
    cases decide (∃ j ∈ A, i < j) <;> rfl

/-- A tape at the cutoff uses its stopped family count in the physical
accepted terminal counter payoff. -/
theorem nativeSourceStoppedCounter_payoff
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (right : Bool) (s : ℝ)
    (A : Finset (Fin modes.length)) (hA : A.card = d) (family : ↥A → SourceDefectFamily)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i))
    (hSide : ∀ i < N, ∀ f : SourceDefectFamily,
      rspIndexedChoice C₀ modes.length d coins i = true →
      rspIndexedMarkedKept C₀ modes.length d coins i < modes.length →
      tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) = .paired f →
      expectedBad i = expectedBadSide right (some f)) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N
    let log := rspIndexedLog decode C₀ d modes coins reply N
    let accept := !C.aborted && rspAttemptChecks C₀ d modes.length log
    (if accept then Real.exp (s*C.failures.val) else 0) =
      if accept then Real.exp (s * nativeMarkedFamilyFailures A family right) else 0 := by
  exact nativeSourceCounter_payoff_of_slots decode C₀ d N modes coins reply tape bad expectedBad right s A family
    (nativeSourceStoppedCounter_slot A hA family tape right hMark hFamily) hSide

end QSampVerif.HNTest.NativeLabel

end


