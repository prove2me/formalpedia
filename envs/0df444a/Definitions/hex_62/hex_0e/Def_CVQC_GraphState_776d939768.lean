-- Prove2me | Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
-- name    : CVQC_GraphState_776d939768
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T09:54:12.233007+00:00
-- url     : https://prove2.me/theorems/620e8680-eb5e-5ea6-910f-b582749b9b3b
-- title:
--   Pristine Charged Frame Reference
-- statement:
--   - **Pristine Charged Frame Reference.** Accumulate the real reference of an original raw cell with the same source weights used for the signed graph output.
--   - **Pristine Ranked Profile Read.** The original encoded exact coins and rank tables start immediately after the original source, graph pad and sweep-mask coordinates.
--   - **Original Ranked Graph Source Factors.** The active clear ket of the original provider is the current roster's own clear graph product, with the supplied exact spectator.
--   - **Graph Four Reference Chronology.** The public Four raw replies and Pauli labels preserve the ciphertext reference when all clear branch gates are discarded.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristineChargedFrameReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineChargedFrameReference.lean), [Lem_QSampVerif_ProtocolNativePristineRankedProfileRead](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedProfileRead.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphSourceFactors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceFactors.lean), [Lem_QSampVerif_ProtocolNativeGraphFourReferenceChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourReferenceChronology.lean), [Lem_QSampVerif_ProtocolNativePristinePhysicalFrameBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePhysicalFrameBudget.lean), [Lem_QSampVerif_ProtocolNativePristineRankedProfileCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedProfileCentered.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphPackedPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedPair.lean), [Lem_QSampVerif_ProtocolNativeGraphFourDecorationBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourDecorationBudget.lean), [Lem_QSampVerif_ProtocolNativePristinePhysicalProfileEstimate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePhysicalProfileEstimate.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderFiber.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineChargedFrameReference.lean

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

import Definitions.hex_28.hex_44.Def_CVQC_GraphState_0b599fc7cd
import Definitions.hex_c8.hex_15.Def_CVQC_GraphState_be85d556ba
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_7f.hex_cc.Def_CVQC_GraphState_d29a2d99a0
import Definitions.hex_b1.hex_1c.Def_CVQC_GraphState_d9ad512927
import Definitions.hex_7b.hex_8f.Def_CVQC_GraphState_b433f16e2a
import Definitions.hex_34.hex_80.Def_CVQC_FourState_2bb01c8d72
import Definitions.hex_91.hex_b6.Def_CVQC_GraphState_62cbf6787a
import Definitions.hex_a9.hex_13.Def_CVQC_GraphState_36487aa51b
import Definitions.hex_be.hex_76.Def_CVQC_GraphState_a3e0107484
import Definitions.hex_d4.hex_43.Def_CVQC_Protocol_ba6a9c08b2
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd
import Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineChargedFrameReference


set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- Accumulate the real reference of an original raw cell with the
same source weights used for the signed graph output. -/
noncomputable def nativeSourcePristineGraphRawReference {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (value : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) : ℝ :=
  (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
    (fun bg full outside raw outTags unchecked tail s tags =>
      (value bg full outside raw outTags unchecked tail s tags : ℂ))).re

/-- A finite family of original source references is summed using the
same raw-cell chart and every one of its original weights. -/
theorem nativeSourcePristineGraphRawReference_sum {S : QFHEScheme} {A : Type*} [Fintype A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (value : A → NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :
    let fold := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    (∑ a : A, fold (value a)) =
      fold (fun bg full outside raw outTags unchecked tail s tags =>
        ∑ a : A, value a bg full outside raw outTags unchecked tail s tags) := by
  intro fold
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := A → ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags a =>
      (value a bg full outside raw outTags unchecked tail s tags : ℂ)
  let all := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f data
  let total : (A → ℂ) →ₗ[ℂ] ℂ := ∑ a : A, LinearMap.proj a
  have hAt (a : A) : (all a).re = fold (value a) :=
    congrArg Complex.re (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data
      (LinearMap.proj a : (A → ℂ) →ₗ[ℂ] ℂ))
  simp only [← hAt,← Complex.re_sum]
  have hTotal : total all = ∑ a : A, all a := by simp only [total,LinearMap.sum_apply,LinearMap.proj_apply]
  rw [← hTotal]
  have hMap := congrArg Complex.re
    (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data total)
  simpa only [fold,nativeSourcePristineGraphRawReference,all,data,total,LinearMap.sum_apply,LinearMap.proj_apply,
    Complex.ofReal_sum] using hMap

theorem nativeSourcePristineGraphRawReference_scale {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (value : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (c : ℝ) :
    let fold := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    fold (fun bg full outside raw outTags unchecked tail s tags => c*value bg full outside raw outTags unchecked tail s tags) =
      c*fold value := by
  intro fold
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      (value bg full outside raw outTags unchecked tail s tags : ℂ)
  let scale : ℂ →ₗ[ℂ] ℂ := (c : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have hMap := congrArg Complex.re
    (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data scale)
  have hRe (z : ℂ) : ((c : ℂ)*z).re = c*z.re := by simp [Complex.mul_re]
  simpa only [fold,nativeSourcePristineGraphRawReference,data,scale,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,
    hRe,Complex.ofReal_mul] using hMap.symm

/-- For a fixed charged graph frame, sum the original Fourier letters
and both disjoint minority signs through the same raw source chart.
The per-cell physical axis reference loses at most one factor of two
for each marked original first reply. -/
theorem nativeSourcePristineGraphReference_chargedFrame_le {S : QFHEScheme} {Letters : Type*} [Fintype Letters]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool)
    (hNormalized : ∀ setup,
      let marked := nativeSourceCastFamily hModes.symm T f
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setup cipher reference anchor marked.1 marked.2 right ≤ 1)
    (mass : Bool → Letters → NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right
    let fold := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    (∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      (∑ nu : Letters, ∑ neg : Bool, mass neg nu bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref bg full outside raw outTags unchecked tail s tags) →
    (∑ nu : Letters, ∑ neg : Bool, fold (mass neg nu)) ≤ (2 : ℝ)^T.card := by
  intro ref fold hMass
  let summed : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ∑ nu : Letters, ∑ neg : Bool, mass neg nu bg full outside raw outTags unchecked tail s tags
  let spectrum (q : Letters × Bool) := mass q.2 q.1
  have hSum := nativeSourcePristineGraphRawReference_sum P p N K m hK hSize cipher reference t T f spectrum
  have hSum' : (∑ nu : Letters, ∑ neg : Bool, fold (mass neg nu)) = fold summed := by
    simpa only [Fintype.sum_prod_type,spectrum,summed,fold] using hSum
  rw [hSum']
  let budget := (2 : ℝ)^T.card
  let scaled : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      budget * ref bg full outside raw outTags unchecked tail s tags
  have hLocal : fold summed ≤ fold scaled :=
    nativeSourcePristineGraphRawFold_referenceMono P p N K m hK hSize cipher reference t T f summed scaled hMass
  have hScale : fold scaled = budget * fold ref :=
    nativeSourcePristineGraphRawReference_scale P p N K m hK hSize cipher reference t T f ref budget
  have hRef : fold ref ≤ 1 :=
    nativeSourcePristineGraphReferenceFold_le_one P p N K m hK hSize hModes cipher reference anchor t T f right hNormalized
  exact hLocal.trans (hScale.le.trans (mul_le_of_le_one_right (by positivity) hRef))

/-- Fold a recorded cross-arm bound into the original raw source
average. Both positive arms retain the exact same source weights. -/
theorem nativeSourcePristineGraphRawFold_centered_cauchy {S : QFHEScheme} {O : Type*} [Fintype O]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (target : O → ℂ) (error : ℝ) (hError : 0 ≤ error)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := O → ℂ) P p N K m hK hSize cipher reference T f)
    (left right : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (hBound : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      let l := left bg full outside raw outTags unchecked tail s tags
      let r := right bg full outside raw outTags unchecked tail s tags
      0 ≤ l ∧ 0 ≤ r ∧
        acceptedL1 (centerAccepted target (read bg full outside raw outTags unchecked tail s tags)) ≤ error*Real.sqrt (l*r)) :
    let ref := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    0 ≤ ref left ∧ 0 ≤ ref right ∧
      acceptedL1 (centerAccepted target (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read)) ≤
        error*Real.sqrt (ref left*ref right) := by
  intro ref
  let cross : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      Real.sqrt (left bg full outside raw outTags unchecked tail s tags * right bg full outside raw outTags unchecked tail s tags)
  have hCS : 0 ≤ ref left ∧ 0 ≤ ref right ∧ ref cross ≤ Real.sqrt (ref left*ref right) :=
    nativeSourcePristineGraphRawFold_cauchy P p N K m hK hSize cipher reference t T f left right cross fun
      bg full outside raw outTags unchecked tail s tags hs => by
        have h := hBound bg full outside raw outTags unchecked tail s tags hs
        exact ⟨h.1,h.2.1,le_rfl⟩
  let localBound : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags => error*cross bg full outside raw outTags unchecked tail s tags
  have hLocal : acceptedL1 (centerAccepted target (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read)) ≤
      ref localBound :=
    nativeSourcePristineGraphRawFold_centered_le P p N K m hK hSize cipher reference t T f target read localBound
      fun bg full outside raw outTags unchecked tail s tags hs => (hBound bg full outside raw outTags unchecked tail s tags hs).2.2
  have hScale : ref localBound = error*ref cross :=
    nativeSourcePristineGraphRawReference_scale P p N K m hK hSize cipher reference t T f cross error
  refine ⟨hCS.1,hCS.2.1,hLocal.trans (hScale.le.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left hCS.2.2 hError

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead


set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 17200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

attribute [local irreducible] protocolNativePristineRankedMarkedSector protocolPreparationPublicSetup
  protocolPreparationGeometry protocolCoinPrecision protocolScale protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate2_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate2_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate2_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate2_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- The original encoded exact coins and rank tables start immediately
after the original source, graph pad and sweep-mask coordinates. -/
def protocolNativePristineRankedRosterTape (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (roster : cvqcPrivate2_Roster lam C) : Str :=
  List.replicate boundary false ++ List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
    (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)

/-- Use the original source mode at each marked square slot of the
actual exact-coins and rank roster. -/
def protocolNativePristineRankedRosterProfile (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap boundary : ℕ) (T : Finset (Fin (cvqcPrivate2_K lam C))) (roster : cvqcPrivate2_Roster lam C) : Fin T.card → Bool :=
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let p := protocolPreparationFrontSetup source b lam C suffixCap plans
  originalGraphMarkedModeProfile T p.modes

/-- Choose an actual roster tape from an attained marked mode profile.
For an empty profile fiber the tape supplies only a public source chart. -/
def protocolNativePristineRankedProfileTape (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap boundary : ℕ) (T : Finset (Fin (cvqcPrivate2_K lam C))) (profile : Fin T.card → Bool) : Str :=
  if h : ∃ r : cvqcPrivate2_Roster lam C, protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile then
    protocolNativePristineRankedRosterTape lam C boundary h.choose
  else []

theorem protocolNativePristineRankedProfileTape_modes (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap boundary : ℕ) (T : Finset (Fin (cvqcPrivate2_K lam C))) (profile : Fin T.card → Bool)
    (h : ∃ r : cvqcPrivate2_Roster lam C, protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile) :
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T profile
    let plans := protocolRosterPlansFromTape lam C boundary tape
    originalGraphMarkedModeProfile T (protocolPreparationFrontSetup source b lam C suffixCap plans).modes = profile := by
  simp only [protocolNativePristineRankedProfileTape,dif_pos h]
  exact h.choose_spec

/-- Evaluate one actual roster on a common source raw chart. The mode
request book, physical Bell and graph callbacks, and entire suffix
come from the same original encoded roster. -/
def protocolNativePristineRankedRosterRawReader {S : QFHEScheme} (front prior V : ClassicalVerifier)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (P : Prover) (suffixCap boundary : ℕ)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate2_K lam C = p.side*p.side) (hSize : cvqcPrivate2_M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (cvqcPrivate2_K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cvqcPrivate2_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : cvqcPrivate2_Roster lam C) :
    let N := rspAttemptCount p.calibration (cvqcPrivate2_K lam C) p.defect
    NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
      P p N (cvqcPrivate2_K lam C) (cvqcPrivate2_M lam C) hK hSize (fun _ => default) reference T f := by
  intro N
  let after := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
    (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup source b lam C suffixCap plans
  let modes := actual.modes
  let qSetup : RSPPublicSetup := {p with modes := modes}
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hs' := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).1
  let h := protocolPreparationFrontSetup_valid source b lam C suffixCap plans
  let hMode : modes.length = cvqcPrivate2_K lam C := h.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hs').symm
  let hPlaced : mbqcPlanVertices plans ≤ qSetup.side*qSetup.side :=
    (congrArg mbqcVertexCount hGeo).le.trans hSize
  exact fun bg full outside raw outTags unchecked tail s tags o =>
    let physical := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P qSetup N (cvqcPrivate2_M lam C) (cvqcPrivate2_K lam C)
      hMode.symm (hMode.trans hK) plans hPlaced after width T f majority q word neg o
    let read := nativeSourcePristineGraphModeCellReader P p N (cvqcPrivate2_K lam C) (cvqcPrivate2_M lam C) hK hSize modes hMode
      (fun _ => default) reference (fun _ => 0) T f physical
    read bg full outside raw outTags unchecked tail s tags

/-- The original exact-roster mean at a fixed admitted raw cell and
marked mode profile, with the full original roster denominator. -/
def protocolNativePristineRankedProfileRawReader {S : QFHEScheme} (front prior V : ClassicalVerifier)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (P : Prover) (suffixCap boundary : ℕ)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate2_K lam C = p.side*p.side) (hSize : cvqcPrivate2_M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (cvqcPrivate2_K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cvqcPrivate2_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (profile : Fin T.card → Bool) :
    let N := rspAttemptCount p.calibration (cvqcPrivate2_K lam C) p.defect
    NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
      P p N (cvqcPrivate2_K lam C) (cvqcPrivate2_M lam C) hK hSize (fun _ => default) reference T f :=
  fun bg full outside raw outTags unchecked tail s tags =>
    (Fintype.card (cvqcPrivate2_Roster lam C) : ℂ)⁻¹ • ∑ r : cvqcPrivate2_Roster lam C,
      if protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile then
        protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
          reference width T f majority q word neg r bg full outside raw outTags unchecked tail s tags
      else 0

/-- A profile omitted by the original rosters has zero readout at
every raw cell on its source chart. -/
theorem protocolNativePristineRankedProfileRawReader_empty {S : QFHEScheme} (front prior V : ClassicalVerifier)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (P : Prover) (suffixCap boundary : ℕ)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate2_K lam C = p.side*p.side) (hSize : cvqcPrivate2_M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (cvqcPrivate2_K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cvqcPrivate2_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (profile : Fin T.card → Bool)
    (hEmpty : ¬ ∃ r : cvqcPrivate2_Roster lam C, protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile) :
    protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T f majority q word neg profile = fun _ _ _ _ _ _ _ _ _ => 0 := by
  funext bg full outside raw outTags unchecked tail s tags
  have hNo (r : cvqcPrivate2_Roster lam C) : protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r ≠ profile :=
    fun h => hEmpty ⟨r,h⟩
  simp only [protocolNativePristineRankedProfileRawReader,hNo,if_false,Finset.sum_const_zero,smul_zero]

private theorem cvqcPrivate2_mean_partition {A B Y : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid Y] [Module ℂ Y] (profile : A → B) (value : A → Y) :
    ((Fintype.card A : ℂ)⁻¹ • ∑ a : A, value a) =
      ∑ b : B, (Fintype.card A : ℂ)⁻¹ • ∑ a : A, if profile a = b then value a else 0 := by
  rw [← Finset.smul_sum,Finset.sum_comm (s := Finset.univ (α := B))]
  apply congrArg ((Fintype.card A : ℂ)⁻¹ • ·)
  exact Finset.sum_congr rfl fun a _ => by simp

/-- Partition the original exact-roster mean into the actual marked
mode profiles. Each term is the original raw physical reader on an
authenticated profile representative, and empty fibers contribute zero. -/
theorem protocolNativePristineRankedMarkedSector_profileReads
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate2_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate2_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : cvqcPrivate2_K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : cvqcPrivate2_M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (cvqcPrivate2_K lam C) (p i).defect
    let read (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    (Fintype.card (cvqcPrivate2_Roster lam C) : ℂ)⁻¹ •
        (∑ u : cvqcPrivate2_Roster lam C, protocolNativePristineRankedMarkedSector S b front prior V suffix offset family
          lam C P reference width u T f majority q word neg) =
      ∑ i : Fin T.card → Bool, nativeSourcePristineGraphRawFold P (p i) (N i) (cvqcPrivate2_K lam C) (cvqcPrivate2_M lam C) (hK i) (hSize i)
        (fun _ => default) reference (cvqcPrivate2_cutoff lam C : ℝ) T f (read i) := by
  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N read
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let profile := protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T
  let value (u : cvqcPrivate2_Roster lam C) :=
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width u T f majority q word neg
  refine (cvqcPrivate2_mean_partition profile value).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hReplay := protocolNativePristineRankedMarkedSector_rosterOnSharedRaw
    (prior := prior) (V := V) hFront lam C P reference width (tape i) (fun r => decide (profile r = i))
    T f majority q word neg (p i) rfl
  simp only [decide_eq_true_eq] at hReplay
  exact hReplay

/-- A finite sum of physical responses commutes with the common raw
source fold and uses exactly the original weight of each raw cell. -/
theorem nativeSourcePristineGraphRawFold_sum {S : QFHEScheme} {A Y : Type*} [Fintype A]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : A → NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) :
    (∑ a : A, nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (read a)) =
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          ∑ a : A, read a bg full outside raw outTags unchecked tail s tags) := by
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := A → Y) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags a => read a bg full outside raw outTags unchecked tail s tags
  let total : (A → Y) →ₗ[ℂ] Y := ∑ a : A, LinearMap.proj a
  let fold := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f data
  have hAt (a : A) :
      fold a = nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (read a) :=
    nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data (LinearMap.proj a)
  simp only [← hAt]
  have hSum := nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data total
  change total fold = _ at hSum
  simpa only [total,LinearMap.sum_apply,LinearMap.proj_apply,data] using hSum

/-- A paired physical frame expansion on the admitted original raw
cells transports to the complete source fold. -/
theorem nativeSourcePristineGraphRawFold_pairSum {S : QFHEScheme} {A B Y : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f)
    (pair : A → B → NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f)
    (hPair : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      read bg full outside raw outTags unchecked tail s tags =
        ∑ a : A, ∑ b : B, pair a b bg full outside raw outTags unchecked tail s tags) :
    nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read =
      ∑ a : A, ∑ b : B, nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (pair a b) := by
  let paired (u : A × B) := pair u.1 u.2
  rw [← Fintype.sum_prod_type (fun u : A × B =>
    nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (paired u))]
  rw [nativeSourcePristineGraphRawFold_sum P p N K m hK hSize cipher reference t T f paired]
  apply nativeSourcePristineGraphRawFold_congr P p N K m hK hSize cipher reference t T f
  intro bg full outside raw outTags unchecked tail s tags marks hs
  simp only [Fintype.sum_prod_type,paired]
  exact hPair bg full outside raw outTags unchecked tail s tags hs

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceFactors


set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 13800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

/-- The active clear ket of the original provider is the current
roster's own clear graph product, with the supplied exact spectator. -/
theorem protocolNativeGraphSourceCanonicalClear {R : Type*}
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (modes : List RSPComputationMode)
    (hModes : modes = (protocolPreparationFrontSetup source b lam C suffixCap plans).modes) (η : R → ℂ) :
    let ψ (u : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
      (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let E := mbqcOriginalRosterInputEquiv plans R
    (fun u : MBQCOriginalRosterBasis plans R 0 => ψ (E u).1 * η (E u).2) =
      mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η := by
  subst modes
  exact protocolPreparationFrontSetup_graphClear source b lam C suffixCap plans η

namespace NativeSourcePristineGraphRawCell

variable {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}

private abbrev cvqcPrivate3_Workspace := Qubits P.n × (RSPTagVertex p.side × Fin 8 → Bool)

/-- The copied source labels and original low raw operators at the
canonical graph cut, with the roster's actual baseline request. -/
def originalGraphHistory (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) :
    NativeSourceOrientationHistory S p.security p.depth P.n p.side (fun i => NativeSourceMarkedSideKrausIndex S p.security p.depth
      (nativeOriginalRetainedStep P cell.windows false i.val)) :=
  let data := cell.2.2
  let input := amplitudeDensity (zeroState P.n)
  let positive : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  {(cell.originalBase modes).orientationHistory (r := p.side) cell.2.1 (cell.originalBase_retained modes hModes)
    input positive false with copied := data.2.2.2.2.2.1}

/-- The unused pristine first replies in the canonical graph provider
are shared on the exact original square positions. -/
abbrev OriginalGraphUnused (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :=
  {j : Fin (p.side*p.side-m) // nativeSourceGraphPrefixAddresses hSize (.inr j) ∉ cell.marked} → Bool

/-- The unused reply word reattaches each exact marked first reply
from the same original raw cell, using the same retained clock. -/
def originalGraphUnusedWord (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (replies : cell.OriginalGraphUnused) : Qubits (p.side*p.side-m) :=
  let address := nativeSourceGraphPrefixAddresses hSize
  let missing := Finset.univ.filter (fun i : Fin (p.side*p.side-m) => address (.inr i) ∈ cell.marked)
  let order := nativeSourcePristineRetainedOrder cell.pick cell.2.1
  let answer (j : ↥missing) :=
    let i := order (address (.inr j.val))
    nativeSourceLowActiveKeptLabel (cell.defects i) ((cell.originalBase modes).raw i).2 0
  let free (j : {i : Fin (p.side*p.side-m) // i ∉ missing}) :=
    replies ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
  nativeSourceComputationMarkedAnswers missing answer free

/-- The majority supplies the marked flags, and the original copied
flags determine every pristine orientation. -/
def originalGraphOrientation (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (majority : Bool) (v : RSPTagVertex p.side) : Bool :=
  if v ∈ cell.marked then majority else cell.2.2.2.2.2.2.2.1 (rspTagVertexOrder p.side v)

/-- The canonical provider's supplied orientation has the same
flags as the original packed cell. -/
theorem originalGraphOrientation_eq_provider (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) :
    let history := cell.originalGraphHistory modes hModes
    (if majority then history.graphBankOrientation cell.marked true else history.orientation cell.marked) =
      cell.originalGraphOrientation majority := by
  intro history
  funext v
  cases majority <;> by_cases h : v ∈ cell.marked <;>
    simp only [h,originalGraphOrientation,NativeSourceOrientationHistory.graphBankOrientation,
      NativeSourceOrientationHistory.orientation,Bool.false_eq_true,if_true,if_false] <;> rfl

/-- The original raw marked first replies are independent of the
mode book installed in the request field. -/
theorem originalGraphUnusedWord_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (replies : cell.OriginalGraphUnused) :
    cell.originalGraphUnusedWord left replies = cell.originalGraphUnusedWord right replies := rfl

/-- The exact canonical provider's unused original register. -/
def originalGraphSpectator (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool)
    (replies : cell.OriginalGraphUnused) : Qubits (p.side*p.side-m) × cvqcPrivate3_Workspace (P := P) (p := p) → ℂ :=
  let X := cell.originalGraphHistory modes hModes
  let tags := cell.2.2.2.2.2.2.2.2
  let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags)
    (cell.originalGraphUnusedWord p.modes replies)
  let η := nativeSourceGraphSpectatorKet hSize cell.marked (cell.originalGraphOrientation majority)
    labels (zeroState P.n)
  if majority then star η else η

/-- Identify the complete spectator expression produced by the
original canonical provider with the same carried source reference. -/
theorem originalGraphSpectator_eq_provider (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) (replies : cell.OriginalGraphUnused) :
    let X := cell.originalGraphHistory modes hModes
    let tags := cell.2.2.2.2.2.2.2.2
    let orientation := if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked
    let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags)
      (cell.originalGraphUnusedWord modes replies)
    let η := nativeSourceGraphSpectatorKet hSize cell.marked orientation labels (zeroState P.n)
    (if majority then star η else η) = cell.originalGraphSpectator modes hModes majority replies := by
  intro X tags orientation labels η
  let build (s : RSPTagVertex p.side → Bool) (word : Qubits (p.side*p.side-m)) :=
    let label := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags) word
    let vector := nativeSourceGraphSpectatorKet hSize cell.marked s label (zeroState P.n)
    if majority then star vector else vector
  exact congrArg₂ build (cell.originalGraphOrientation_eq_provider modes hModes majority)
    (cell.originalGraphUnusedWord_modeBook modes p.modes replies)

/-- At the same unused first replies, two original mode books on the
same physical square supply exactly the same oriented spectator. -/
theorem originalGraphSpectator_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (hTail : left.drop m = right.drop m) (majority : Bool) (replies : cell.OriginalGraphUnused) :
    cell.originalGraphSpectator left hLeft majority replies = cell.originalGraphSpectator right hRight majority replies := by
  let word := cell.originalGraphUnusedWord p.modes replies
  let orient := cell.originalGraphOrientation majority
  have hExact := cell.originalBase_spectator left right hLeft hRight hTail word orient
  unfold originalGraphSpectator
  exact congrArg (fun η : Qubits (p.side*p.side-m) × cvqcPrivate3_Workspace (P := P) (p := p) → ℂ =>
    if majority then star η else η) hExact

/-- Every original unused first reply word carries a unit spectator. -/
theorem originalGraphSpectator_mass (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) (replies : cell.OriginalGraphUnused) :
    bornWeight (cell.originalGraphSpectator modes hModes majority replies) = 1 := by
  let X := cell.originalGraphHistory modes hModes
  let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked cell.2.2.2.2.2.2.2.2)
    (cell.originalGraphUnusedWord p.modes replies)
  exact nativeSourceGraphSpectatorKet_oriented_weight hSize cell.marked (cell.originalGraphOrientation majority)
    labels (zeroState P.n) (bornWeight_zeroState _) majority

/-- Each canonical provider's minority set is exactly the common
copied-orientation minority set, including the conjugated sector. -/
theorem originalGraphMinority_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) :
    nativeSourceMinoritySites p.side cell.marked (cell.originalGraphOrientation majority) =
      nativeSourceMinoritySites p.side cell.marked (nativeSourceCopiedOrientation cell.marked cell.2.2.2.2.2.2.2.1) := by
  let X := cell.originalGraphHistory modes hModes
  have hProvider := cell.originalGraphOrientation_eq_provider modes hModes majority
  calc
    _ = nativeSourceMinoritySites p.side cell.marked
        (if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked) :=
      congrArg (nativeSourceMinoritySites p.side cell.marked) hProvider.symm
    _ = _ := by
      cases majority
      · rfl
      · exact QSampVerif.HNTest.NativeMeasurement.NativeSourceOrientationHistory.graphBankOrientation_minoritySites X cell.marked true

/-- The original graph's ciphertext normalization uses the same
minority count as the cutoff of its shared raw source cell. -/
theorem originalGraphMinority_count (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K) (majority : Bool) :
    (nativeSourceMinoritySites p.side cell.marked (cell.originalGraphOrientation majority)).card = cell.minority :=
  (congrArg Finset.card (cell.originalGraphMinority_modeBook modes hModes majority)).trans
    (nativeSourceMinoritySites_card p.side cell.marked _)

/-- The provider's exact minority Pauli table uses the common ordered
source addresses, independently of its roster's mode book. -/
theorem originalGraphPauli_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) (hModes : modes.length = K)
    (majority : Bool) {t : ℕ} (q : Fin t → Fin 4) :
    let X := cell.originalGraphHistory modes hModes
    let M := nativeSourceMinoritySites p.side cell.marked
      (if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked)
    let shared := nativeSourceMinoritySites p.side cell.marked
      (nativeSourceCopiedOrientation cell.marked cell.2.2.2.2.2.2.2.1)
    ∀ (hM : M.card ≤ t) (hShared : shared.card ≤ t), M.card = shared.card ∧
      nativeSourcePauliReadoutWord M hM q = nativeSourcePauliReadoutWord shared hShared q := by
  intro X M shared hM hShared
  have hProvider := cell.originalGraphOrientation_eq_provider modes hModes majority
  have h := (congrArg (nativeSourceMinoritySites p.side cell.marked) hProvider).trans
    (cell.originalGraphMinority_modeBook modes hModes majority)
  exact ⟨congrArg Finset.card h,nativeSourcePauliReadoutWord_congr hM hShared q h⟩

/-- Both prior logs give the same Bell response operator and verdict
on each complete original reply at the majority's physical clock. -/
theorem originalGraphBell_modeBook (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (left right : List RSPComputationMode) (hLeft : left.length = K) (hRight : right.length = K)
    (majority : Bool) (cap : ℕ) :
    let r := p.side
    let tags := cell.2.2.2.2.2.2.2.2
    let L := ((cell.originalBase left).log left.length).withCheckedTags r cell.marked tags
    let R := ((cell.originalBase right).log right.length).withCheckedTags r cell.marked tags
    let graphProver : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let bell := graphProver.steps[2*N]?
    ∀ a : Outcome bell,
      responseKraus bell ((rspVerifierTagMessage r L).take cap) a =
        responseKraus bell ((rspVerifierTagMessage r R).take cap) a ∧
      rspTagReplyAccepted r L ((reply bell a).take cap) = rspTagReplyAccepted r R ((reply bell a).take cap) := by
  intro r tags L R graphProver bell a
  have h := cell.originalBase_checkedBell left right hLeft hRight
  have hCount (modes : List RSPComputationMode) (hModes : modes.length = K) :
      ((cell.originalBase modes).log modes.length).withCheckedTags r cell.marked tags =
        ((cell.originalBase modes).log (r*r)).withCheckedTags r cell.marked tags :=
    congrArg (fun n => ((cell.originalBase modes).log n).withCheckedTags r cell.marked tags) (hModes.trans hK)
  let answer := (reply bell a).take cap
  let message (log : RSPAttemptLog) := rspVerifierTagMessage r log
  let check (log : RSPAttemptLog) := rspTagReplyAccepted r log answer
  have hMsg : message L = message R := (congrArg message (hCount left hLeft)).trans
    (h.2.1.symm.trans (congrArg message (hCount right hRight)).symm)
  have hCheck : check L = check R := (congrArg check (hCount left hLeft)).trans
    ((h.2.2.2 answer).symm.trans (congrArg check (hCount right hRight)).symm)
  exact ⟨congrArg (fun msg => responseKraus bell (msg.take cap) a) hMsg,hCheck⟩

end NativeSourcePristineGraphRawCell

/-- Passing from the shared square to the exact original mode book
preserves the spectator and orientation, with only the chronological
index casts induced by the original mode and graph widths. -/
theorem nativeSourcePristineGraphRawCell_originalBook_graphFactors {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) (majority : Bool) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    HEq (actual.originalGraphSpectator modes rfl majority) (cell.originalGraphSpectator modes hModes majority) ∧
      actual.originalGraphOrientation majority = cell.originalGraphOrientation majority := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact ⟨HEq.rfl,rfl⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourReferenceChronology


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_Key (n : ℕ) := cvqcPrivate4_Word n × cvqcPrivate4_Word n
private abbrev cvqcPrivate4_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate4_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate4_Width (jobs : List PreparationTreeKind) (v : ℕ) := originalRosterWidth jobs v
private abbrev cvqcPrivate4_Pattern (jobs : List PreparationTreeKind) (v : ℕ) (j : cvqcPrivate4_FourJobs jobs) :=
  jobs[originalRosterJobIndex jobs j].distillationOrientation v

/-- The public Four raw replies and Pauli labels preserve the
ciphertext reference when all clear branch gates are discarded. -/
theorem originalRosterPublicPaths_framedReference
    {v d : ℕ} {jobs : List PreparationTreeKind} {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (past : Transcript)
    (css : ∀ j : cvqcPrivate4_FourJobs jobs, AddSubgroup (cvqcPrivate4_Word (cvqcPrivate4_Width jobs v j))) (s : cvqcPrivate4_FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (cvqcPrivate4_Width jobs v) (cvqcPrivate4_Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (cvqcPrivate4_Width jobs v) 0 × S) ℂ)
    (Ω : Matrix S S ℂ) :
    let width := cvqcPrivate4_Width jobs v
    let N := cvqcPrivate4_Cuts jobs d
    let Raw := Path P start N
    let Q := ∀ i : Fin N, cvqcPrivate4_Key (3*fourOriginalRosterWidth d width i.val)
    let path (r : Raw) := originalRosterReadPath P next start cap past r css
    let outer (r : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path r).step (path r).msg
      (path r).raw (path r).select G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    (∑ r : Raw, ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (outer r q)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  intro width N Raw Q path outer
  let step k := nativePacketProverStep P (start+k)
  let E := nativePacketProverPathArray P start N
  let Rows := ∀ i : Fin N, Qubits (step i.val).outW.length
  let select k (_ : Transcript) (r : Qubits (step k).outW.length) :=
    originalRosterReplyWord (fourOriginalRosterWidth d width k) ((List.ofFn r).take cap)
  let tableOuter (raw : Rows) (q : Q) :=
    let tr := nativePacketTranscriptFromRows step next past (fourOriginalRosterRawRow raw)
    (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
      (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
  have hOuter (a : Raw) (q : Q) : outer a q = tableOuter (E a) q := by
    let K (raw : ∀ k, Qubits (step k).outW.length) :=
      (fourOriginalRosterFramedHistory step (fun k => next (nativePacketTranscriptFromRows step next past raw k))
        raw (fun k => select k past) G F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    exact congrArg K (originalRosterReadPath_rawRows P next start cap past a css)
  let f (r : Rows) := ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (tableOuter r q)
  calc
    _ = ∑ a : Raw, f (E a) := Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun q _ => congrArg (refMass _) (hOuter a q)
    _ = ∑ r : Rows, f r := E.sum_comp f
    _ = _ := nativeFourOriginalRosterFramedRows_reference step next past select G F Ω N le_rfl

/-- The literal disclosure reply and the whole public Four chronology
keep the same budget on the unrestricted ciphertext reference. -/
theorem originalRosterDisclosure_framedReference
    {v d : ℕ} {jobs : List PreparationTreeKind} {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (disclosure : Str) (next : Transcript → Str) (cut cap : ℕ) (initial : Transcript)
    (css : ∀ j : cvqcPrivate4_FourJobs jobs, AddSubgroup (cvqcPrivate4_Word (cvqcPrivate4_Width jobs v j))) (s : cvqcPrivate4_FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (cvqcPrivate4_Width jobs v) (cvqcPrivate4_Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (cvqcPrivate4_Width jobs v) 0 × S) ℂ)
    (Ω : Matrix S S ℂ) :
    let width := cvqcPrivate4_Width jobs v
    let N := cvqcPrivate4_Cuts jobs d
    let D := Path P cut 1
    let Raw := Path P (cut+1) N
    let Q := ∀ i : Fin N, cvqcPrivate4_Key (3*fourOriginalRosterWidth d width i.val)
    let A (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a initial
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial
    let path (a : D) (r : Raw) := originalRosterReadPath P next (cut+1) cap (past a) r css
    let outer (a : D) (r : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path a r).step (path a r).msg
      (path a r).raw (path a r).select (A a*G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    (∑ a : D, ∑ r : Raw, ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (outer a r q)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) G := by
  intro width N D Raw Q A past path outer
  have hRow (a : D) : (∑ r : Raw, ∑ q : Q, refMass (liveReference (FourOriginalRosterWords d width N) Ω) (outer a r q)) =
      refMass (liveReference (FourOriginalRosterWords d width 0) Ω) (A a * G) :=
    originalRosterPublicPaths_framedReference P next (cut+1) cap (past a) css s F (A a*G) Ω
  rw [Finset.sum_congr rfl (fun a _ => hRow a)]
  exact adaptiveDisclosure_refMass P (fun _ => disclosure) cut initial _ G

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalFrameBudget


set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

private abbrev cvqcPrivate5_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate5_Profile (j : ℕ) := Fin j → Bool

private theorem cvqcPrivate5_rawReference_nonneg {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup) [NeZero p.side]
    (N K m : ℕ) (hK : K = p.side*p.side) (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (family : ↥T → SourceDefectFamily)
    (mass : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T family)
    (hMass : ∀ bg full outside raw outTags unchecked tail copied tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks copied) : ℝ) < t →
      0 ≤ mass bg full outside raw outTags unchecked tail copied tags) :
    0 ≤ nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T family mass := by
  have h := nativeSourcePristineGraphRawFold_cauchy P p N K m hK hSize cipher reference t T family mass mass
    (fun _ _ _ _ _ _ _ _ _ => 0) (fun bg full outside raw outTags unchecked tail copied tags hs => by
      have hp := hMass bg full outside raw outTags unchecked tail copied tags hs
      exact ⟨hp,hp,Real.sqrt_nonneg _⟩)
  exact h.1

/-- Apply the supported-frame estimate after accumulating the actual
original raw source cells. The local centered estimates can use the
whole original rank mean in each cell, and both original sign sectors
share each fixed frame's normalized source budget. -/
theorem protocolNativePristineGraphRaw_centered_markedProfiles {S : QFHEScheme} {O : Type*} [Fintype O]
    (P : Prover) {K m : ℕ} (T : Finset (Fin K)) (family : ↥T → SourceDefectFamily)
    (active : Finset (Fin T.card)) (e z e' z' : cvqcPrivate5_Profile T.card → ℕ)
    (F G : cvqcPrivate5_Profile T.card → Type*) [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    (hE : ∀ i, e i ≤ nativePhysicalProfileEquatorialCount active i)
    (hZ : ∀ i, z i ≤ nativePhysicalProfileComputationalCount active i)
    (hE' : ∀ i, e' i ≤ nativePhysicalProfileEquatorialCount active i)
    (hZ' : ∀ i, z' i ≤ nativePhysicalProfileComputationalCount active i)
    (hF : ∀ i, Fintype.card (F i) ≤ 2^(e i)) (hG : ∀ i, Fintype.card (G i) ≤ 2^(e' i))
    (p : cvqcPrivate5_Profile T.card → RSPPublicSetup) [∀ i, NeZero (p i).side]
    (hK : ∀ i, K = (p i).side*(p i).side) (hModes : ∀ i, (p i).modes.length = K)
    (hSize : ∀ i, m ≤ (p i).side*(p i).side)
    (reference : Question 9) (t : ℝ) (target : O → ℂ) (error : ℝ) (hError : 0 ≤ error) :
    let N (i : cvqcPrivate5_Profile T.card) := rspAttemptCount (p i).calibration K (p i).defect
    ∀ (cipher : ∀ i, Fin (N i) → RSPAttemptCipherCoins S (p i).security (p i).depth)
      (anchor : ∀ i, Fin (N i) → Fin 9),
    let readOutput (i : cvqcPrivate5_Profile T.card) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := O → ℂ) P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference T family
    let readMass (i : cvqcPrivate5_Profile T.card) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference T family
    let L (i : cvqcPrivate5_Profile T.card) := F i × cvqcPrivate5_Labels (e i) (z i)
    let R (i : cvqcPrivate5_Profile T.card) := G i × cvqcPrivate5_Labels (e' i) (z' i)
    let ref (i : cvqcPrivate5_Profile T.card) (right : Bool) :=
      nativeSourcePristineGraphReferenceReader P (p i) (N i) K m (hK i) (hSize i) (hModes i)
        (cipher i) reference (anchor i) T family right
    ∀ (output : Bool → (i : cvqcPrivate5_Profile T.card) → L i → R i → readOutput i)
      (left : Bool → (i : cvqcPrivate5_Profile T.card) → L i → readMass i)
      (right : Bool → (i : cvqcPrivate5_Profile T.card) → R i → readMass i),
    (∀ (arm : Bool) i setup,
      let marked := nativeSourceCastFamily (hModes i).symm T family
      nativeSourceCanonicalPristineMixedReferenceMass P (p i) (N i) ((hModes i).trans (hK i))
        setup (cipher i) reference (anchor i) marked.1 marked.2 arm ≤ 1) →
    (∀ i (f : F i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      (∑ ν : cvqcPrivate5_Labels (e i) (z i), ∑ neg : Bool, left neg i (f,ν) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i false bg full outside raw outTags unchecked tail s tags) →
    (∀ i (g : G i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      (∑ ω : cvqcPrivate5_Labels (e' i) (z' i), ∑ neg : Bool, right neg i (g,ω) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i true bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      0 ≤ left neg i a bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i b bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      0 ≤ right neg i b bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a b bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      acceptedL1 (centerAccepted target (output neg i a b bg full outside raw outTags unchecked tail s tags)) ≤ error *
        Real.sqrt (left neg i a bg full outside raw outTags unchecked tail s tags *
          right neg i b bg full outside raw outTags unchecked tail s tags)) →
    let fold (i : cvqcPrivate5_Profile T.card) (val : readOutput i) :=
      nativeSourcePristineGraphRawFold P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family val
    ∃ weight : Bool → ℝ, (∑ s : Bool, weight s) ≤ (68 : ℝ)^T.card ∧
      ∀ neg, acceptedL1 (centerAccepted target (∑ i : cvqcPrivate5_Profile T.card, ∑ a : L i, ∑ b : R i,
        fold i (output neg i a b))) ≤ error * weight neg := by
  intro N cipher anchor readOutput readMass L R ref output left right hNormalized hLeft hRight hPosL hPosR hCross fold
  let measure (i : cvqcPrivate5_Profile T.card) (mass : readMass i) :=
    nativeSourcePristineGraphRawReference P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family mass
  let ell (neg : Bool) (i : cvqcPrivate5_Profile T.card) (a : L i) (_ : Unit) := measure i (left neg i a)
  let rho (neg : Bool) (i : cvqcPrivate5_Profile T.card) (b : R i) (_ : Unit) := measure i (right neg i b)
  let value (neg : Bool) (i : cvqcPrivate5_Profile T.card) (a : L i) (b : R i) (_ : Unit) := fold i (output neg i a b)
  have hEll (neg : Bool) (i : cvqcPrivate5_Profile T.card) (a : L i) (_ : Unit) : 0 ≤ ell neg i a () :=
    cvqcPrivate5_rawReference_nonneg P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family (left neg i a) (hPosL neg i a)
  have hRho (neg : Bool) (i : cvqcPrivate5_Profile T.card) (b : R i) (_ : Unit) : 0 ≤ rho neg i b () :=
    cvqcPrivate5_rawReference_nonneg P (p i) (N i) K m (hK i) (hSize i) (cipher i) reference t T family (right neg i b) (hPosR neg i b)
  have hMassL (i : cvqcPrivate5_Profile T.card) (f : F i) :
      (∑ ν : cvqcPrivate5_Labels (e i) (z i), ∑ s : Bool, ∑ u : Unit, ell s i (f,ν) u) ≤ (2 : ℝ)^T.card := by
    have h := nativeSourcePristineGraphReference_chargedFrame_le P (p i) (N i) K m (hK i) (hSize i) (hModes i)
      (cipher i) reference (anchor i) t T family false (hNormalized false i)
      (fun s ν => left s i (f,ν)) (hLeft i f)
    simpa only [Fintype.sum_unique,ell,measure] using h
  have hMassR (i : cvqcPrivate5_Profile T.card) (g : G i) :
      (∑ ω : cvqcPrivate5_Labels (e' i) (z' i), ∑ s : Bool, ∑ u : Unit, rho s i (g,ω) u) ≤ (2 : ℝ)^T.card := by
    have h := nativeSourcePristineGraphReference_chargedFrame_le P (p i) (N i) K m (hK i) (hSize i) (hModes i)
      (cipher i) reference (anchor i) t T family true (hNormalized true i)
      (fun s ω => right s i (g,ω)) (hRight i g)
    simpa only [Fintype.sum_unique,rho,measure] using h
  have hValue (neg : Bool) (i : cvqcPrivate5_Profile T.card) (a : L i) (b : R i) (_ : Unit) :
      acceptedL1 (centerAccepted target (value neg i a b ())) ≤
        error * Real.sqrt (ell neg i a () * rho neg i b ()) := by
    have h := nativeSourcePristineGraphRawFold_centered_cauchy P (p i) (N i) K m (hK i) (hSize i) (cipher i)
      reference t T family target error hError (output neg i a b) (left neg i a) (right neg i b)
      (fun bg full outside raw outTags unchecked tail s tags hs =>
        ⟨hPosL neg i a bg full outside raw outTags unchecked tail s tags hs,
          hPosR neg i b bg full outside raw outTags unchecked tail s tags hs,
          hCross neg i a b bg full outside raw outTags unchecked tail s tags hs⟩)
    exact h.2.2
  have h := nativePhysicalCenteredMarkedFrameProfiles active e z e' z' F G (fun _ => Unit)
    hE hZ hE' hZ' hF hG target value ell rho hEll hRho hMassL hMassR error hError hValue
  refine ⟨fun neg => ∑ i : cvqcPrivate5_Profile T.card,
    (∑ a : L i, Real.sqrt (ell neg i a ())) * ∑ b : R i, Real.sqrt (rho neg i b ()),?_,?_⟩
  · simpa only [Fintype.sum_unique] using h.1
  · intro neg
    simpa only [Fintype.sum_unique,value] using h.2 neg

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileCentered


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 14800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

attribute [local irreducible] protocolNativePristineRankedMarkedSector protocolPreparationPublicSetup
  protocolPreparationGeometry protocolCoinPrecision protocolScale protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate6_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate6_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate6_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate6_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- One original profile contribution to the ranked marked sector,
with its own actual source configuration and the unchanged full roster
denominator at every admitted original raw source cell. -/
def protocolNativePristineRankedProfileReadout (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate6_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (i : Fin T.card → Bool) :
    Qubits width → ℂ :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : cvqcPrivate6_K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : cvqcPrivate6_M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (cvqcPrivate6_K lam C) (p i).defect
    let read (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    nativeSourcePristineGraphRawFold P (p i) (N i) (cvqcPrivate6_K lam C) (cvqcPrivate6_M lam C) (hK i) (hSize i)
      (fun _ => default) reference (cvqcPrivate6_cutoff lam C : ℝ) T f (read i)

/-- The original marked-sector mean equals the sum of the named
original profile contributions. -/
theorem protocolNativePristineRankedMarkedSector_profileReadout
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate6_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) :
    (Fintype.card (cvqcPrivate6_Roster lam C) : ℂ)⁻¹ •
      (∑ u : cvqcPrivate6_Roster lam C, protocolNativePristineRankedMarkedSector S b front prior V suffix offset family
        lam C P reference width u T f majority q word neg) =
    ∑ i : Fin T.card → Bool, protocolNativePristineRankedProfileReadout S b front prior V suffix offset family
      lam C P reference width T f majority q word neg i :=
  protocolNativePristineRankedMarkedSector_profileReads hFront lam C P reference width T f majority q word neg

/-- The physical estimate for the two original sign sectors after
combining the marked profiles, before summing the original source
defect families, majority choices and Pauli words. -/
def ProtocolNativePristineRankedLocalProfileEstimate (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate6_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  ∃ weight : Bool → ℝ, (∑ s : Bool, weight s) ≤ (68 : ℝ)^T.card ∧
    ∀ neg, acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (∑ i : Fin T.card → Bool, protocolNativePristineRankedProfileReadout S b front prior V suffix offset family
        lam C P reference width T f majority q word neg i)) ≤ error * weight neg

/-- Each physical local profile estimate supplies the weights for the
same original ranked marked sectors and their exact signed amplitude. -/
theorem protocolNativePristineRankAmplitude_centered_of_localProfileEstimates
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (target : Qubits width → ℝ) (J M' distance : ℕ) (h : ℝ) :
    let x := commonInput lam C
    let d := 8*protocolScale lam C.encode.length
    let error := 4*(16 : ℝ)^d*nativeFactorizableError J M' distance h
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (∀ (T : Finset (Fin (cvqcPrivate6_K lam C))), T.card < d → ∀ f majority q word,
      ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family
        lam C P reference width T f majority q word target error) →
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(cvqcPrivate6_cutoff lam C+1)*∑ j ∈ Finset.range d, ((cvqcPrivate6_K lam C).choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M' distance h := by
  intro x d error hTime hClock hPrior hLocal Z
  let weight (T : Finset (Fin (cvqcPrivate6_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
      (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) : Bool → ℝ :=
    if hT : T.card < d then (hLocal T hT f majority q word).choose else 0
  have hWeight (T : Finset (Fin (cvqcPrivate6_K lam C))) (hT : T.card < d) (f : ↥T → SourceDefectFamily)
      (majority : Bool) (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) :
      (∑ sign : Bool, weight T f majority q word sign) ≤ (100 : ℝ)^T.card := by
    simp only [weight,dif_pos hT]
    exact ((hLocal T hT f majority q word).choose_spec.1).trans
      (pow_le_pow_left₀ (by norm_num : 0 ≤ (68 : ℝ)) (by norm_num : (68 : ℝ) ≤ 100) _)
  have hSector (T : Finset (Fin (cvqcPrivate6_K lam C))) (hT : T.card < d) (f : ↥T → SourceDefectFamily)
      (majority : Bool) (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) :
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) ((Fintype.card (cvqcPrivate6_Roster lam C) : ℂ)⁻¹ •
        ∑ u : cvqcPrivate6_Roster lam C, protocolNativePristineRankedMarkedSector S b front prior V suffix offset family
          lam C P reference width u T f majority q word neg)) ≤ error * weight T f majority q word neg := by
    rw [protocolNativePristineRankedMarkedSector_profileReadout hFront lam C P reference width T f majority q word neg]
    simp only [weight,dif_pos hT]
    exact (hLocal T hT f majority q word).choose_spec.2 neg
  exact protocolNativePristineRankAmplitude_centered_of_rankedMarkedSectors hFront hSuffix hCap hAcceptFront hNext
    lam C P reference width target J M' distance h hTime hClock hPrior weight hWeight hSector

/-- The original compiled target readout is centered once the local
graph and forest estimates hold on its literal marked profile readers. -/
theorem protocolNativePristineCenteredAt_of_localProfileEstimates
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let d := 8*μ
    let compiled := compiledTargetCircuit lam C
    let err := 4*(16 : ℝ)^d*nativeFactorizableError (protocolPreparationJobs lam C).length
      (protocolNativeCheckedBitCap lam C) (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (∀ (T : Finset (Fin (cvqcPrivate6_K lam C))), T.card < d → ∀ f majority q word,
      ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family
        lam C P reference compiled.outW.length T f majority q word compiled.outputDist err) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by
  intro x μ d compiled err hTime hClock hPrior hLocal
  have hAmplitude := protocolNativePristineRankAmplitude_centered_of_localProfileEstimates hFront hSuffix hCap
    hAcceptFront hNext lam C P reference compiled.outW.length compiled.outputDist (protocolPreparationJobs lam C).length
    (protocolNativeCheckedBitCap lam C) (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) hTime hClock hPrior hLocal
  exact protocolNativePristineCenteredAt_of_rankAmplitude_re hFront hSuffix hDecoded lam C P reference hTime hClock
    (hAcceptFront lam C) hPrior hAmplitude

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedPair


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open NativeLabel.MarkedSourcePrepass
open Distillation CCZInjection MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate7_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate7_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate7_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate7_Workspace (P : Prover) (r : ℕ) := Qubits P.n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate7_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev cvqcPrivate7_Source (P : Prover) (r : ℕ) (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev cvqcPrivate7_ActualSide (P : Prover) (r : ℕ) (p : List MBQCCopyPlan) (S : Type*) :=
  MBQCOriginalRosterCoherentSide P.n p (cvqcPrivate7_Ref r (mbqcPlanVertices p) S) 0

/-- The literal canonical source Fourier arm, including that roster's
Bell response, minority normalization, clear source product and
actual marked-key guard. -/
def originalGraphCanonicalRecordedSide {S : Type*} [Fintype S] {P : Prover} {r : ℕ} [NeZero r]
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : cvqcPrivate7_Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (η : cvqcPrivate7_Ref r (mbqcPlanVertices plans) S → ℂ)
    (K : OriginalGraphSourceLabels plans fit marks equatorial → cvqcPrivate7_Source P r S)
    (allow : OriginalGraphSourceLabels plans fit marks equatorial → Prop)
    (ν : OriginalGraphSourceLabels plans fit marks equatorial) : cvqcPrivate7_ActualSide P r plans S :=
  let Book := protocolPreparationFrontSetup source b lam C suffixCap plans
  let E := mbqcOriginalRosterInputEquiv plans (cvqcPrivate7_Ref r (mbqcPlanVertices plans) S)
  let ψ (bits : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
    (computationSiteLabel ((Book.modes.getD j.val .computational).axis 0) false).unpadded (bits j)
  let clear (z : MBQCOriginalRosterBasis plans (cvqcPrivate7_Ref r (mbqcPlanVertices plans) S) 0) := ψ (E z).1 * η (E z).2
  let left a := if allow a then H * protocolNativeGraphSourceEntryCipher plans fit conjugate pauli count bound (K a) else 0
  mbqcOriginalRosterSourceFourierSide
    (mbqcOriginalGraphMarkedEmbedding plans (originalGraphSourceEquator plans fit marks equatorial))
    (mbqcOriginalGraphMarkedEmbedding plans (originalGraphSourceComp plans fit marks equatorial)) left clear ν

/-- The common spectator chart produces the literal canonical arm
on its original roster after the one exact graph width cast. -/
theorem originalGraphSourceCommonSide_recorded_width {S : Type*} [Fintype S] {P : Prover} {r m : ℕ} [NeZero r]
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : cvqcPrivate7_Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : cvqcPrivate7_Ref r m S → ℂ)
    (K : OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial → cvqcPrivate7_Source P r S)
    (allow : OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial → Prop)
    (ν : OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial) :
    let castRef := Equiv.cast (congrArg (fun k => cvqcPrivate7_Ref r k S) hm)
    cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n plans (cvqcPrivate7_Ref r k S) 0) hm)
      (originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η
        (fun a => if allow a then K a else 0) ν) =
      originalGraphCanonicalRecordedSide source b lam C suffixCap plans (hm ▸ fit) marks equatorial H conjugate pauli
        count bound (η ∘ castRef.symm) K allow ν := by
  intro castRef
  subst m
  exact originalGraphSourceCommonSide_recorded source b lam C suffixCap plans fit marks equatorial H conjugate pauli count bound
    η K allow ν

private theorem cvqcPrivate7_originalGraphRecordedObserver_commonWidth {A O S : Type*}
    [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {r m stop : ℕ} [NeZero r]
    {P : Prover} {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {plans : List MBQCCopyPlan} (hm : m = mbqcPlanVertices plans)
    {columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns} {witness : cvqcPrivate7_Seed plans → Str × Transcript}
    {log : RSPAttemptLog} {selected : A ↪ cvqcPrivate7_Rows plans}
    {read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
      (A → ZMod 2 × ZMod 2) → cvqcPrivate7_Den P →ₗ[ℂ] (O → ℂ)}
    (hRead : protocolNativeGraphOriginalRecordedObserverSupported (Ref := cvqcPrivate7_Ref r (mbqcPlanVertices plans) S)
      front prior V P lam C stop r decode plans columns witness log selected read) :
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := cvqcPrivate7_Ref r m S)
      front prior V P lam C stop r decode plans columns witness log selected read := by
  subst m
  exact hRead

namespace NativeSourcePristineGraphRawCell

variable {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ}
    {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}

/-- The checked log at the exact original Bell clock. -/
def originalGraphPriorLog (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (modes : List RSPComputationMode) : RSPAttemptLog :=
  ((cell.originalBase modes).log modes.length).withCheckedTags p.side cell.marked cell.2.2.2.2.2.2.2.2

/-- The common words for the original minority orientations and hence
for the physical input Pauli operators before the first graph cut. -/
def originalGraphMinority (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    Finset (RSPTagVertex p.side) :=
  nativeSourceMinoritySites p.side cell.marked (nativeSourceCopiedOrientation cell.marked cell.2.2.2.2.2.2.2.1)

theorem originalGraphMinority_card (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    cell.originalGraphMinority.card = cell.minority :=
  nativeSourceMinoritySites_card p.side cell.marked _

end NativeSourcePristineGraphRawCell

/-- Extend the two actual canonical source arms on an original
physical graph record. The private roster's original clear product,
checked Bell reply and coherent minority source factors are fixed by
the packed source cell. Only agreement of the guarded coefficients
needs to be supplied when the private roster is active. -/
theorem originalRankedGraphSourcePackedPair_valid {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {fit : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    {A O : Type*} [Fintype O] [DecidableEq O] {front prior V : ClassicalVerifier} {decode : Str → Option O}
    (raw : NativeSourcePristineGraphRawCell P p N K m hK fit cipher reference T f)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    {plans₁ plans₂ : List MBQCCopyPlan} (geometry : plans₁.map MBQCCopyPlan.dimensions = plans₂.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices plans₁) (hq : m = mbqcPlanVertices plans₂)
    (majority : Bool) {t : ℕ} (pauliBits : Fin t → Fin 4) (hSmall : raw.minority ≤ t)
    (unused : raw.OriginalGraphUnused) (equatorial : Fin (p.side*p.side) → Prop) :
    let r := p.side
    let input := commonInput lam C
    let stop := 2*N
    let prover : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let bell := prover.steps[stop]?
    let Sref := cvqcPrivate7_Workspace P r
    let common := cvqcPrivate7_Ref r m Sref
    let marks := raw.marked.map (rspTagVertexOrder r).toEmbedding
    let modes₁ := (protocolPreparationFrontSetup source b lam C suffixCap plans₁).modes
    let modes₂ := (protocolPreparationFrontSetup source b lam C suffixCap plans₂).modes
    ∀ (hModes₁ : modes₁.length = K) (hModes₂ : modes₂.length = K) (_hTail : modes₁.drop m = modes₂.drop m)
      (master : MBQCOriginalRankedGraphRecord prover plans₁ common (front.msgBound input) (stop+1))
      (a : Outcome bell),
    let Labels₁ := OriginalGraphSourceLabels plans₁ (hp ▸ fit) marks equatorial
    let Labels₂ := OriginalGraphSourceLabels plans₂ (hq ▸ fit) marks equatorial
    ∀ (K₁ K₂ : Labels₁ → cvqcPrivate7_Source P r Sref) (L₁ L₂ : Labels₂ → cvqcPrivate7_Source P r Sref)
      (guard₁ guard₂ : Labels₁ → Prop) (allow₁ allow₂ : Labels₂ → Prop)
      (ν ω : Labels₁)
      (columns : ∀ i : Fin plans₂.length, 0 < plans₂[i].shape.columns) (selected : A ↪ cvqcPrivate7_Rows plans₂)
      (active : Bool) (witness : cvqcPrivate7_Seed plans₂ → Str × Transcript)
      (read : Outcome bell → Path prover (stop+1) (mbqcPlanEdgeRounds plans₂) →
        Path prover (stop+1+mbqcPlanEdgeRounds plans₂) (mbqcOriginalTerminalSizes plans₂).sum →
          (A → ZMod 2 × ZMod 2) → cvqcPrivate7_Den P →ₗ[ℂ] (O → ℂ)),
    let log₁ := raw.originalGraphPriorLog modes₁
    let log₂ := raw.originalGraphPriorLog modes₂
    let H₁ := responseKraus bell ((rspVerifierTagMessage r log₁).take (V.msgBound input)) a
    let H₂ := responseKraus bell ((rspVerifierTagMessage r log₂).take (V.msgBound input)) a
    let η₁ := raw.originalGraphSpectator modes₁ hModes₁ majority unused
    let η₂ := raw.originalGraphSpectator modes₂ hModes₂ majority unused
    let pauli := nativeSourcePauliReadoutWord raw.originalGraphMinority (raw.originalGraphMinority_card.trans_le hSmall) pauliBits
    let rightHistory := raw.originalGraphHistory modes₂ hModes₂
    let rightMinor := nativeSourceMinoritySites r raw.marked
      (if majority then rightHistory.graphBankOrientation raw.marked true else rightHistory.orientation raw.marked)
    let rightSmall : rightMinor.card ≤ t := by
      have h := (congrArg (nativeSourceMinoritySites r raw.marked)
        (raw.originalGraphOrientation_eq_provider modes₂ hModes₂ majority)).trans
        (raw.originalGraphMinority_modeBook modes₂ hModes₂ majority)
      exact ((congrArg Finset.card h).trans raw.originalGraphMinority_card).trans_le hSmall
    let rightPauli := nativeSourcePauliReadoutWord rightMinor rightSmall pauliBits
    let K₁' (ν : Labels₁) := if guard₁ ν then K₁ ν else 0
    let K₂' (ν : Labels₁) := if guard₂ ν then K₂ ν else 0
    let L₁' (ν : Labels₂) := if allow₁ ν then L₁ ν else 0
    let L₂' (ν : Labels₂) := if allow₂ ν then L₂ ν else 0
    let PKey := originalGraphSourceWord plans₁ (hp ▸ fit) marks equatorial
    let QKey (key : Fin (mbqcPlanVertices plans₁) → Key) := originalGraphSourceWord plans₂ (hq ▸ fit) marks equatorial
      (key ∘ (finCongr (congrArg mbqcVertexCount geometry)).symm)
    (active = true → protocolNativeGraphOriginalRecordedObserverSupported (Ref := cvqcPrivate7_Ref r (mbqcPlanVertices plans₂) Sref)
      front prior V prover lam C stop r decode plans₂ columns witness log₂ selected read) →
    (active = true → ∀ key, K₁' (PKey key) = L₁' (QKey key) ∧ K₂' (PKey key) = L₂' (QKey key)) →
    ∃ (gL gR : Labels₂ → cvqcPrivate7_Source P r Sref) (EL ER : Labels₁ ≃ Labels₂),
      (active = true → gL = L₁' ∧ gR = L₂') ∧
      (∀ key, QKey key = EL (PKey key) ∧ QKey key = ER (PKey key)) ∧
      let src (plans : List MBQCCopyPlan) (h : m = mbqcPlanVertices plans) :=
        originalGraphSourceCommonSide plans h fit marks equatorial H₁ majority pauli raw.minority t η₁
      let left := src plans₁ hp K₁' ν
      let right := src plans₁ hp K₂' ω
      let l := src plans₂ hq gL (EL ν)
      let rSide := src plans₂ hq gR (ER ω)
      let observe (path : master.LiteralPhysicalPath) := let moved := master.literalPhysicalPathEquiv geometry path
        read a moved.1 moved.2.2
      let branch : OriginalRankedGraphPairCell master A O plans₂ := ⟨geometry,l,rSide,selected,columns,active,observe⟩
      let castSide := cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n plans₂ (cvqcPrivate7_Ref r k Sref) 0) hq)
      let castRef := Equiv.cast (congrArg (fun k => cvqcPrivate7_Ref r k Sref) hq)
      let canonical := originalGraphCanonicalRecordedSide source b lam C suffixCap plans₂ (hq ▸ fit)
        marks equatorial H₂ majority rightPauli rightMinor.card t (η₂ ∘ castRef.symm)
      bornWeight η₁ = 1 ∧
      (rspTagReplyAccepted r log₁ ((reply bell a).take (V.msgBound input)) =
        rspTagReplyAccepted r log₂ ((reply bell a).take (V.msgBound input))) ∧
      (∀ path, ProtocolNativeSelectedGraphObserver front prior V prover lam C decode (branch.guardedObserver path)) ∧
      (∀ frame, (branch.arm false frame).Valid front prior V lam C decode marks η₁ left ∧
        (branch.arm true frame).Valid front prior V lam C decode marks η₁ right) ∧
      left.cipher = l.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geometry common 0) ∧
      right.cipher = rSide.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geometry common 0) ∧
      mbqcOriginalRosterGeometryCharacters geometry 0 left.charge = l.charge ∧
      mbqcOriginalRosterGeometryCharacters geometry 0 right.charge = rSide.charge ∧
      (active = true →
        castSide l = canonical L₁ allow₁ (EL ν) ∧ castSide rSide = canonical L₂ allow₂ (ER ω)) := by
  intro r input stop prover bell Sref common marks modes₁ modes₂ hModes₁ hModes₂ hTail master a Labels₁ Labels₂
    K₁ K₂ L₁ L₂ guard₁ guard₂ allow₁ allow₂ ν ω columns selected active witness read log₁ log₂ H₁ H₂ η₁ η₂ pauli
    rightHistory rightMinor rightSmall rightPauli K₁' K₂' L₁' L₂' PKey QKey hObserve hCoefficients
  have hRefObserve (ha : active = true) : protocolNativeGraphOriginalRecordedObserverSupported (Ref := common)
      front prior V prover lam C stop r decode plans₂ columns witness log₂ selected read :=
    cvqcPrivate7_originalGraphRecordedObserver_commonWidth hq (hObserve ha)
  have hPair := originalRankedGraphSourcePair_valid (P := prover) (front := front) (prior := prior) (Vfy := V) (decode := decode)
    master geometry hp hq fit marks equatorial H₁ majority pauli raw.minority t η₁ K₁' K₂' L₁' L₂' ν ω
    columns selected active log₂ witness a read hRefObserve
  obtain ⟨gL,gR,EL,ER,hActive,hKey,hPair⟩ := hPair hCoefficients
  refine ⟨gL,gR,EL,ER,hActive,hKey,?_⟩
  intro src left right l rSide observe branch castSide castRef canonical
  have hBell := raw.originalGraphBell_modeBook modes₁ modes₂ hModes₁ hModes₂ majority (V.msgBound input) a
  have hKet : η₁ = η₂ := raw.originalGraphSpectator_modeBook modes₁ modes₂ hModes₁ hModes₂ hTail majority unused
  have hPauli := raw.originalGraphPauli_modeBook modes₂ hModes₂ majority pauliBits rightSmall
    (raw.originalGraphMinority_card.trans_le hSmall)
  have hCount : raw.minority = rightMinor.card := raw.originalGraphMinority_card.symm.trans hPauli.1.symm
  have hWord : pauli = rightPauli := hPauli.2.symm
  have hResponse : H₁ = H₂ := hBell.1
  refine ⟨raw.originalGraphSpectator_mass modes₁ hModes₁ majority unused,hBell.2,hPair.1,hPair.2.1,
    hPair.2.2.1,hPair.2.2.2.1,hPair.2.2.2.2.1,hPair.2.2.2.2.2,?_⟩
  have attach (L : Labels₂ → cvqcPrivate7_Source P r Sref) (allow : Labels₂ → Prop) (ν : Labels₂) :
      castSide (src plans₂ hq (fun z => if allow z then L z else 0) ν) = canonical L allow ν := by
    let build (H : cvqcPrivate7_Den P) (pauli : RSPTagVertex r → Fin 4) (count : ℕ) (η : common → ℂ) :=
      originalGraphCanonicalRecordedSide source b lam C suffixCap plans₂ (hq ▸ fit) marks equatorial H majority pauli
        count t (η ∘ castRef.symm) L allow ν
    have hRecorded : castSide (src plans₂ hq (fun z => if allow z then L z else 0) ν) = build H₁ pauli raw.minority η₁ :=
      originalGraphSourceCommonSide_recorded_width source b lam C suffixCap plans₂ hq fit marks equatorial H₁ majority
        pauli raw.minority t η₁ L allow ν
    have hChange : build H₁ pauli raw.minority η₁ = build H₂ rightPauli rightMinor.card η₂ := by
      rw [hResponse,hWord,hCount,hKet]
    exact hRecorded.trans hChange
  intro ha
  have hLeft := congrArg (fun F => castSide (src plans₂ hq F (EL ν))) (hActive ha).1
  have hRight := congrArg (fun F => castSide (src plans₂ hq F (ER ω))) (hActive ha).2
  exact ⟨hLeft.trans (attach L₁ allow₁ (EL ν)),hRight.trans (attach L₂ allow₂ (ER ω))⟩

/-- Install the private roster's two literal canonical source arms
at its exact original recorded path. The same observer evaluates the
paired cell and the resulting physical Fourier row. -/
theorem OriginalRankedGraphPairCell.output_canonicalWidth {A O S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S] {r m : ℕ} [NeZero r]
    {P : Prover} {p q : List MBQCCopyPlan} {cap start : ℕ}
    {master : MBQCOriginalRankedGraphRecord P p (cvqcPrivate7_Ref r m S) cap start}
    (C : OriginalRankedGraphPairCell master A O q) (ha : C.active = true) (hm : m = mbqcPlanVertices q)
    (L R : cvqcPrivate7_ActualSide P r q S)
    (hL : cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (cvqcPrivate7_Ref r k S) 0) hm) C.left = L)
    (hR : cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (cvqcPrivate7_Ref r k S) 0) hm) C.right = R)
    (leftFrame rightFrame : ℕ → Bool) (aux : Matrix (cvqcPrivate7_Ref r (mbqcPlanVertices q) S) (cvqcPrivate7_Ref r (mbqcPlanVertices q) S) ℂ)
    (path : master.LiteralPhysicalPath) :
    let placed := (MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := cvqcPrivate7_Ref r m S) (cap := cap)
      path.1 path.2.2 master.angles master.correction (fun _ => false) path.2.1).transport C.geometry
    let literal := cast (congrArg (fun k => MBQCOriginalRankedGraphRecord P q (cvqcPrivate7_Ref r k S) cap start) hm) placed
    let commonAux := cast (congrArg (fun k => Matrix (cvqcPrivate7_Ref r k S) (cvqcPrivate7_Ref r k S) ℂ) hm.symm) aux
    C.output leftFrame rightFrame commonAux path = literal.selectedPairedOutput C.columns L R
      (MBQCOriginalCopyChoices.ofFunction leftFrame 0 literal.count)
      (MBQCOriginalCopyChoices.ofFunction rightFrame 0 literal.count) C.selected aux (C.observe path) := by
  intro placed literal commonAux
  subst m
  let value (u v : cvqcPrivate7_ActualSide P r q S) := literal.selectedPairedOutput C.columns u v
    (MBQCOriginalCopyChoices.ofFunction leftFrame 0 literal.count)
    (MBQCOriginalCopyChoices.ofFunction rightFrame 0 literal.count) C.selected aux (C.observe path)
  have hRow : C.output leftFrame rightFrame commonAux path = value C.left C.right :=
    C.output_ofLiteralPath ha leftFrame rightFrame aux path
  exact hRow.trans (congrArg₂ value hL hR)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourDecorationBudget


set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Key (n : ℕ) := cvqcPrivate8_Word n × cvqcPrivate8_Word n
private abbrev cvqcPrivate8_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate8_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate8_Width (jobs : List PreparationTreeKind) (v : ℕ) := originalRosterWidth jobs v
private abbrev cvqcPrivate8_Pattern (jobs : List PreparationTreeKind) (v : ℕ) (j : cvqcPrivate8_FourJobs jobs) :=
  jobs[originalRosterJobIndex jobs j].distillationOrientation v
private abbrev cvqcPrivate8_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate8_CCZ (v d : ℕ) (jobs : List PreparationTreeKind) := OriginalRosterCCZRows v d jobs → Bool
private abbrev cvqcPrivate8_FourWords (v d : ℕ) (jobs : List PreparationTreeKind) :=
  FourOriginalRosterWords d (cvqcPrivate8_Width jobs v) (cvqcPrivate8_Cuts jobs d)

/-- The decoration budget of a single Four row is its uniform live
Four and CCZ reference with the original spectator attached. -/
theorem originalRosterCommonDecoration_refMass
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (cap start count : ℕ) (η : S → ℂ)
    (G : Matrix (Qubits P.n) (cvqcPrivate8_FourWords v d jobs × (cvqcPrivate8_CCZ v d jobs × S)) ℂ) :
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    let decorated (a : Path P start count) :=
      (adaptivePathKraus P (R.originalRosterPublicDecorationNext cap) start count a [] *
        R.originalRosterAfterFourCCZOuter η G).submatrix id R.originalRosterAfterFourCCZDecoration
    (∑ a : Path P start count, refMass Ω (decorated a)) =
      refMass (liveReference (cvqcPrivate8_FourWords v d jobs) (liveReference (cvqcPrivate8_CCZ v d jobs) (amplitudeDensity η))) G := by
  intro L Ω decorated
  let A := OriginalRosterAfterFourCCZWords v d jobs
  let E := Equiv.prodAssoc (cvqcPrivate8_FourWords v d jobs) (cvqcPrivate8_CCZ v d jobs) S
  let Λ := liveReference (cvqcPrivate8_FourWords v d jobs) (liveReference (cvqcPrivate8_CCZ v d jobs) (amplitudeDensity η))
  have hRef : Λ.submatrix E E = liveReference A (amplitudeDensity η) :=
    mbqcLiveReference_regroup (Equiv.refl A) (amplitudeDensity η)
  calc
    _ = refMass Ω (R.originalRosterAfterFourCCZOuter η G) :=
      (originalGraphFour_decoratedOuter_common R R rfl P cap start count η G).2
    _ = refMass (liveReference A (amplitudeDensity η)) (G.submatrix id E) :=
      R.originalRosterAfterFourCCZOuter_refMass η G
    _ = _ := by
      rw [← hRef,refMass_reindex_columns,Matrix.submatrix_submatrix]
      have hId : E ∘ E.symm = id := funext E.apply_symm_apply
      rw [hId,Matrix.submatrix_id_id]

/-- The physical references at every original decoration reply add to
the selected input reference. Each visible Four row may use its own
authentic replay of the common decoration chart. -/
theorem originalRosterDisclosure_decorationBudget
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes : List Str}
    {S : Type*} [Fintype S] [DecidableEq S] (P : Prover)
    (disclosure : Str) (next : Transcript → Str) (cut readCap decoCap deco count : ℕ) (initial : Transcript)
    (css : ∀ j : cvqcPrivate8_FourJobs jobs, AddSubgroup (cvqcPrivate8_Word (cvqcPrivate8_Width jobs v j))) (s : cvqcPrivate8_FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (cvqcPrivate8_Width jobs v) (cvqcPrivate8_Pattern jobs v) css s 0)
    (η : S → ℂ) (G : Matrix (Qubits P.n) ((cvqcPrivate8_Rows v d jobs → Bool) × S) ℂ) :
    let N := cvqcPrivate8_Cuts jobs d
    let D := Path P cut 1
    let Raw := Path P (cut+1) N
    let Q := ∀ i : Fin N, cvqcPrivate8_Key (3*fourOriginalRosterWidth d (cvqcPrivate8_Width jobs v) i.val)
    ∀ (keys : D → Raw → Q → List Str)
      (R : ∀ a r q, FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes (keys a r q)),
    let E := originalRosterSelectedGraphSplit v d jobs S
    let A (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a initial
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial
    let path (a : D) (r : Raw) := originalRosterReadPath P next (cut+1) readCap (past a) r css
    let outer (a : D) (r : Raw) (q : Q) := (fourOriginalRosterFramedHistory (path a r).step (path a r).msg
      (path a r).raw (path a r).select (A a * G.submatrix id E.symm) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    let Ω (a : D) (r : Raw) (q : Q) :=
      let L := (R a r q).originalRosterAfterFourCCZPlacement
      L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    let decorated (a : D) (r : Raw) (q : Q) (t : Path P deco count) :=
      (adaptivePathKraus P ((R a r q).originalRosterPublicDecorationNext decoCap) deco count t [] *
        (R a r q).originalRosterAfterFourCCZOuter η (outer a r q)).submatrix id
          (R a r q).originalRosterAfterFourCCZDecoration
    (∑ a : D, ∑ r : Raw, ∑ q : Q, ∑ t : Path P deco count, refMass (Ω a r q) (decorated a r q t)) =
      graphEffectiveCipherMass (G * ciphertextAuxAttach (cvqcPrivate8_Rows v d jobs → Bool) η) := by
  intro N D Raw Q keys R E A past path outer Ω decorated
  let Λ := liveReference (cvqcPrivate8_CCZ v d jobs) (amplitudeDensity η)
  calc
    _ = ∑ a : D, ∑ r : Raw, ∑ q : Q,
          refMass (liveReference (cvqcPrivate8_FourWords v d jobs) Λ) (outer a r q) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      exact (R a r q).originalRosterCommonDecoration_refMass P decoCap deco count η (outer a r q)
    _ = refMass (liveReference (FourOriginalRosterWords d (cvqcPrivate8_Width jobs v) 0) Λ) (G.submatrix id E.symm) :=
      originalRosterDisclosure_framedReference P disclosure next cut readCap initial css s F
        (G.submatrix id E.symm) Λ
    _ = refMass (liveReference (cvqcPrivate8_Rows v d jobs → Bool) (amplitudeDensity η)) G :=
      originalRosterSelectedGraphSplit_refMass (amplitudeDensity η) G
    _ = _ := (graphEffectiveCipherMass_attach G η).symm

private theorem cvqcPrivate8_originalRosterUnitSpectator_attach_smul {A O : Type*} [Fintype A] [DecidableEq A]
    (G : Matrix O A ℂ) (η : Unit → ℂ) :
    G.submatrix id (Prod.fst : A × Unit → A) * ciphertextAuxAttach A η = η () • G := by
  ext o a
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,ciphertextAuxAttach,Matrix.of_apply,
    Fintype.sum_prod_type,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ h
    simp [h]
  · simp

/-- A scalar from discarded clear coordinates scales the physical
ciphertext budget by its squared modulus. -/
theorem originalRosterUnitSpectator_mass {A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    (G : Matrix O A ℂ) (η : Unit → ℂ) :
    graphEffectiveCipherMass
      (G.submatrix id (Prod.fst : A × Unit → A) * ciphertextAuxAttach A η) =
      ‖η ()‖ ^ 2 * graphEffectiveCipherMass G := by
  rw [cvqcPrivate8_originalRosterUnitSpectator_attach_smul]
  simp only [graphEffectiveCipherMass,ciphertextCoefficients,bornWeight,Matrix.smul_apply,
    smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
  ring

/-- The unit spectator changes no entry or reference normalization
when the discarded ciphertext has already been fixed. -/
theorem originalRosterUnitSpectator_attach {A O : Type*} [Fintype A] [DecidableEq A]
    (G : Matrix O A ℂ) :
    G.submatrix id (Prod.fst : A × Unit → A) * ciphertextAuxAttach A (fun _ : Unit => (1 : ℂ)) = G := by
  rw [cvqcPrivate8_originalRosterUnitSpectator_attach_smul,one_smul]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalProfileEstimate


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 14800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate9_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate9_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate9_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)
private abbrev cvqcPrivate9_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- The supported physical Fourier frames of one original mode profile. -/
abbrev originalGraphProfileFrames {k : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ k)
    (T : Finset (Fin k)) (i : Fin T.card → Bool) :=
  let E := mbqcOriginalGraphMarkedEmbedding plans
    (originalGraphSourceEquator plans fit T (originalGraphProfileEquatorial T i))
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds plans) =>
    decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))

/-- The actual paired graph rows and their positive source references
on the two original marked sign sectors. -/
def ProtocolNativePristineRankedPhysicalProfileBounds {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate9_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate9_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : cvqcPrivate9_K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : cvqcPrivate9_M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (cvqcPrivate9_K lam C) (p i).defect
    let hModes (i : Fin T.card → Bool) := (valid i).2.2.2.2.trans (hK i).symm
    let hGeo (i : Fin T.card → Bool) := protocolRosterPlansFromTape_geometry lam C boundary (tape i)
    let hPlaced (i : Fin T.card → Bool) : mbqcPlanVertices (plans i) ≤ cvqcPrivate9_K lam C :=
      (congrArg mbqcVertexCount (hGeo i)).le.trans (protocolPreparationPublic_fits lam C)
    let eq (i : Fin T.card → Bool) := originalGraphSourceEquator (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let co (i : Fin T.card → Bool) := originalGraphSourceComp (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let F (i : Fin T.card → Bool) := originalGraphProfileFrames (plans i) (hPlaced i) T i
    let L (i : Fin T.card → Bool) := F i × cvqcPrivate9_Labels (eq i).card (co i).card
    let read (Y : Type) (i : Fin T.card → Bool) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := Y) P (p i) (N i) (cvqcPrivate9_K lam C) (cvqcPrivate9_M lam C) (hK i) (hSize i)
        (fun _ => default) reference T f
    let ref (i : Fin T.card → Bool) (right : Bool) :=
      nativeSourcePristineGraphReferenceReader (S := S) P (p i) (N i) (cvqcPrivate9_K lam C) (cvqcPrivate9_M lam C) (hK i) (hSize i) (hModes i)
        (fun _ => default) reference (fun _ => 0) T f right
    let literal (neg : Bool) (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    ∀ (out : Bool → (i : Fin T.card → Bool) → L i → L i → read (Qubits width → ℂ) i)
      (left right : Bool → (i : Fin T.card → Bool) → L i → read ℝ i),
    (∀ (arm : Bool) i setup,
      let marked := nativeSourceCastFamily (hModes i).symm T f
      nativeSourceCanonicalPristineMixedReferenceMass (S := S) P (p i) (N i) ((hModes i).trans (hK i))
        setup (fun _ => default) reference (fun _ => 0) marked.1 marked.2 arm ≤ 1) →
    (∀ neg i bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cvqcPrivate9_cutoff lam C →
      literal neg i bg full outside raw outTags unchecked tail s tags =
        ∑ a : L i, ∑ c : L i, out neg i a c bg full outside raw outTags unchecked tail s tags) →
    (∀ i (frame : F i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cvqcPrivate9_cutoff lam C →
      (∑ ν : cvqcPrivate9_Labels (eq i).card (co i).card, ∑ neg : Bool, left neg i (frame,ν) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i false bg full outside raw outTags unchecked tail s tags) →
    (∀ i (frame : F i) bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cvqcPrivate9_cutoff lam C →
      (∑ ν : cvqcPrivate9_Labels (eq i).card (co i).card, ∑ neg : Bool, right neg i (frame,ν) bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref i true bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cvqcPrivate9_cutoff lam C →
      0 ≤ left neg i a bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i c bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cvqcPrivate9_cutoff lam C →
      0 ≤ right neg i c bg full outside raw outTags unchecked tail s tags) →
    (∀ neg i a c bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder (p i).side).trans (finCongr (hK i).symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < cvqcPrivate9_cutoff lam C →
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (out neg i a c bg full outside raw outTags unchecked tail s tags)) ≤
        error * Real.sqrt (left neg i a bg full outside raw outTags unchecked tail s tags *
          right neg i c bg full outside raw outTags unchecked tail s tags)) →
    ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family lam C P reference width
      T f majority q word target error

/-- The two actual local graph/forest estimates on the same guarded
profile reader give the signed output estimate for the original
marked sector. The diagonal budgets and cross-arm bound are taken
before the original raw source average. -/
theorem protocolNativePristineRankedLocalProfileEstimate_of_graphRaw {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate9_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate9_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ)
    (hError : 0 ≤ error) :
    ProtocolNativePristineRankedPhysicalProfileBounds (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error := by
  unfold ProtocolNativePristineRankedPhysicalProfileBounds

  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N hModes hGeo hPlaced eq co F L read ref literal
    out left right hNorm hPair hL hR hPosL hPosR hCross
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let fi (i : Fin T.card → Bool) : Fintype (F i) := inferInstance
  let _ : ∀ i, Fintype (F i) := fi
  let active := originalGraphActiveModeProfile (cvqcPrivate9_M lam C) T
  have hArity (i : Fin T.card → Bool) :
      (eq i).card = nativePhysicalProfileEquatorialCount active i ∧
        (co i).card = nativePhysicalProfileComputationalCount active i := by
    have h := originalGraphSourceProfileArities (plans i) (hPlaced i) T i
    have hCount : mbqcPlanVertices (plans i) = cvqcPrivate9_M lam C := congrArg mbqcVertexCount (hGeo i)
    simpa only [active,hCount] using h
  have hFrame (i : Fin T.card → Bool) : Fintype.card (F i) ≤ 2^(eq i).card :=
    mbqcOriginalMarkedFrameChoices_card_le (mbqcOriginalGraphMarkedEmbedding (plans i) (eq i))
  let e (i : Fin T.card → Bool) := (eq i).card
  let z (i : Fin T.card → Bool) := (co i).card
  let cipher (i : Fin T.card → Bool) (_ : Fin (N i)) : RSPAttemptCipherCoins S (p i).security (p i).depth := default
  let anchor (i : Fin T.card → Bool) (_ : Fin (N i)) : Fin 9 := 0
  have hGeneral := @protocolNativePristineGraphRaw_centered_markedProfiles S (Qubits width) inferInstance
    P (cvqcPrivate9_K lam C) (cvqcPrivate9_M lam C) T f active e z e z F F fi fi
    (fun i => (hArity i).1.le) (fun i => (hArity i).2.le)
    (fun i => (hArity i).1.le) (fun i => (hArity i).2.le) hFrame hFrame
    p inst hK hModes hSize reference (cvqcPrivate9_cutoff lam C : ℝ) (fun o => (target o : ℂ)) error hError
  have hRead := hGeneral cipher anchor out left right
  have hNormalized := hRead hNorm
  have hLeftReference := hNormalized hL
  have hRightReference := hLeftReference hR
  have hLeftPositive := hRightReference hPosL
  have hRightPositive := hLeftPositive hPosR
  have hCentered := hRightPositive hCross
  obtain ⟨weight,hWeight,hFold⟩ := hCentered
  refine ⟨weight,hWeight,?_⟩
  intro neg
  have hCell (i : Fin T.card → Bool) :
      protocolNativePristineRankedProfileReadout S b front prior V suffix offset family lam C P reference width
        T f majority q word neg i =
      ∑ a : L i, ∑ c : L i,
        nativeSourcePristineGraphRawFold P (p i) (N i) (cvqcPrivate9_K lam C) (cvqcPrivate9_M lam C) (hK i) (hSize i) (fun _ => default)
          reference (cvqcPrivate9_cutoff lam C : ℝ) T f (out neg i a c) :=
    nativeSourcePristineGraphRawFold_pairSum P (p i) (N i) (cvqcPrivate9_K lam C) (cvqcPrivate9_M lam C) (hK i) (hSize i)
      (fun _ => default) reference (cvqcPrivate9_cutoff lam C : ℝ) T f (literal neg i) (out neg i) (hPair neg i)
  simpa only [hCell] using hFold neg

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCodeOrderFiber


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation TriorthogonalCCZ
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate10_Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev cvqcPrivate10_Copies (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate10_Jobs lam C) :=
  (protocolPreparationJobs lam C)[j].copies (TargetOriginalTreeDepth lam C)
private abbrev cvqcPrivate10_Code (lam : ℕ) (C : TargetCircuit) :=
  Equiv.Perm (Fin (3*7^TargetOriginalCodeLevel lam C))
private abbrev cvqcPrivate10_ForestOrder (lam : ℕ) (C : TargetCircuit) := OriginalForestOrderControl lam C → Bool
private abbrev cvqcPrivate10_TargetOrder (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The exact source, rank, color, and remaining order coordinates
held fixed while varying the code and the two actual CCZ order words. -/
abbrev OriginalRankedGraphCodeOrderBackground (lam : ℕ) (C : TargetCircuit) :=
  (Qubits 0 × Qubits 0) × (OriginalForestTargetOrderOtherJobs lam C → Bool) ×
    ((j : cvqcPrivate10_Jobs lam C) → Qubits (cvqcPrivate10_Copies lam C j)) × ((j : cvqcPrivate10_Jobs lam C) → Equiv.Perm (Fin (cvqcPrivate10_Copies lam C j)))

/-- Release the shared original code permutation and the disjoint
Section 10 and target order coordinates in the literal rank law. -/
def originalRankedGraphCodeOrderFiber (lam : ℕ) (C : TargetCircuit) :
    OriginalRankedGraphCoins lam C ≃
      OriginalRankedGraphCodeOrderBackground lam C × cvqcPrivate10_Code lam C × cvqcPrivate10_ForestOrder lam C × cvqcPrivate10_TargetOrder lam C :=
  let exactFields := protocolPreparationExactCoinFields lam C
  let orders := originalForestTargetDecodedOrderFields lam C
  let perms := protocolPreparationPermutationFields lam C
  let split := exactFields.trans ((Equiv.refl _).prodCongr (orders.prodCongr (Equiv.refl _)))
  (split.prodCongr perms).trans {
    toFun := fun ⟨⟨extra,⟨forest,target,other⟩,colors⟩,code,ranks⟩ => ((extra,other,colors,ranks),code,forest,target)
    invFun := fun ⟨⟨extra,other,colors,ranks⟩,code,forest,target⟩ => (⟨extra,⟨forest,target,other⟩,colors⟩,code,ranks)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The original full exact roster mean contains a uniform code and
two independent uniform order means at each fixed background. -/
theorem originalRankedGraphCodeOrderFiber_average (lam : ℕ) (C : TargetCircuit)
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (read : OriginalRankedGraphCoins lam C → Y) :
    let E := originalRankedGraphCodeOrderFiber lam C
    (Fintype.card (OriginalRankedGraphCoins lam C) : ℂ)⁻¹ • (∑ x, read x) =
      (Fintype.card (OriginalRankedGraphCodeOrderBackground lam C) : ℂ)⁻¹ •
        ∑ b : OriginalRankedGraphCodeOrderBackground lam C, (Fintype.card (cvqcPrivate10_Code lam C) : ℂ)⁻¹ •
          ∑ π : cvqcPrivate10_Code lam C, (Fintype.card (cvqcPrivate10_ForestOrder lam C) : ℂ)⁻¹ •
            ∑ o : cvqcPrivate10_ForestOrder lam C, (Fintype.card (cvqcPrivate10_TargetOrder lam C) : ℂ)⁻¹ •
              ∑ t : cvqcPrivate10_TargetOrder lam C, read (E.symm (b,π,o,t)) := by
  intro E
  let row (b : OriginalRankedGraphCodeOrderBackground lam C) (x : cvqcPrivate10_Code lam C × cvqcPrivate10_ForestOrder lam C × cvqcPrivate10_TargetOrder lam C) :=
    read (E.symm (b,x))
  rw [nativeMBQCUniform_reindex_split E read row (fun _ _ => rfl)]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [nativeMBQCUniform_reindex_split (Equiv.refl _) (row b) (fun π ot => row b (π,ot)) (fun _ _ => rfl)]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun π _ => ?_
  exact nativeMBQCUniform_reindex_split (Equiv.refl _) (fun ot => row b (π,ot))
    (fun o t => row b (π,o,t)) (fun _ _ => rfl)

/-- The encoded original roster reads the three released coordinates
at the physical code, Section 10, and target addresses. -/
theorem originalRankedGraphCodeOrderFiber_encoded (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (x : OriginalRankedGraphCoins lam C) :
    let codeOrder := (originalRankedGraphCodeOrderFiber lam C x).2
    let tape := earlier ++ List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
      (protocolCoinPrecision (protocolScale lam C.encode.length)) x.1 x.2)
    let orders := protocolDistillationOrderTable lam C earlier.length tape
    protocolPrivatePermutation lam C earlier.length tape = codeOrder.1 ∧
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = codeOrder.2.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = codeOrder.2.2 (i,g) := by
  intro codeOrder tape orders
  exact ⟨protocolPreparationPermutationFields_encoded lam C earlier x.1 x.2,
    originalForestTargetDecodedOrderFields_encoded_read lam C earlier x.1 x.2⟩

/-- The pristine recorded handoff reads the same coordinates from its
literal roster tape at the original private preparation boundary. -/
theorem originalRankedGraphCodeOrderFiber_pristine (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (x : OriginalRankedGraphCoins lam C) :
    let codeOrder := (originalRankedGraphCodeOrderFiber lam C x).2
    let tape := protocolNativePristineRankedRosterTape lam C boundary x
    let orders := protocolDistillationOrderTable lam C boundary tape
    protocolPrivatePermutation lam C boundary tape = codeOrder.1 ∧
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = codeOrder.2.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = codeOrder.2.2 (i,g) := by
  simpa only [protocolNativePristineRankedRosterTape,List.length_replicate] using
    originalRankedGraphCodeOrderFiber_encoded lam C (List.replicate boundary false) x

/-- The actual original ledger reads the released Section 10 order at
each physical node, via its original target instruction index. -/
theorem originalRankedGraphCodeOrderFiber_pristineForestOrder {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (boundary : ℕ) (x : OriginalRankedGraphCoins lam C)
    (hOrders : R.orders = protocolDistillationOrderTable lam C boundary
      (protocolNativePristineRankedRosterTape lam C boundary x))
    (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode (TargetOriginalTreeDepth lam C))
    (i : Fin 14) (g : Fin 3) :
    R.originalCCZForestOrder j n i g =
      (originalRankedGraphCodeOrderFiber lam C x).2.2.1 ((targetOriginalCCZRootEquiv R hJobs).symm j,n,i,g) := by
  let e := targetOriginalCCZRootEquiv R hJobs
  obtain ⟨a,rfl⟩ := e.surjective j
  change R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt (e a)).before n) i g) false = _
  rw [hOrders,e.symm_apply_apply,originalForestCCZOrderJob_native R hJobs a n i g]
  exact (originalRankedGraphCodeOrderFiber_pristine lam C boundary x).2.1 (a,n,i,g)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- The selected logical rows retain their original job and leaf
indices throughout the ranking and the physical source readout. -/
abbrev OriginalRecordedSelectedRows (lam : ℕ) (C : TargetCircuit) :=
  let μ := protocolScale lam C.encode.length
  let level := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  Σ a : PreparationRosterLeaf depth jobs, Fin (jobs[a.1].resourceRows level)

@[instance_reducible] noncomputable def originalRecordedSelectedRowsFintype (lam : ℕ) (C : TargetCircuit) :
    Fintype (OriginalRecordedSelectedRows lam C) := by
  unfold OriginalRecordedSelectedRows
  infer_instance

/-- The selected rows of the actual original graph roster, including
the chart used when its source profile does not pass. -/
noncomputable def protocolNativeOriginalGraph_selectedRows
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let plans := protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length tape
    OriginalRecordedSelectedRows lam C ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows) := by
  intro plans
  unfold plans protocolRosterPlansFromTape
  exact (protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C tape).originalRosterTerminalByLeaf

/-- Installing the current roster's modes in a setup of the same
compiled geometry gives the actual setup for the current roster. -/
theorem protocolPreparationFrontSetup_onRosterModeBook
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (p q : List MBQCCopyPlan)
    (hp : p.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
    (hq : q.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let left := protocolPreparationFrontSetup source b lam C suffixCap p
    let right := protocolPreparationFrontSetup source b lam C suffixCap q
    {left with modes := right.modes} = right := by
  intro left right
  have hSide : left.side = right.side :=
    (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap p hp).1.symm.trans
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap q hq).1
  let setup (side : ℕ) : RSPPublicSetup := {right with side := side}
  have hSetup : {left with modes := right.modes} = setup left.side := by
    unfold setup left right protocolPreparationFrontSetup rspSetupFromModes
    rfl
  exact hSetup.trans (congrArg setup hSide)

/-- The original prior log keeps all of its checked tags and request
answers when its private mode book is installed in the shared chart. -/
theorem nativeSourcePristineGraphRawCell_originalBook_priorLog {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalGraphPriorLog modes = cell.originalGraphPriorLog modes := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

/-- The original minority Pauli addresses are ordered on the same
physical source square through the private mode-book cast. -/
theorem nativeSourcePristineGraphRawCell_originalBook_minority {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalGraphMinority = cell.originalGraphMinority := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

/-- The pristine reply multiplicity and marked-site normalization
in a literal recorded graph readout. -/
noncomputable def NativeSourcePristineGraphRawCell.originalGraphRecordScale {S : QFHEScheme}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) : ℝ :=
  (Fintype.card (NativeSourcePristineSite p.side cell.marked → Bool) : ℝ)*(2 : ℝ)^cell.originalActiveSlots.card

theorem NativeSourcePristineGraphRawCell.originalGraphRecordScale_nonneg {S : QFHEScheme}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth}
    {reference : Question 9} {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) :
    0 ≤ cell.originalGraphRecordScale := by
  unfold originalGraphRecordScale
  positivity

/-- Casting to the private source mode book leaves its recorded
source multiplicity unchanged. -/
theorem nativeSourcePristineGraphRawCell_originalBook_scale {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    actual.originalGraphRecordScale = cell.originalGraphRecordScale := by
  intro actual
  subst N'
  subst m'
  cases hModes
  rfl

end QSampVerif.HNTest.NativeMeasurement

end


