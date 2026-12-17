-- Prove2me | Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
-- name    : CVQC_StatePreparation_528ec181bd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:08:44.491786+00:00
-- url     : https://prove2.me/theorems/d95fa383-c866-5e06-bdcf-416de1b2d3a6
-- title:
--   RSP Marked Preparation Request
-- statement:
--   - **RSP Marked Preparation Request.** The private marked-source branching uses the original request, the fixed reference request, or one of the 19 forced-axis requests.
--   - **Source Twirl Tape.** Each twirl family can read its needed prefix from one fixed-width private tape shared by all family variants.
--   - **HN Native Twirl Subexponential.** Local dimensions and instruction counts of the physical retained source and the distinguisher's continuation.
--   - **RSP Marked Reply Fiber.** The Kraus state of the literal selected encrypted question uses exactly the two fresh key/encryption coin amplitudes of the compiled experiment.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPMarkedPreparationRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedPreparationRequest.lean), [Lem_QSampVerif_NativeSourceTwirlTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTwirlTape.lean), [Lem_QSampVerif_HNNativeTwirlSubexponential](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNNativeTwirlSubexponential.lean), [Lem_QSampVerif_RSPMarkedReplyFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedReplyFiber.lean), [Lem_QSampVerif_RSPIndependentForcedAxes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentForcedAxes.lean), [Lem_QSampVerif_RSPNativeMarkedMessageProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedMessageProgram.lean), [Lem_QSampVerif_RSPMarkedStaticRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedStaticRequest.lean), [Lem_QSampVerif_RSPNativeMarkedStaticTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPNativeMarkedStaticTape.lean), [Lem_QSampVerif_NativeSourceTicketSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTicketSchedule.lean), [Lem_QSampVerif_NativeSourceTicketFairWires](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTicketFairWires.lean), [Lem_QSampVerif_NativeSourceTicketFairLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTicketFairLaw.lean), [Lem_QSampVerif_RSPLoggedRetainedFields](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPLoggedRetainedFields.lean), [Lem_QSampVerif_RSPLoggedTagStart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPLoggedTagStart.lean), [Lem_QSampVerif_RSPProtectedLabelRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPProtectedLabelRows.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedPreparationRequest.lean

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

import Definitions.hex_50.hex_e9.Def_CVQC_StatePreparation_9c0aac89d2
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_0b.hex_55.Def_CVQC_StatePreparation_c38c26c3f8
import Definitions.hex_0a.hex_5b.Def_CVQC_StatePreparation_d566297e38
import Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
import Definitions.hex_21.hex_b3.Def_CVQC_Compiler_1b9866a3f8
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_da.hex_87.Def_CVQC_StatePreparation_228e430f98
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_12.hex_82.Def_CVQC_StatePreparation_741e5453ea


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedPreparationRequest


set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The private marked-source branching uses the original request, the
fixed reference request, or one of the 19 forced-axis requests. -/
def markedPreparationChoice (s : SourceSubstitution SourceDefectFamily) : Fin 21 :=
  match s with
  | .ideal => 1
  | .paired f => f.1.1.elim 0 fun i => i.succ.succ
  | .real | .abort => 0

/-- Decode the question before encryption. An empty-family abort can
use the original question for its fixed-duration continuation. -/
def markedPreparationQuestion (reference : Question 9) (choice : Fin 21) (axes : Fin 9 → Axis) : Question 9 :=
  Fin.cases (preparationQuestion 9 axes)
    (Fin.cases reference fun i : Fin 19 => forcedSourceQuestion i axes) choice

def rspMarkedFirstQuestion (A : RSPAttemptRequest) (reference : Question 9)
    (substitution : SourceSubstitution SourceDefectFamily) : Question 9 :=
  match A with
  | .test t => t.first
  | .prepare axes => markedPreparationQuestion reference (markedPreparationChoice substitution) axes

theorem rspMarkedFirstQuestion_real (A : RSPAttemptRequest) (reference : Question 9) :
    rspMarkedFirstQuestion A reference .real = A.first := by cases A <;> rfl

theorem rspMarkedFirstQuestion_ideal (axes : Fin 9 → Axis) (reference : Question 9) :
    rspMarkedFirstQuestion (.prepare axes) reference .ideal = reference := rfl

theorem rspMarkedFirstQuestion_paired (axes : Fin 9 → Axis) (reference : Question 9) (f : SourceDefectFamily) :
    rspMarkedFirstQuestion (.prepare axes) reference (.paired f) =
      f.1.1.elim (preparationQuestion 9 axes) (fun i => forcedSourceQuestion i axes) := by
  rcases f with ⟨⟨j, sign⟩, pair⟩
  cases j <;> rfl

/-- The chosen alternative changes only the plaintext encrypted under the
fresh original packet key; the actual two-message shape is preserved. -/
def rspMarkedFirstPacket {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest) (reference : Question 9)
    (substitution : SourceSubstitution SourceDefectFamily) (r : RSPAttemptCoins S κ L bits) : Str :=
  let (sk, ek) := S.gen κ L (List.ofFn r.keygen)
  let msg := (rspMarkedFirstQuestion A reference substitution).fixedCode (Question.frameWidth 9)
  tup [ek, S.enc κ sk msg (List.ofFn r.encrypt)]

theorem rspMarkedFirstPacket_real {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest) (reference : Question 9)
    (r : RSPAttemptCoins S κ L bits) : rspMarkedFirstPacket A reference .real r = rspAttemptFirstPacket A r := by
  simp only [rspMarkedFirstPacket, rspMarkedFirstQuestion_real, rspAttemptFirstPacket]

def rspMarkedFirstLabel {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder) (A : RSPAttemptRequest)
    (reference : Question 9) (substitution : SourceSubstitution SourceDefectFamily) (r : RSPAttemptCoins S κ L bits)
    (raw : Str) : Str :=
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  decode S sk ((rspMarkedFirstQuestion A reference substitution).fixedCode (Question.frameWidth 9))
    (rspMarkedFirstPacket A reference substitution r) raw

private def cvqcPrivate1_rspMarkedModeEquiv : RSPComputationMode ≃ Bool where
  toFun := RSPComputationMode.codeBit
  invFun b := if b then .equatorial else .computational
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def markedModeIndex : RSPComputationMode × Fin 4 ≃ Fin 8 :=
  (Equiv.prodCongr (cvqcPrivate1_rspMarkedModeEquiv.trans finTwoEquiv.symm) (Equiv.refl (Fin 4))).trans finProdFinEquiv

/-- A single uniform compiler selects the exact plaintext from the private
retained mode and stopped-source branch. It reads the original fair axis
coins on all branches. -/
theorem rspMarkedPreparationCode_polytime (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (mode : RSPComputationMode) (equator : Fin 4) (choice : Fin 21) (bits : ℕ)
        (tags : Qubits (tagSampleBits bits)),
        let axes := rspPreparationAxes mode equator (sampleRSPTagAxes bits tags)
        f (tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]]) =
          (markedPreparationQuestion reference choice axes).fixedCode (Question.frameWidth 9) := by
  choose packet hPacket hp using (fun (j : Fin 8) (choice : Fin 21) =>
    rspPreparationQuestionCode_map_polytime (markedModeIndex.symm j).1 (markedModeIndex.symm j).2
      (markedPreparationQuestion reference choice))
  choose dispatch hDispatch hd using (fun j : Fin 8 => finiteProgramChoice_polytime (packet j) (hPacket j))
  obtain ⟨run, hRun, hr⟩ := finiteProgramChoice_polytime dispatch hDispatch
  refine ⟨run, hRun, ?_⟩
  intro mode equator choice bits tags
  rw [hr, hd, hp]
  simp only [Equiv.symm_apply_apply]

/-- The selected plaintext is passed directly into the verified fresh-key
packet compiler. The secret key stays in its private output field. -/
theorem rspMarkedPreparationPacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (κ L bits : ℕ) (mode : RSPComputationMode) (equator : Fin 4) (choice : Fin 21)
        (tags : Qubits (tagSampleBits bits)) (g e : Str),
        let axes := rspPreparationAxes mode equator (sampleRSPTagAxes bits tags)
        let q := markedPreparationQuestion reference choice axes
        let keys := S.gen κ L g
        f (tup [unary κ, unary L, g,
          tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]], e]) =
          tup [keys.1, tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) e]] := by
  obtain ⟨prep, hPrep, hp⟩ := rspMarkedPreparationCode_polytime reference
  obtain ⟨enc, hEnc, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hRead using (fun j : Fin 5 => tupField_polytime j)
  let args : List (Str → Str) := [field 0, field 1, field 2, prep ∘ field 3, field 4]
  have hArgs : PolyTimeComputable (fun w => tup (args.map (fun g => g w))) := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hPrep.comp (hField 3)
    · exact hField 4
  refine ⟨fun w => enc (tup (args.map (fun f => f w))), hEnc.comp hArgs, ?_⟩
  intro κ L bits mode equator choice tags g e
  let msg := tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]]
  let xs : Fin 5 → Str := ![unary κ, unary L, g, msg, e]
  have hGet (j : Fin 5) : field j (tup (List.ofFn xs)) = xs j := hRead j xs
  change enc (tup (args.map (fun f => f (tup (List.ofFn xs))))) = _
  simp only [args, List.map_cons, List.map_nil, Function.comp_apply, hGet]
  change enc (tup [unary κ, unary L, g, prep msg, e]) = _
  rw [show prep msg = _ from hp mode equator choice bits tags]
  exact he κ L g _ e

private theorem cvqcPrivate1_markedModeIndex_val (mode : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (mode, c)).val = 4 * mode.codeBit.toNat + c.val := by
  have h : (finTwoEquiv.symm mode.codeBit).val = mode.codeBit.toNat := by cases mode <;> rfl
  change c.val + 4 * (finTwoEquiv.symm mode.codeBit).val = 4 * mode.codeBit.toNat + c.val
  rw [h, Nat.add_comm]

def rspMarkedIndexedInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (policy : SourceSubstitution SourceDefectFamily) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, unary (markedPreparationChoice policy).val]

/-- Compute the literal plaintext and second message at the original
indexed attempt. The private marked policy can affect only a keep request. -/
theorem rspMarkedIndexedRequestCodes_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let A := rspIndexedRequest C₀ d modes coins i
        f (rspMarkedIndexedInput C₀ d κ L bits i modes tape policy) =
          tup [(rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9), A.secondMessage] := by
  obtain ⟨codes, hCodes, hCode⟩ := rspIndexedRequestCodes_polytime hS
  obtain ⟨ordinal, hOrdinal, hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨prep, hPrep, hPrepare⟩ := rspMarkedPreparationCode_polytime reference
  obtain ⟨isKeep, hIsKeep, hIs⟩ := min (constant 1) (argument (0 : Fin 1))
  obtain ⟨mode, hMode, hModeVal⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨coinTag, hCoinTag, hTag⟩ := tupField_polytime (2 : Fin 6)
  let ordinary := codes ∘ field 0
  let ordinalInput := selfDelim ∘ ordinal ∘ field 0
  have hOrdinalInput : PolyTimeComputable ordinalInput :=
    StringTransducers.selfDelim_polytime.comp (hOrdinal.comp (hField 0))
  let branch := isKeep ∘ ordinalInput
  have hBranch : PolyTimeComputable branch := hIsKeep.comp hOrdinalInput
  let rawTags := coinTag ∘ coins ∘ field 0 ∘ field 0
  have hRawTags : PolyTimeComputable rawTags := hCoinTag.comp (hCoins.comp ((hField 0).comp (hField 0)))
  let kept (w : Str) := prep (tup [mode (ordinalInput w), tup [field 1 w, rawTags w]])
  have hKept : PolyTimeComputable kept :=
    hPrep.comp ((hMode.comp hOrdinalInput).tup2 ((hField 1).tup2 hRawTags))
  let p : Fin 2 → Str → Str := fun b => if b = 0 then field 0 ∘ ordinary else kept
  have hP (i : Fin 2) : PolyTimeComputable (p i) := by
    unfold p
    split
    · exact (hField 0).comp (hCodes.comp (hField 0))
    · exact hKept
  obtain ⟨choose, hChoose, hChosen⟩ := finiteProgramChoice_polytime p hP
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [choose (tup [branch w, w]), field 1 (ordinary w)],
    (hChoose.comp (hBranch.tup2 hId)).tup2 ((hField 1).comp (hCodes.comp (hField 0))), ?_⟩
  intro C₀ d κ L bits i modes tape policy hC hd hK
  let cs := fun j => rspAttemptCoinsAt S κ L bits j tape
  let request := rspIndexedRequest C₀ d modes cs i
  let nKeep := (rspKeptIndices (rspIndexedChoice C₀ modes.length d cs) modes.length i).length
  let modeNow := modes.getD nKeep .computational
  let equator := bitsEquivFin 2 (cs i).equatorial
  let go := rspIndexedChoice C₀ modes.length d cs i
  let idx := (rspIndexedCodeIndex C₀ d modes cs i).val
  let source := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let packet := rspMarkedIndexedInput C₀ d κ L bits i modes tape policy
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i]
  let j := markedPreparationChoice policy
  have hOld : field 0 packet = source := hF 0 ![source, unary j.val]
  have hChoice : field 1 packet = unary j.val := hF 1 ![source, unary j.val]
  have hRow : field 0 source = row := hF 0 ![row, rspModeWord modes]
  have hOldCodes : ordinary packet = tup [request.first.fixedCode (Question.frameWidth 9), request.secondMessage] := by
    change codes (field 0 packet) = _
    rw [hOld]
    exact hCode _ _ _ _ _ _ _ _ hC hd hK
  have hOrdinalEq : ordinalInput packet = input (![idx] : Fin 1 → ℕ) := by
    change selfDelim (ordinal (field 0 packet)) = _
    rw [hOld, hOrd _ _ _ _ _ _ _ _ hC hd hK]
    change selfDelim (unary idx) = _
    simp [input, tup]
  have hIdx : idx = if go then (markedModeIndex (modeNow, equator)).val + 1 else 0 := by
    change (rspRequestCodeIndex go modeNow equator).val = _
    rw [rspRequestCodeIndex_value, cvqcPrivate1_markedModeIndex_val]
    cases go
    · simp
    · simp
      omega
  have hBranchEq : branch packet = unary (finTwoEquiv.symm go).val := by
    change isKeep (ordinalInput packet) = _
    rw [hOrdinalEq, hIs]
    change unary (min 1 idx) = _
    rw [hIdx]
    cases go
    · rfl
    · have h : 1 ≤ (markedModeIndex (modeNow, equator)).val + 1 := by omega
      rw [if_pos rfl, min_eq_left h]
      rfl
  have hRaw : rawTags packet = List.ofFn (cs i).tags := by
    dsimp only [rawTags, Function.comp_apply]
    rw [hOld, hRow, hCoin C₀ modes.length d κ L bits i tape, RSPAttemptCoins.encode_fields]
    exact hTag (cs i).fields
  have hRequest :
      request = if go then .prepare (rspPreparationAxes modeNow equator (sampleRSPTagAxes bits (cs i).tags))
        else .test (sourceTrial (sampleSourceCoins (bits + 120) (cs i).test)) := rfl
  have hSecond : field 1 (ordinary packet) = request.secondMessage := by
    rw [hOldCodes]
    exact hF 1 ![request.first.fixedCode (Question.frameWidth 9), request.secondMessage]
  change tup [choose (tup [branch packet, packet]), field 1 (ordinary packet)] = _
  rw [hBranchEq, hChosen, hSecond]
  apply congrArg (fun a => tup [a, request.secondMessage])
  change p (finTwoEquiv.symm go) packet = (rspMarkedFirstQuestion request reference policy).fixedCode (Question.frameWidth 9)
  by_cases hgo : go = true
  · rw [hRequest, if_pos hgo]
    have hModeEq : mode (ordinalInput packet) = unary (markedModeIndex (modeNow, equator)).val := by
      rw [hOrdinalEq, hModeVal]
      change unary (idx - 1) = _
      rw [hIdx, if_pos hgo, Nat.add_sub_cancel]
    change p (finTwoEquiv.symm go) packet = _
    rw [hgo]
    change kept packet = _
    dsimp only [kept]
    rw [hModeEq, hChoice, hRaw]
    exact hPrepare modeNow equator j bits (cs i).tags
  · rw [hRequest, if_neg hgo]
    have hg : go = false := Bool.eq_false_iff.mpr hgo
    change p (finTwoEquiv.symm go) packet = _
    rw [hg]
    change field 0 (ordinary packet) = _
    rw [hOldCodes, hRequest, if_neg hgo]
    exact hF 0 ![_, _]

/-- Generate the original public two-field packet under a fresh key, with
the marked choice applied to the plaintext before encryption. -/
theorem rspMarkedIndexedRequestPacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (rspMarkedIndexedInput C₀ d κ L bits i modes tape policy) =
          tup [tup [sk, rspMarkedFirstPacket A reference policy seed], A.secondMessage] := by
  obtain ⟨query, hQuery, hq⟩ := rspMarkedIndexedRequestCodes_polytime hS reference
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨encrypt, hEncrypt, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose getHeader hHeader hH using (fun j : Fin 7 => tupField_polytime j)
  choose getCoin hGetCoin hCoin using (fun j : Fin 6 => tupField_polytime j)
  let row := field 0 ∘ field 0
  let header := field 0 ∘ row
  let headerArg (j : Fin 7) := getHeader j ∘ header
  let coin (j : Fin 6) := getCoin j ∘ readCoins ∘ row
  let plain := field 0 ∘ query
  let second := field 1 ∘ query
  have hRow := (hField 0).comp (hField 0)
  have hPublic (j : Fin 7) : PolyTimeComputable (headerArg j) := (hHeader j).comp ((hField 0).comp hRow)
  have hCoinField (j : Fin 6) : PolyTimeComputable (coin j) := (hGetCoin j).comp (hCoins.comp hRow)
  let args (w : Str) := tup [headerArg 3 w, headerArg 4 w, coin 4 w, plain w, coin 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [headerArg 3, headerArg 4, coin 4, plain, coin 5]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPublic 3
    · exact hPublic 4
    · exact hCoinField 4
    · exact (hField 0).comp hQuery
    · exact hCoinField 5
  refine ⟨fun w => tup [encrypt (args w), second w], (hEncrypt.comp hArgs).tup2 ((hField 1).comp hQuery), ?_⟩
  intro C₀ d κ L bits i modes tape policy hC hd hK
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let w := rspMarkedIndexedInput C₀ d κ L bits i modes tape policy
  let input := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let h := rspReplayHeader C₀ modes.length d κ L bits tape
  let record := tup [h, unary i]
  let q := (rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)
  let s := A.secondMessage
  have hInp : field 0 w = input := hF 0 ![input, unary (markedPreparationChoice policy).val]
  have hRecord : row w = record := by
    change field 0 (field 0 w) = _
    rw [hInp]
    exact hF 0 ![record, rspModeWord modes]
  have hHed : header w = h := by
    change field 0 (row w) = _
    rw [hRecord]
    exact hF 0 ![h, unary i]
  have hPublicEq (j : Fin 7) : headerArg j w =
      (![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape] : Fin 7 → Str) j := by
    change getHeader j (header w) = _
    rw [hHed]
    exact hH j ![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape]
  have hCoinEq (j : Fin 6) : coin j w = seed.fields j := by
    change getCoin j (readCoins (row w)) = _
    rw [hRecord, hc C₀ modes.length d κ L bits i tape, RSPAttemptCoins.encode_fields]
    exact hCoin j seed.fields
  have hCode : query w = tup [q, s] := hq C₀ d κ L bits i modes tape policy hC hd hK
  have hPlain : plain w = q := by
    change field 0 (query w) = _
    rw [hCode]
    exact hF 0 ![q, s]
  have hSecond : second w = s := by
    change field 1 (query w) = _
    rw [hCode]
    exact hF 1 ![q, s]
  have hArgsEq : args w = tup [unary κ, unary L, List.ofFn seed.keygen, q, List.ofFn seed.encrypt] := by
    simp only [args, hPublicEq, hCoinEq, hPlain]
    rfl
  change tup [encrypt (args w), second w] = _
  rw [hArgsEq, hSecond, he]
  rfl

private theorem cvqcPrivate1_rspMarkedPacket_shape {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily) (r : RSPAttemptCoins S κ L bits) :
    let keys := S.gen κ L (List.ofFn r.keygen)
    rspMarkedFirstPacket A reference policy r = tup [keys.2, S.enc κ keys.1
      ((rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)) (List.ofFn r.encrypt)] := by
  dsimp only [rspMarkedFirstPacket]

set_option maxHeartbeats 1800000 in
/-- Decode the actual raw first report using the chosen marked question's
ciphertext and its own key. The ordinary Eval code and reply clipping apply. -/
theorem rspMarkedIndexedFirstLabel_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let seed := rspAttemptCoinsAt S κ L bits i tape
        f (tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]) =
          rspMarkedFirstLabel (sourceFirstDecoder code) A reference policy seed raw := by
  obtain ⟨packet, hPacket, hp⟩ := rspMarkedIndexedRequestPacket_polytime hS reference
  obtain ⟨decode, hDecode, hd⟩ := decodeFirstReply_polytime hS
  choose get hGet hG using (fun j : Fin 3 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let privatePacket := field 0 ∘ packet ∘ get 0
  let key := field 0 ∘ privatePacket
  let message := field 1 ∘ privatePacket
  have hPrivate := (hField 0).comp (hPacket.comp (hGet 0))
  let unpack (w : Str) := tup [key w, get 1 w, message w, get 2 w]
  have hUnpack : PolyTimeComputable unpack := by
    apply tuple_polytime [key, get 1, message, get 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hField 0).comp hPrivate
    · exact hGet 1
    · exact (hField 1).comp hPrivate
    · exact hGet 2
  refine ⟨decode ∘ unpack, hDecode.comp hUnpack, ?_⟩
  intro C₀ d κ L bits i modes tape code raw policy hC hdp hK
  let input := rspMarkedIndexedInput C₀ d κ L bits i modes tape policy
  let w := tup [input, code, raw]
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let keys := S.gen κ L (List.ofFn r.keygen)
  let msg := rspMarkedFirstPacket A reference policy r
  have hGetEq (j : Fin 3) : get j w = (![input, code, raw] : Fin 3 → Str) j :=
    hG j ![input, code, raw]
  have hPacketEq : privatePacket w = tup [keys.1, msg] := by
    change field 0 (packet (get 0 w)) = _
    rw [hGetEq, show (![input, code, raw] : Fin 3 → Str) 0 = input from rfl,
      hp C₀ d κ L bits i modes tape policy hC hdp hK]
    exact hF 0 ![tup [keys.1, msg], A.secondMessage]
  have hKey : key w = keys.1 := by
    change field 0 (privatePacket w) = _
    rw [hPacketEq]
    exact hF 0 ![keys.1, msg]
  have hMsg : message w = msg := by
    change field 1 (privatePacket w) = _
    rw [hPacketEq]
    exact hF 1 ![keys.1, msg]
  have hArgs : unpack w = tup [keys.1, code, msg, raw] := by
    simp only [unpack, hKey, hMsg, hGetEq]
    rfl
  let cipher := S.enc κ keys.1
    ((rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)) (List.ofFn r.encrypt)
  have hMsgShape : msg = tup [keys.2, cipher] := cvqcPrivate1_rspMarkedPacket_shape A reference policy r
  change decode (unpack w) = decodeFirstReply S keys.1 code msg raw
  rw [hArgs, hMsgShape]
  exact hd keys.1 code keys.2 cipher raw

/-- The branch selector sees two private control bits and the actual
one-hot output of the native family bank. -/
def rspMarkedPolicyWord (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily) : Str :=
  [decide (prior < d), marked] ++
    List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex family = j)

private def cvqcPrivate1_rspMarkedPolicyRead (emit : SourceSubstitution SourceDefectFamily → Str) (w : Str) : Str :=
  let category := (List.finRange 121).find? (fun j => w.getD (j.val + 2) false)
  let family := category.bind sourceDefectFamilyIndex.symm
  emit (sourceSubstitution 0 (if w.getD 0 false then 1 else 0) (w.getD 1 false) family)

private theorem cvqcPrivate1_find_one_hot {i : Fin 121} (choices : List (Fin 121)) (hi : i ∈ choices) :
    choices.find? (fun j => decide (i = j)) = some i := by
  induction choices with
  | nil => simp at hi
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [List.find?]
    · have hMem := (List.mem_cons.mp hi).resolve_left h
      simp [List.find?, h, ih hMem]

/-- Read the branch policy from the live budget, mark and one-hot family
record, then emit its finite code for the question or continuation. -/
theorem rspMarkedPolicyFunction_polytime (emit : SourceSubstitution SourceDefectFamily → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily),
        f (rspMarkedPolicyWord prior d marked family) = emit (sourceSubstitution prior d marked family) := by
  obtain ⟨f, hf, h⟩ := FiniteStateReadout.bounded_polytime 123 (cvqcPrivate1_rspMarkedPolicyRead emit)
  refine ⟨f, hf, ?_⟩
  intro prior d marked family
  let j := sourceDefectFamilyIndex family
  let w := rspMarkedPolicyWord prior d marked family
  have hLen : w.length = 123 := by
    simp only [w, rspMarkedPolicyWord, List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  rw [h _ hLen.le]
  have hAbove : w.getD 0 false = decide (prior < d) := rfl
  have hMark : w.getD 1 false = marked := rfl
  have hRead (i : Fin 121) : w.getD (i.val + 2) false = decide (j = i) := by
    have hi : i.val + 2 < w.length := by rw [hLen]; have := i.isLt; omega
    rw [List.getD_eq_getElem _ _ hi]
    simp only [w, rspMarkedPolicyWord, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_ofFn, j]
  have hFamily : (List.finRange 121).find? (fun i => w.getD (i.val + 2) false) = some j := by
    simp only [hRead]
    exact cvqcPrivate1_find_one_hot _ (List.mem_finRange j)
  simp only [cvqcPrivate1_rspMarkedPolicyRead, hAbove, hMark, hFamily, Option.bind_some, j, Equiv.symm_apply_apply]
  by_cases hc : prior < d
  · simp [sourceSubstitution, hc]
  · simp [sourceSubstitution, hc]

/-- Compute the original marked question policy before sending its
ciphertext to the prover. -/
theorem rspMarkedRequestPolicy_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily),
        f (rspMarkedPolicyWord prior d marked family) =
          unary (markedPreparationChoice (sourceSubstitution prior d marked family)).val :=
  rspMarkedPolicyFunction_polytime (fun policy => unary (markedPreparationChoice policy).val)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTwirlTape


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Each twirl family can read its needed prefix from one fixed-width
private tape shared by all family variants. -/
def nativeTwirlTapePrefix (j : Fin 19) (bits : Qubits 19) : Qubits j.val :=
  fun i => bits ⟨i.val, i.isLt.trans j.isLt⟩

def nativeTwirlOuterTapeWord (n : ℕ) (j : Fin 19) (usePauli : Bool) (bits : Qubits 19) :
    Layered (regularTagWidth n) :=
  nativeTwirlOuterWord n j usePauli (nativeTwirlTapePrefix j bits)

private def cvqcPrivate2_nativeTwirlTapeSplit (j : Fin 19) : Qubits 19 ≃ Qubits j.val × Qubits (19 - j.val) :=
  let e : Fin 19 ≃ Fin (j.val + (19 - j.val)) :=
    finCongr (Nat.add_sub_of_le (Nat.le_of_lt j.isLt)).symm
  (Equiv.arrowCongr (e.trans finSumFinEquiv.symm) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool)

theorem nativeTwirlTapeSplit_prefix (j : Fin 19) (bits : Qubits 19) :
    (cvqcPrivate2_nativeTwirlTapeSplit j bits).1 = nativeTwirlTapePrefix j bits := by
  funext i
  rfl

/-- Uniform independent fixed-width coins give exactly the paper's
variable-length twirl average. The unused suffix is summed out. -/
theorem nativeTwirlOuterTape_average (n : ℕ) (j : Fin 19) (b : Bool)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ 19) • (∑ tape : Qubits 19, nativeWordChannel (nativeTwirlOuterTapeWord n j b tape) ρ) =
      sourceTwirlPrefix (nativeTwirlGenerator n) j.val (if b then nativeTwirlGenerator n j.val ρ else ρ) := by
  let e := cvqcPrivate2_nativeTwirlTapeSplit j
  let G (t : Qubits j.val) := nativeWordChannel (nativeTwirlOuterWord n j b t) ρ
  have hSplit :
      (∑ tape : Qubits 19, nativeWordChannel (nativeTwirlOuterTapeWord n j b tape) ρ) =
        ∑ q : Qubits j.val × Qubits (19 - j.val), G q.1 := by
    apply Fintype.sum_equiv e
    intro a
    simp only [G, nativeTwirlOuterTapeWord, e, nativeTwirlTapeSplit_prefix]
  rw [hSplit, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [← Finset.smul_sum]
  have hScale : ((1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ (19 - j.val) = (1 / 2 : ℝ) ^ j.val := by
    calc
      _ = (((1 / 2 : ℝ) ^ j.val) * ((1 / 2 : ℝ) ^ (19 - j.val))) * (2 : ℝ) ^ (19 - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat, smul_smul, hScale]
  exact nativeTwirlOuter_average n j b ρ

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNNativeTwirlSubexponential


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket

private theorem cvqcPrivate3_addGateCount {m : ℕ} (a b : Layered m) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem cvqcPrivate3_nativePrefixWord_size (n k : ℕ) (r : Qubits k) :
    numInstr (nativeTwirlPrefixWord n k r) ≤ 7 * k := by
  induction k with
  | zero => simp [nativeTwirlPrefixWord, numInstr]
  | succ k ih =>
    change numInstr ((if r 0 then
      (if h : k < 19 then nativeSourceTwirlWord n ⟨k, h⟩ else []) else []) ++
        nativeTwirlPrefixWord n k (Fin.tail r)) ≤ _
    have hPref := ih (Fin.tail r)
    rw [cvqcPrivate3_addGateCount]
    have hGate : numInstr (if r 0 then
        (if h : k < 19 then nativeSourceTwirlWord n ⟨k, h⟩ else []) else []) ≤ 7 := by
      split
      · split
        · exact nativeSourceTwirlWord_size _ _
        · simp [numInstr]
      · simp [numInstr]
    omega

theorem nativeTwirlOuterWord_size (n : ℕ) (j : Fin 19) (usePauli : Bool) (bits : Qubits j.val) :
    numInstr (nativeTwirlOuterWord n j usePauli bits) ≤ 133 := by
  have hPref := cvqcPrivate3_nativePrefixWord_size n j.val bits
  have hGate := nativeSourceTwirlWord_size n j
  have hj := j.isLt
  rw [nativeTwirlOuterWord, cvqcPrivate3_addGateCount]
  cases usePauli <;> simp [numInstr] at * <;> omega

/-- Local dimensions and instruction counts of the physical retained source
and the distinguisher's continuation. -/
def nativeTwirlLocalSize {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (continuationGates : ℕ) : ℕ :=
  n + first.inW.length + first.outW.length + numInstr first.circ +
    B.outW.length + numInstr B.circ + numInstr prep + parityFactorBudget B + continuationGates

private def cvqcPrivate3_nativeTwirlReplyLen := 2 * Question.frameWidth 9 + 1

private noncomputable def cvqcPrivate3_nativeTwirlSizePolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let ℓ := Polynomial.C cvqcPrivate3_nativeTwirlReplyLen
  let selector := Polynomial.C (152 ^ 58)
  let width := 10 * x + 10
  let response := (x + 1) * (x + 1) * (x * 1902058) + x * (3 + 35 * (126 * (x + 1) + 92)) + x
  2 * (x + 117 + x + width + ℓ) + 4 * x + ℓ + x + x +
    (x + (58 + selector * (6 * (8 * (2 * x) + 2 * x) + 3) + 3) + x + 4) +
    response + 1

private theorem cvqcPrivate3_regularTagWidth_count (n : ℕ) : regularTagWidth n = n + 117 := by
  have h (p k : ℕ) : NativeFiniteChoice.width p k = p + 2 * k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [NativeFiniteChoice.width, ih]; omega
  change NativeFiniteChoice.width (n + 1) 58 = n + 117
  rw [h]

private theorem cvqcPrivate3_nativeDephasingSize_eval_le {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (c : Layered (regularTagWidth n)) {K N m : ℕ}
    (hLocal : nativeTwirlLocalSize first B prep (numInstr c) ≤ m)
    (hK : K ≤ m) (hN : N ≤ m) :
    nativeDephasingPacketSize first B prep c K N cvqcPrivate3_nativeTwirlReplyLen ≤ cvqcPrivate3_nativeTwirlSizePolynomial.eval m := by
  unfold nativeTwirlLocalSize at hLocal
  have hn : n ≤ m := by omega
  have hIn : first.inW.length ≤ m := by omega
  have hOut : first.outW.length ≤ m := by omega
  have hFirst : numInstr first.circ ≤ m := by omega
  have hBOut : B.outW.length ≤ m := by omega
  have hBCirc : numInstr B.circ ≤ m := by omega
  have hPrep : numInstr prep ≤ m := by omega
  have hParity : parityFactorBudget B ≤ m := by omega
  have hC : numInstr c ≤ m := by omega
  have hWidth : NativePacket.width K N first.inW.length ≤ 10 * m + 10 := by
    simp only [NativePacket.width, NativePacket.inputs, NativeProgramInterpreter.width]
    omega
  have hLoad : responseLoadCost first.inW ≤ m * (3 + 35 * (126 * (m + 1) + 92)) :=
    (responseLoadCost_le first.inW).trans (by gcongr)
  unfold nativeDephasingPacketSize cvqcPrivate3_nativeTwirlSizePolynomial
  simp only [cvqcPrivate3_regularTagWidth_count, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  have hWidth₂ : n + 117 + first.outW.length + NativePacket.width K N first.inW.length +
        cvqcPrivate3_nativeTwirlReplyLen ≤ m + 117 + m + (10 * m + 10) + cvqcPrivate3_nativeTwirlReplyLen := by omega
  have hKeys : 2 * (K + N) ≤ 4 * m := by omega
  have hDilation : 6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 3 ≤
      6 * (8 * (2 * m) + 2 * m) + 3 := by omega
  have hResponse : (K + 1) * (N + 1) * (first.inW.length * 1902058) ≤
      (m + 1) * (m + 1) * (m * 1902058) := by gcongr
  have hGroup := Nat.mul_le_mul_left (152 ^ 58) hDilation
  omega

private noncomputable def cvqcPrivate3_nativeTwirlCapsPolynomial (keyCap cipherCap : Polynomial ℕ) : Polynomial ℕ :=
  cvqcPrivate3_nativeTwirlSizePolynomial.comp (Polynomial.X + 160 + keyCap + cipherCap)

private theorem cvqcPrivate3_retainedSourcePacketSize_le {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (anchor : Fin 9) (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (reply : Str) (hReply : reply.length = cvqcPrivate3_nativeTwirlReplyLen) (key cipher : Polynomial ℕ)
    {κ L m : ℕ} (hScale : κ + L ≤ m)
    (hLocal : nativeTwirlLocalSize first B prep (numInstr c) ≤ m + 133) :
    ((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver (key.eval (κ + L))
      (cipher.eval (κ + L)) reply).size ≤ (cvqcPrivate3_nativeTwirlCapsPolynomial key cipher).eval m := by
  let f := Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit ++ c
  let t := m + 160 + key.eval m + cipher.eval m
  have hChart : numInstr retainedDataTagCircuit = 27 := by decide
  have hf : numInstr f = 27 + numInstr c := by
    rw [show f = Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit ++ c from rfl,
      cvqcPrivate3_addGateCount, NativeRoutedLookup.embedCircuit_numInstr, hChart]
  have htLocal : nativeTwirlLocalSize first B prep (numInstr f) ≤ t := by
    unfold nativeTwirlLocalSize at *
    rw [hf]
    unfold t
    omega
  have hKey : key.eval (κ + L) ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
  have hCipher : cipher.eval (κ + L) ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
  have hPacket := nativeDephasingPacket_size_le first B prep anchor f answer 2 false
    (key.eval (κ + L)) (cipher.eval (κ + L)) reply
  rw [hReply] at hPacket
  refine hPacket.trans ((cvqcPrivate3_nativeDephasingSize_eval_le first B prep f htLocal hKey hCipher).trans_eq ?_)
  simp only [cvqcPrivate3_nativeTwirlCapsPolynomial, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, t]

/-- Security and length guarantees for every native packet used by the flag
dephasing proof, at the same security parameter as the physical twirl. -/
def NativeFlagPacketSecurity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (c : Layered (regularTagWidth n)) (η : ℝ) : Prop :=
  ∃ (K N : ℕ) (σ : ℝ),
    (∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N) ∧
    (nativeDephasingPacketSize first B prep c K N (2 * Question.frameWidth 9 + 1) : ℝ) ≤ σ ∧
    ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η

/-- A polynomial security parameter supplies all literal forced-axis source
comparisons, including the twirl prefix before any native continuation. The
same tolerance bounds every native dephasing packet. -/
theorem nativeTwirlForcedResidual_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧
      ∀ (simulation loss : ℝ), 0 ≤ simulation →
        ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
          let κ := μ ^ b
          Real.exp (loss * (μ : ℝ)^2) * (20 * η μ) ≤ Real.exp (-(μ : ℝ)) ∧
          ∀ {n : ℕ} (L : ℕ) (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
            (requested reference : Question 9) (_hRequested : requested.jointSize ≤ 3)
            (_hReference : reference.jointSize ≤ 3)
            (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (m : ℕ),
            nativeTwirlLocalSize first B prep (numInstr c) ≤ m →
            κ + L ≤ m →
            (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
            let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
            (|nativeWordReadout c answer ((sourceDensity requested - sourceDensity reference) +
              ∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val
                (sourceDensity reference - physicalRetainedForcedDensity S κ L first B prep anchor i))| ≤ 20 * η μ) ∧
            NativeFlagPacketSecurity S κ L first B prep c (η μ) := by
  obtain ⟨key, cipher, hCap⟩ := sourcePacketLengths_polynomial hS.1
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  refine ⟨b, η, hb, hη, ?_⟩
  intro simulation loss hSimulation
  let p := cvqcPrivate3_nativeTwirlCapsPolynomial key cipher
  let budget := ((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (simulation + 1)
  obtain ⟨μ₀, hThreshold⟩ := hSecure budget (loss + 20)
  refine ⟨max 1 μ₀, fun μ hμ => ?_⟩
  have hPos : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hPosR : (1 : ℝ) ≤ μ := by exact_mod_cast hPos
  obtain ⟨hAdversary, _, hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  refine ⟨?_, ?_⟩
  · have hTwenty : (20 : ℝ) ≤ Real.exp (20 * (μ : ℝ)^2) := by
      exact (show (20 : ℝ) ≤ 20 * (μ : ℝ)^2 + 1 by nlinarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (loss * (μ : ℝ)^2) * (Real.exp (20 * (μ : ℝ)^2) * η μ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwenty (hη μ).le) (Real.exp_pos _).le
      _ = Real.exp ((loss + 20) * (μ : ℝ)^2) * η μ := by
        rw [← mul_assoc, ← Real.exp_add, add_mul]
      _ ≤ _ := hLoss
  · intro n L first B prep anchor requested reference hRequested hReference c answer m hLocal hScale hm
    let ℓ := Question.frameWidth 9
    have hBound : ((p.eval m : ℕ) : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) :=
      natPolynomial_eval_le_exp p hPos hSimulation hm
    have hFlag : NativeFlagPacketSecurity S (μ ^ b) L first B prep c (η μ) := by
      let K := key.eval (μ ^ b + L)
      let N := cipher.eval (μ ^ b + L)
      let t := m + 160 + key.eval m + cipher.eval m
      have hKey : K ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
      have hCipher : N ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
      have hLocal' : nativeTwirlLocalSize first B prep (numInstr c) ≤ t := hLocal.trans (by dsimp [t]; omega)
      have hBudget := cvqcPrivate3_nativeDephasingSize_eval_le first B prep c hLocal' hKey hCipher
      have hEval : cvqcPrivate3_nativeTwirlSizePolynomial.eval t = p.eval m := by
        simp only [p, cvqcPrivate3_nativeTwirlCapsPolynomial, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_ofNat, t]
      rw [hEval] at hBudget
      exact ⟨K, N, Real.exp (budget * (μ : ℝ)^2), hCap _ _,
        (Nat.cast_le.mpr hBudget).trans hBound, hAdversary L⟩
    refine ⟨?_, hFlag⟩
    have hReply (q r : Question 9) (hq : q.jointSize ≤ 3) (hr : r.jointSize ≤ 3) :
        (true :: q.fixedCode ℓ ++ r.fixedCode ℓ).length = cvqcPrivate3_nativeTwirlReplyLen := by
      simp only [List.length_cons, List.length_append, ℓ, sourceQuestion_frame_length q hq,
        sourceQuestion_frame_length r hr, cvqcPrivate3_nativeTwirlReplyLen]
      omega
    apply nativeTwirlForcedResidual_le S (μ ^ b) L (key.eval (μ ^ b + L)) (cipher.eval (μ ^ b + L))
      first B prep anchor requested reference hRequested hReference c answer (Real.exp (budget * (μ : ℝ)^2))
      (η μ) (hCap (μ ^ b) L) _ _ (hAdversary L)
    · exact (Nat.cast_le.mpr (cvqcPrivate3_retainedSourcePacketSize_le first B prep anchor c answer _
        (hReply requested reference hRequested hReference) key cipher hScale (hLocal.trans (by omega)))).trans hBound
    · intro i axes r coins
      have hAlt : (forcedSourceQuestion i axes).jointSize ≤ 3 := by
        change 0 ≤ 3
        decide
      have hGates := nativeTwirlOuterWord_size n i r coins
      have hLocal' : nativeTwirlLocalSize first B prep (numInstr (nativeTwirlOuterWord n i r coins ++ c)) ≤ m + 133 := by
        rw [cvqcPrivate3_addGateCount]
        unfold nativeTwirlLocalSize at *
        omega
      exact (Nat.cast_le.mpr (cvqcPrivate3_retainedSourcePacketSize_le first B prep anchor _ answer _
        (hReply reference _ hReference hAlt) key cipher hScale hLocal')).trans hBound

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedReplyFiber


set_option autoImplicit false
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open NativePacket (coreWire packetWire withPacket)

/-- The Kraus state of the literal selected encrypted question uses exactly
the two fresh key/encryption coin amplitudes of the compiled experiment. -/
theorem compiledCHSHFirstState_eq_markedReply {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (request : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (seed : RSPAttemptCoins S κ L bits)
    (input : QState n) (reply : Qubits first.outW.length) :
    let width := Question.frameWidth 9
    let q := (rspMarkedFirstQuestion request reference policy).fixedCode width
    let weight := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ width)⁻¹
    compiledCHSHFirstState S κ L width first q input (seed.keygen, seed.encrypt, reply) =
      Complex.ofReal (Real.sqrt weight) • response (some first) (rspMarkedFirstPacket request reference policy seed) input reply := by
  dsimp only
  rfl

/-- A real marked source response can be placed among arbitrary previously
retained wires. On its raw-reply fiber the prover action and the selected
ciphertext are exactly the original fixed-round interface. -/
theorem placedRuntimeMarkedReply_fiber {S : QFHEScheme} {κ L bits n tape m : ℕ}
    (first : RoundStep n) (bank : MessageBank first.inW.length tape)
    (request : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (seed : RSPAttemptCoins S κ L bits)
    (place : Fin (n + tape + first.outW.length) ↪ Fin m) (ambient : QState m) (x : Qubits m)
    (input : QState n) (coins : Qubits tape)
    (hInput : ∀ i, coins (bank.input i) = (padEnc (rspMarkedFirstPacket request reference policy seed)).getD i.val false)
    (hScratch : ∀ j, coins (bank.scratch j) = false)
    (hFiber : ∀ y, ambient (Steane.replaceBits place x y) = withPacket (withPacket input coins) (fun _ => false) y) :
    let point := x ∘ place
    let report := point ∘ packetWire (n + tape) first.outW.length
    let rest := point ∘ coreWire (n + tape) first.outW.length
    runLayered (Steane.embedCircuit place (runtimeRecord first bank)) ambient x =
      withPacket (response (some first) (rspMarkedFirstPacket request reference policy seed) input report) coins rest := by
  rw [Steane.runEmbedded_apply, funext hFiber]
  exact runtimeRecord_fiber first bank _ coins input hInput hScratch _

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentForcedAxes


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Insert the prescribed axis and draw all eight other axes from a
fresh field. The original computation mode and outer reconstruction
axes play no part in this inner question. -/
def independentForcedAxes (i : Fin 19) (fresh : Fin 8 → Axis) : SourceAxisRequest :=
  Fin.insertNth (sourceTwirlCoordinate i).2 (sourceTwirlCoordinate i).1 fresh

theorem independentForcedAxes_coordinate (i : Fin 19) (fresh : Fin 8 → Axis) :
    independentForcedAxes i fresh (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1 := by
  simp [independentForcedAxes]

theorem independentForcedAxes_injective (i : Fin 19) : Function.Injective (independentForcedAxes i) := by
  intro s t h
  have he := congrArg (Fin.removeNth (sourceTwirlCoordinate i).2) h
  simpa only [independentForcedAxes,Fin.removeNth_insertNth] using he

theorem forcedSourceAxes_eq_independent (i : Fin 19) (axes : SourceAxisRequest) :
    forcedSourceAxes i axes = independentForcedAxes i (Fin.removeNth (sourceTwirlCoordinate i).2 axes) := by
  exact (Fin.insertNth_removeNth _ _ _).symm

/-- The exact auxiliary average in the 120-family expansion samples
precisely eight independent axes. The ninth input of the full uniform
axis average is overwritten and sums out. -/
theorem sourceAxisMean_forced_eq_independent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (i : Fin 19) (F : SourceAxisRequest → E) :
    sourceAxisMean (fun W => F (forcedSourceAxes i W)) =
      ((5 : ℝ)^8)⁻¹ • (∑ a : Fin 8 → Axis, F (independentForcedAxes i a)) := by
  let e := Fin.insertNthEquiv (fun _ : Fin 9 => Axis) (sourceTwirlCoordinate i).2
  let g (a : Fin 8 → Axis) := F (independentForcedAxes i a)
  have hCard : (Fintype.card SourceAxisRequest : ℝ) = 5^9 := by
    norm_num [SourceAxisRequest,Axis]
  have hSum : (∑ W : SourceAxisRequest, F (forcedSourceAxes i W)) =
      (Fintype.card Axis : ℝ) • (∑ a, g a) := by
    rw [← e.sum_comp (fun W => F (forcedSourceAxes i W))]
    rw [Fintype.sum_prod_type]
    have h (a : Axis) (v : Fin 8 → Axis) : F (forcedSourceAxes i (e (a,v))) = g v := by
      rw [forcedSourceAxes_eq_independent]
      have hv : Fin.removeNth (sourceTwirlCoordinate i).2 (e (a,v)) = v :=
        Fin.removeNth_insertNth (α := fun _ : Fin 9 => Axis) _ a v
      rw [hv]
    simp only [h,Finset.sum_const,Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [sourceAxisMean,hCard,hSum,smul_smul]
  have h5 : (Fintype.card Axis : ℝ) = 5 := by simp [Axis]
  rw [h5]
  norm_num [g]

/-- The existing tagged-axis residue sampler can be reused with a
separate fresh field. Its eight-axis distribution, before the injective
insertion of the forced coordinate, has the same dyadic TV bound. -/
theorem independentForcedAxes_tv (i : Fin 19) (bits : ℕ) :
    (1 / 2 : ℝ) * (∑ a : Fin 8 → Axis,
      |(Fintype.card {u : Qubits (tagSampleBits bits) //
        independentForcedAxes i (sampleRSPTagAxes bits u) = independentForcedAxes i a} : ℝ) /
          (2 ^ tagSampleBits bits : ℕ) - 1 / Fintype.card (Fin 8 → Axis)|) ≤ ((2 : ℝ)^bits)⁻¹ := by
  have h (a : Fin 8 → Axis) :
      Fintype.card {u : Qubits (tagSampleBits bits) //
        independentForcedAxes i (sampleRSPTagAxes bits u) = independentForcedAxes i a} =
      Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = a} := by
    exact Fintype.card_congr ((Equiv.refl _).subtypeEquiv
      (fun _ => (independentForcedAxes_injective i).eq_iff))
  simp only [h]
  exact sampleRSPTagAxes_tv bits

/-- On a tag-axis forced family, reusing the original computational
request leaves the computation coordinate deterministically Z. This
witness distinguishes that older routing from the prescribed auxiliary
law before any quantum work occurs. -/
theorem reusedComputationalAxes_forced_tag_at_zero (i : Fin 19) (hi : (sourceTwirlCoordinate i).2 ≠ 0)
    (choice : Fin 4) (tags : Fin 8 → Axis) :
    forcedSourceAxes i (rspPreparationAxes .computational choice tags) 0 = Z := by
  rw [forcedSourceAxes,Function.update_of_ne hi.symm,rspPreparationAxes_computation]
  rfl

/-- For a fixed forced-coordinate index, a uniform classical program
emits any readout of the independently chosen inner axes. -/
theorem independentForcedAxes_readout_polytime (i : Fin 19) (read : SourceAxisRequest → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (fresh : Qubits (tagSampleBits bits)),
      f (List.ofFn fresh) = read (independentForcedAxes i (sampleRSPTagAxes bits fresh)) := by
  obtain ⟨f, hf, h⟩ := rspPreparationReadout_polytime .computational 0
    (fun W => read (independentForcedAxes i (Fin.tail W)))
  exact ⟨f,hf,fun bits fresh => h bits fresh⟩

/-- The experiment's plaintext and the axes used to diagnose the raw
reply share the same fresh inner request. The outer axes remain those
of the original request. -/
def independentMarkedAxes (choice : Fin 21) (W : SourceAxisRequest) (fresh : Fin 8 → Axis) : SourceAxisRequest :=
  Fin.cases W (Fin.cases W (fun i : Fin 19 => independentForcedAxes i fresh)) choice

def independentMarkedQuestion (reference : Question 9) (choice : Fin 21)
    (W : SourceAxisRequest) (fresh : Fin 8 → Axis) : Question 9 :=
  if choice = 1 then reference else preparationQuestion 9 (independentMarkedAxes choice W fresh)

theorem independentMarkedQuestion_paired (reference : Question 9) (W : SourceAxisRequest)
    (fresh : Fin 8 → Axis) (f : SourceDefectFamily) :
    independentMarkedQuestion reference (markedPreparationChoice (.paired f)) W fresh =
      f.1.1.elim (preparationQuestion 9 W) (fun i => preparationQuestion 9 (independentForcedAxes i fresh)) := by
  rcases f with ⟨⟨j,b⟩,p⟩
  cases j <;> rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedMessageProgram


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate

/-- The inputs are the original private indexed tape, the current stop
predicate, and the actual mark and family record for this retained slot. -/
def rspMarkedRuntimeInput (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (marked : Bool) (family : Option SourceDefectFamily) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, rspMarkedPolicyWord prior d marked family]

theorem rspMarkedRuntimePacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (rspMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family) =
          tup [tup [sk, rspMarkedFirstPacket A reference (sourceSubstitution prior d marked family) seed], A.secondMessage] := by
  obtain ⟨packet, hPacket, hp⟩ := rspMarkedIndexedRequestPacket_polytime hS reference
  obtain ⟨policy, hPolicy, hs⟩ := rspMarkedRequestPolicy_polytime
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let input (w : Str) := tup [field 0 w, policy (field 1 w)]
  have hInput : PolyTimeComputable input := (hField 0).tup2 (hPolicy.comp (hField 1))
  refine ⟨packet ∘ input, hPacket.comp hInput, ?_⟩
  intro C₀ d κ L bits i prior modes tape marked family hC hd hK
  let original := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let selected := sourceSubstitution prior d marked family
  let flags := rspMarkedPolicyWord prior d marked family
  let w := rspMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family
  have hFirst : field 0 w = original := hRead 0 ![original, flags]
  have hSecond : field 1 w = flags := hRead 1 ![original, flags]
  have hIn : input w = rspMarkedIndexedInput C₀ d κ L bits i modes tape selected := by
    simp only [input, hFirst, hSecond, hs, rspMarkedIndexedInput, original, selected, flags]
  change packet (input w) = _
  rw [hIn]
  exact hp _ _ _ _ _ _ _ _ _ hC hd hK

def rspMarkedRuntimeMessage {S : QFHEScheme} (κ L bits C₀ d round prior : ℕ)
    (modes : List RSPComputationMode) (tape : Str) (reference : Question 9) (marked : Bool)
    (family : Option SourceDefectFamily) : Str :=
  let i := round / 2
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  if round % 2 = 0 then
    rspMarkedFirstPacket A reference (sourceSubstitution prior d marked family) (rspAttemptCoinsAt S κ L bits i tape)
  else A.secondMessage

/-- Project the private key out of the output before driving the
prover's actual input or second question wires. -/
theorem rspMarkedRuntimeMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary (round % 2), rspMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes tape marked family]) =
          rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes tape reference marked family := by
  obtain ⟨pack, hPack, hp⟩ := rspMarkedRuntimePacket_polytime hS reference
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let first := field 1 ∘ field 0 ∘ pack
  let second := field 1 ∘ pack
  let word : Fin 2 → Str → Str := ![first, second]
  have hWord (j : Fin 2) : PolyTimeComputable (word j) := by
    fin_cases j
    · exact (hField 1).comp ((hField 0).comp hPack)
    · exact (hField 1).comp hPack
  obtain ⟨f, hf, h⟩ := finiteProgramChoice_polytime word hWord
  refine ⟨f, hf, ?_⟩
  intro C₀ d κ L bits round prior modes tape marked family hC hd hK
  let i := round / 2
  let w := rspMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family
  let j : Fin 2 := ⟨round % 2, Nat.mod_lt _ (by decide)⟩
  let A := rspIndexedRequest C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := rspMarkedFirstPacket A reference (sourceSubstitution prior d marked family) r
  have hPackEq : pack w = tup [tup [sk, msg], A.secondMessage] := hp C₀ d κ L bits i prior modes tape marked family hC hd hK
  change f (tup [unary j.val, w]) = _
  rw [h]
  by_cases hEven : round % 2 = 0
  · have hZero : j = 0 := Fin.ext hEven
    rw [hZero]
    change field 1 (field 0 (pack w)) = _
    rw [hPackEq, show field 0 (tup [tup [sk, msg], A.secondMessage]) = tup [sk, msg] from hRead 0 ![_, _],
      show field 1 (tup [sk, msg]) = msg from hRead 1 ![_, _]]
    simp only [rspMarkedRuntimeMessage, hEven, if_true]
    rfl
  · have hOdd : j = 1 := Fin.ext (show round % 2 = 1 by omega)
    rw [hOdd]
    change field 1 (pack w) = _
    rw [hPackEq, show field 1 (tup [tup [sk, msg], A.secondMessage]) = A.secondMessage from hRead 1 ![_, _]]
    simp only [rspMarkedRuntimeMessage, hEven, if_false]
    rfl

def rspMarkedRuntimeTemplate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) : Template width :=
  let original := (rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes).map (Sum.map id tape)
  let policy := [Sum.inr budget, Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))
  tuple [literal (unary (round % 2)), tuple [original, policy]]

/-- Reading a symbolic tape after wire placement agrees with reading its original coordinates. -/
theorem instantiate_tape_placement {a b : ℕ} (e : Fin a ↪ Fin b) (x : Qubits b) (w : Template a) :
    instantiate x (w.map (Sum.map id e)) = instantiate (x ∘ e) w := by
  simp only [instantiate, List.map_map]
  apply congrArg (fun f => w.map f)
  funext y
  cases y <;> rfl

theorem rspMarkedRuntimeTemplate_instantiate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (x : Qubits width)
    (f : Option SourceDefectFamily)
    (hBudget : x budget = decide (prior < d))
    (hFamily : ∀ i, x (family i) = decide (sourceDefectFamilyIndex f = i)) :
    instantiate x (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes) =
      tup [unary (round % 2),
        rspMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes (List.ofFn (x ∘ tape)) (x mark) f] := by
  simp only [rspMarkedRuntimeTemplate, instantiate_tuple, List.map_cons, List.map_nil,
    instantiate_literal, instantiate_tape_placement, rspIndexedRequestTemplate_instantiate,
    rspMarkedRuntimeInput, rspMarkedPolicyWord]
  have hFlags : instantiate x
      ([Sum.inr budget, Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))) =
      [decide (prior < d), x mark] ++ List.ofFn (fun i => decide (sourceDefectFamilyIndex f = i)) := by
    simp only [instantiate, List.map_append, List.map_cons, List.map_nil, Sum.elim_inr, hBudget, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    exact funext hFamily
  rw [hFlags]

private theorem cvqcPrivate6_markedPad_length {n : ℕ} (w : Template n) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (pad w).length + 2 = 2 * (w.length + 1)
    omega

private theorem cvqcPrivate6_markedTuple_length {n : ℕ} (w : List (Template n)) :
    (tuple w).length = 2 * (w.map List.length).sum + w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((pad a ++ [Sum.inl false]) ++ tuple w).length =
      2 * (a.length + (w.map List.length).sum) + (w.length + 1)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, cvqcPrivate6_markedPad_length, ih]
    omega

/-- The dynamic request has the original linear-size private input and a
fixed number of additional mark and family controls. -/
theorem rspMarkedRuntimeTemplate_length_le {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) :
    (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length ≤
      40 * (size + C₀ + d + κ + L + bits + round + modes.length) + 640 := by
  simp only [rspMarkedRuntimeTemplate, rspIndexedRequestTemplate, cvqcPrivate6_markedTuple_length,
    List.length_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, List.length_append, List.length_ofFn,
    literal, unary, List.length_replicate, tapeBits, rspModeWord]
  omega

section MarkedMessageCircuit

open Turing BoundedStackExecution E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The actual bounded-stack machine reads the prepared marked controls
and original tape through one physical template. -/
theorem rspMarkedRuntimeMessage_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (tape : Fin size ↪ Fin width) (budget mark : Fin width)
        (family : Fin 121 → Fin width) (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode)
        (x : Qubits width) (selected : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        x budget = decide (prior < d) → (∀ i, x (family i) = decide (sourceDefectFamilyIndex selected = i)) →
        f (instantiate x (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes)) =
          rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
            (List.ofFn (x ∘ tape)) reference (x mark) selected := by
  obtain ⟨f, ⟨M⟩, h⟩ := rspMarkedRuntimeMessage_polytime hS reference
  refine ⟨f, M, ?_⟩
  intro size width tape budget mark family C₀ d κ L bits round prior modes x selected hC hd hK hBudget hFamily
  rw [rspMarkedRuntimeTemplate_instantiate tape budget mark family C₀ d κ L bits round prior modes x selected hBudget hFamily]
  exact h C₀ d κ L bits round prior modes (List.ofFn (x ∘ tape)) (x mark) selected hC hd hK

/-- The chosen public marked message occupies the native output bank;
the original tape and previous report wires remain physical spectators. -/
theorem rspMarkedRuntimeMessageCircuit_basis {f : Str → Str} {S : QFHEScheme} {size width m : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (tape : Fin size ↪ Fin width) (budget mark : Fin width) (family : Fin 121 → Fin width)
    (cap t C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode)
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (selected : Option SourceDefectFamily)
    (hMessage : f (instantiate (x ∘ P.source) (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes)) =
      rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
        (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected)
    (hZero : ∀ j, x (P.work j) = false)
    (hTime : M.time.eval (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length ≤ t)
    (hCap : (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length + t * pushMax M.tm.m ≤ cap) :
    let template := rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes
    ∃ y, runLayered (programCircuit M cap t P template) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range P.work → y j = x j) ∧
      y ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work = paddedBank cap
        (rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
          (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected) := by
  obtain ⟨z, hz, hOut⟩ := programCircuit_basis M cap t P _ x hZero hTime hCap
  refine ⟨Steane.replaceBits P.work x z, hz, fun j hj => Steane.replaceBits_outside _ _ _ _ hj, ?_⟩
  have hRead : Steane.replaceBits P.work x z ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work =
      z ∘ Padded.outputWire M.toTM2ComputableAux cap t := by
    funext j
    exact Steane.replaceBits_inside P.work x z (Padded.outputWire M.toTM2ComputableAux cap t j)
  rw [hRead, hOut, hMessage]

end MarkedMessageCircuit

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedStaticRequest


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- All marks and defect families can be sampled before any interaction.
Only the next retained slot is used by the current request. -/
structure RSPMarkedTape (K : ℕ) where
  marks : Fin K → Bool
  families : Fin K → Option SourceDefectFamily

def RSPMarkedTape.familyAt {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) : Option SourceDefectFamily :=
  if h : kept < K then tape.families ⟨kept, h⟩ else none

def RSPMarkedTape.substitution {K : ℕ} (tape : RSPMarkedTape K) (d kept : ℕ) :
    SourceSubstitution SourceDefectFamily :=
  if kept < K then
    sourceSubstitution (SourceCounters.tapeCount tape.marks kept) d
      (SourceCounters.nextTapeMark tape.marks kept) (tape.familyAt kept)
  else .real

/-- The online kept-prefix summary and the static tape agree on every
successive choice of real, ideal, paired, or empty-family behavior. -/
theorem RSPMarkedTape.substitution_online {round K d : ℕ} (tape : RSPMarkedTape K)
    (old : SourceCounters round K d) (kept : ℕ) (hKept : kept = min K old.keeps.val)
    (hMark : old.marks.val = SourceCounters.tapeCount tape.marks old.keeps.val) :
    tape.substitution d kept =
      if h : old.keeps.val < K then
        sourceSubstitution old.marks.val d (tape.marks ⟨old.keeps.val, h⟩)
          (tape.families ⟨old.keeps.val, h⟩)
      else .real := by
  by_cases h : old.keeps.val < K
  · have he : kept = old.keeps.val := hKept.trans (min_eq_right h.le)
    rw [he]
    simp [RSPMarkedTape.substitution, RSPMarkedTape.familyAt, SourceCounters.nextTapeMark, h, hMark]
  · have he : kept = K := hKept.trans (min_eq_left (Nat.le_of_not_gt h))
    rw [he]
    simp [RSPMarkedTape.substitution, h]

def rspIndexedMarkedKept {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : ℕ :=
  (rspKeptIndices (rspIndexedChoice C₀ K d coins) K i).length

def rspIndexedMarkedMessage (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (originalTape : Str) (reference : Question 9)
    (markedTape : RSPMarkedTape modes.length) : Str :=
  let i := round / 2
  let coins := fun j => rspAttemptCoinsAt S κ L bits j originalTape
  let policy := markedTape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
  let A := rspIndexedRequest C₀ d modes coins i
  if round % 2 = 0 then rspMarkedFirstPacket A reference policy (coins i) else A.secondMessage

/-- The current outgoing packet is a function of private tape and round.
Past decoded G/B and abort records can change the accepted output, but
the fixed-duration message schedule does not read those records. -/
theorem rspIndexedMarkedMessage_online (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (originalTape : Str) (reference : Question 9)
    (markedTape : RSPMarkedTape modes.length) (old : SourceCounters (round / 2) modes.length d)
    (hKept : rspIndexedMarkedKept C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j originalTape) (round / 2) = min modes.length old.keeps.val)
    (hMark : old.marks.val = SourceCounters.tapeCount markedTape.marks old.keeps.val) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j originalTape
    let A := rspIndexedRequest C₀ d modes coins (round / 2)
    let policy := if h : old.keeps.val < modes.length then
      sourceSubstitution old.marks.val d (markedTape.marks ⟨old.keeps.val, h⟩)
        (markedTape.families ⟨old.keeps.val, h⟩)
      else .real
    rspIndexedMarkedMessage S κ L bits C₀ d round modes originalTape reference markedTape =
      if round % 2 = 0 then rspMarkedFirstPacket A reference policy (coins (round / 2)) else A.secondMessage := by
  dsimp only [rspIndexedMarkedMessage]
  rw [markedTape.substitution_online old _ hKept hMark]

/-- The original verifier kept order itself already determines the same
capped prefix length, for every sequence of real raw replies. -/
theorem rspIndexedMarkedKept_length_retained (S : QFHEScheme)
    (κ L bits C₀ d i : ℕ) (modes : List RSPComputationMode)
    (originalTape : Str) (decode : RSPFirstDecoder) (reply : ℕ → Str × Str) :
    (rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j originalTape) reply i).retained.length =
      rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j originalTape) i := by
  simp [rspIndexedLog, rspIndexedMarkedKept]

def RSPMarkedTape.markWord {K : ℕ} (tape : RSPMarkedTape K) : Str := List.ofFn tape.marks

private def cvqcPrivate7_familyFlags (f : Option SourceDefectFamily) : Str :=
  List.ofFn fun i : Fin 121 => decide (sourceDefectFamilyIndex f = i)

def RSPMarkedTape.familyWords {K : ℕ} (tape : RSPMarkedTape K) : List Str :=
  List.ofFn (fun i => cvqcPrivate7_familyFlags (tape.families i)) ++ [cvqcPrivate7_familyFlags none]

theorem RSPMarkedTape.familyWords_read {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) (h : kept ≤ K) :
    let hk : kept < tape.familyWords.length := by simp [RSPMarkedTape.familyWords]; omega
    tape.familyWords[kept]'hk = cvqcPrivate7_familyFlags (tape.familyAt kept) := by
  dsimp only
  by_cases hk : kept < K
  · have hi : kept < (List.ofFn (fun i => cvqcPrivate7_familyFlags (tape.families i))).length := by simpa using hk
    simp only [RSPMarkedTape.familyWords, List.getElem_append_left hi, List.getElem_ofFn, RSPMarkedTape.familyAt, dif_pos hk]
  · have he : kept = K := by omega
    subst kept
    simp [RSPMarkedTape.familyWords, RSPMarkedTape.familyAt, List.getElem_append_right]

theorem RSPMarkedTape.markWord_read {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) :
    tape.markWord.getD kept false = SourceCounters.nextTapeMark tape.marks kept := by
  by_cases h : kept < K
  · have hi : kept < tape.markWord.length := by simpa only [RSPMarkedTape.markWord, List.length_ofFn] using h
    rw [List.getD_eq_getElem _ _ hi]
    simp only [RSPMarkedTape.markWord, List.getElem_ofFn, SourceCounters.nextTapeMark, dif_pos h]
  · have hi : tape.markWord.length ≤ kept := by
      simpa only [RSPMarkedTape.markWord, List.length_ofFn] using Nat.le_of_not_gt h
    rw [List.getD_eq_default _ _ hi]
    simp only [SourceCounters.nextTapeMark, dif_neg h]

theorem RSPMarkedTape.markWord_count {K : ℕ} (tape : RSPMarkedTape K) (kept : ℕ) :
    (tape.markWord.take kept).count true = SourceCounters.tapeCount tape.marks kept := by
  induction kept with
  | zero => simp [SourceCounters.tapeCount_zero]
  | succ kept ih =>
    rw [SourceCounters.tapeCount_succ, ← ih]
    by_cases hi : kept < tape.markWord.length
    · rw [List.take_succ_eq_append_getElem hi, List.count_append,
        ← tape.markWord_read, List.getD_eq_getElem _ _ hi]
      cases tape.markWord[kept] <;> rfl
    · have h₁ : tape.markWord.length ≤ kept := Nat.le_of_not_gt hi
      have h₂ : tape.markWord.length ≤ kept + 1 := h₁.trans (Nat.le_succ _)
      rw [List.take_of_length_le h₁, List.take_of_length_le h₂, ← tape.markWord_read, List.getD_eq_default _ _ h₁]
      rfl

private def cvqcPrivate7_crossedBudget (kept K seen d : ℕ) : Bool := decide (kept < K ∧ seen < d)

private theorem cvqcPrivate7_crossedBudget_program :
    HasProgram (fun a : Fin 4 → ℕ => (cvqcPrivate7_crossedBudget (a 0) (a 1) (a 2) (a 3)).toNat) := by
  have h := ifLt (argument (0 : Fin 4)) (argument 1)
    (ifLt (argument 2) (argument 3) (constant 1) (constant 0)) (constant 0)
  convert h using 1
  funext a
  by_cases h₁ : a 0 < a 1 <;> by_cases h₂ : a 2 < a 3 <;> simp [cvqcPrivate7_crossedBudget, h₁, h₂]

def rspIndexedMarkedStaticInput (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (originalTape : Str) (aux : RSPMarkedTape modes.length) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits (round / 2) modes originalTape, aux.markWord,
    tup aux.familyWords, unary modes.length, unary d, unary (round % 2)]

/-- Prepare the indexed request and its policy word entirely from the
protected tape. This packing is shared by the original runtime message
program and the one with independently sampled forced axes. -/
theorem rspIndexedMarkedStaticPacking_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ pack : Str → Str, PolyTimeComputable pack ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (originalTape : Str)
        (aux : RSPMarkedTape modes.length), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let i := round / 2
        let nKeep := rspIndexedMarkedKept C₀ modes.length d
          (fun j => rspAttemptCoinsAt S κ L bits j originalTape) i
        let prior := if nKeep < modes.length then SourceCounters.tapeCount aux.marks nKeep else d
        pack (rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux) =
          tup [unary (round % 2), rspMarkedRuntimeInput C₀ d κ L bits i prior modes originalTape
            (SourceCounters.nextTapeMark aux.marks nKeep) (aux.familyAt nKeep)] := by
  obtain ⟨count, hCount, hCountEq⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨take, hTake, hTakeEq⟩ := takePrefix_polytime
  obtain ⟨budget, hBudget, hBudgetEq⟩ := cvqcPrivate7_crossedBudget_program
  obtain ⟨slot, hSlot, hSlotEq⟩ := rspMarkedSlot_polytime hCount
  obtain ⟨read, hRead, hReadEq⟩ := RSPTapeField.read_polytime
  let readBool (w : Str) := [w.getD 0 false]
  obtain ⟨bit, hBit, hBitEq⟩ := FiniteStateReadout.bounded_polytime 1 readBool
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  obtain ⟨getRow, hGetRow, hGetRowEq⟩ := tupField_polytime (0 : Fin 2)
  let row := getRow ∘ field 0
  have hRow := hGetRow.comp (hField 0)
  let kept := count ∘ row
  have hKept := hCount.comp hRow
  let markPrefix (w : Str) := take (tup [kept w, field 1 w])
  have hPrefix := hTake.comp (hKept.tup2 (hField 1))
  let tally := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hTally : PolyTimeComputable tally := StringTransducers.rewriteBits_polytime ..
  have hTallyEq (w : Str) : tally w = unary (w.count true) := by
    induction w with
    | nil => rfl
    | cons b tl ih => cases b <;> simp_all [tally, StringTransducers.rewriteBits, unary, List.replicate_succ]
  let seen := tally ∘ markPrefix
  let budgetArgs (w : Str) := tup [kept w, field 3 w, seen w, field 4 w]
  have hBudgetArgs : PolyTimeComputable budgetArgs := by
    apply tuple_polytime [kept, field 3, seen, field 4]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hKept
    · exact hField 3
    · exact hTally.comp hPrefix
    · exact hField 4
  let live := bit ∘ budget ∘ budgetArgs
  have hLive := hBit.comp (hBudget.comp hBudgetArgs)
  let frame := TicketWordAssembly.affineField 1 0
  let wrap := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let nextMark (w : Str) := read (frame (kept w) ++ wrap (field 1 w))
  have hNext := hRead.comp (((TicketWordAssembly.affineField_polytime 1 0).comp hKept).append (hWrap.comp (hField 1)))
  let nextFamily (w : Str) := slot (tup [row w, field 2 w])
  have hNextFamily := hSlot.comp (hRow.tup2 (hField 2))
  let controls (w : Str) := live w ++ nextMark w ++ nextFamily w
  have hControls := (hLive.append hNext).append hNextFamily
  let packed (w : Str) := tup [field 5 w, tup [field 0 w, controls w]]
  have hPack := (hField 5).tup2 ((hField 0).tup2 hControls)
  refine ⟨packed, hPack, ?_⟩
  intro C₀ d κ L bits round modes originalTape aux hC hd hK
  let i := round / 2
  let r := tup [rspReplayHeader C₀ modes.length d κ L bits originalTape, unary i]
  let original := rspIndexedRequestInput C₀ d κ L bits i modes originalTape
  let nKeep := rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j originalTape) i
  let prior := SourceCounters.tapeCount aux.marks nKeep
  let mark := SourceCounters.nextTapeMark aux.marks nKeep
  let selected := aux.familyAt nKeep
  let w := rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux
  let fields : Fin 6 → Str := ![original, aux.markWord, tup aux.familyWords, unary modes.length, unary d, unary (round % 2)]
  have hGet (k : Fin 6) : field k w = fields k := hF k fields
  have hR : row w = r := by
    change getRow (field 0 w) = _
    rw [hGet]
    exact hGetRowEq ![r, rspModeWord modes]
  have hKeepR : count r = unary nKeep := hCountEq C₀ modes.length d κ L bits i originalTape hC hd hK
  have hKeepEq : kept w = unary nKeep := by
    change count (row w) = _
    rw [hR, hKeepR]
  have hCountLe : nKeep ≤ modes.length := by
    dsimp only [nKeep, rspIndexedMarkedKept]
    rw [rspKeptIndices_count]
    exact min_le_left ..
  have hSeen : seen w = unary prior := by
    change tally (take (tup [kept w, field 1 w])) = _
    rw [hKeepEq, hGet]
    change tally (take (tup [unary nKeep, aux.markWord])) = _
    rw [hTakeEq, hTallyEq, aux.markWord_count]
  have hReadBudget : budget (budgetArgs w) = unary (cvqcPrivate7_crossedBudget nKeep modes.length prior d).toNat := by
    simp only [budgetArgs, hKeepEq, hGet, hSeen]
    exact hBudgetEq ![nKeep, modes.length, prior, d]
  have hLiveEq : live w = [cvqcPrivate7_crossedBudget nKeep modes.length prior d] := by
    change bit (budget (budgetArgs w)) = _
    rw [hReadBudget]
    cases h : cvqcPrivate7_crossedBudget nKeep modes.length prior d <;>
      rw [hBitEq _ (by simp [unary])] <;> rfl
  have hMarkEq : nextMark w = [mark] := by
    unfold nextMark
    rw [hKeepEq, hGet]
    change read (frame (unary nKeep) ++ wrap aux.markWord) = _
    rw [show frame (unary nKeep) = encNat nKeep by simp [frame, TicketWordAssembly.affineField_spec],
      show wrap aux.markWord = encNat 1 ++ aux.markWord by simp [wrap, StringTransducers.rewriteBits], hReadEq]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.add_zero, aux.markWord_read]
    rfl
  have hFamilyEq : nextFamily w = cvqcPrivate7_familyFlags selected := by
    unfold nextFamily
    rw [hR, hGet]
    change slot (tup [r, tup aux.familyWords]) = _
    have hIn : nKeep < aux.familyWords.length := by
      simpa [RSPMarkedTape.familyWords] using Nat.lt_succ_of_le hCountLe
    rw [hSlotEq r aux.familyWords nKeep hKeepR hIn]
    exact aux.familyWords_read nKeep hCountLe
  let virtualPrior := if nKeep < modes.length then prior else d
  have hFlags : controls w = rspMarkedPolicyWord virtualPrior d mark selected := by
    change live w ++ nextMark w ++ nextFamily w = _
    rw [hLiveEq, hMarkEq, hFamilyEq]
    change [cvqcPrivate7_crossedBudget nKeep modes.length prior d, mark] ++ cvqcPrivate7_familyFlags selected =
      [decide (virtualPrior < d), mark] ++ cvqcPrivate7_familyFlags selected
    congr 1
    by_cases h : nKeep < modes.length <;> simp [cvqcPrivate7_crossedBudget, virtualPrior, h]
  have hIn : packed w = tup [unary (round % 2), rspMarkedRuntimeInput C₀ d κ L bits i virtualPrior modes originalTape mark selected] := by
    simp only [packed, hGet, hFlags, rspMarkedRuntimeInput]
    rfl
  exact hIn

/-- The padded policy for the complete fixed source run participates in
exactly the original marked substitution, even after the bank is full. -/
theorem RSPMarkedTape.substitution_eq_static {K : ℕ} (aux : RSPMarkedTape K) (d kept : ℕ) :
    let prior := if kept < K then SourceCounters.tapeCount aux.marks kept else d
    sourceSubstitution prior d (SourceCounters.nextTapeMark aux.marks kept) (aux.familyAt kept) =
      aux.substitution d kept := by
  intro prior
  by_cases h : kept < K <;> simp [RSPMarkedTape.substitution,prior,h,sourceSubstitution]

/-- Every public request in the original marked experiment can be
computed from the tape before the first prover response. -/
theorem rspIndexedMarkedStaticMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (originalTape : Str)
        (aux : RSPMarkedTape modes.length), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux) =
          rspIndexedMarkedMessage S κ L bits C₀ d round modes originalTape reference aux := by
  obtain ⟨pack,hPack,hPacked⟩ := rspIndexedMarkedStaticPacking_polytime hS
  obtain ⟨emit,hEmit,hEmitEq⟩ := rspMarkedRuntimeMessage_polytime hS reference
  refine ⟨emit ∘ pack,hEmit.comp hPack,?_⟩
  intro C₀ d κ L bits round modes originalTape aux hC hd hK
  change emit (pack (rspIndexedMarkedStaticInput C₀ d κ L bits round modes originalTape aux)) = _
  rw [hPacked C₀ d κ L bits round modes originalTape aux hC hd hK,hEmitEq _ _ _ _ _ _ _ _ _ _ _ hC hd hK]
  simp only [rspMarkedRuntimeMessage,rspIndexedMarkedMessage,aux.substitution_eq_static]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPNativeMarkedStaticTape


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate NativeFixedTranscript
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A physical private tape carries the original fair wire array and all
presampled mark and one-hot family records. -/
structure NativeMarkedTapeLayout (size K width : ℕ) where
  original : Fin size ↪ Fin width
  mark : Fin K → Fin width
  family : Fin K → Fin 121 → Fin width

/-- Read the physical native mark and one-hot family bank. The decoder
also has a value on unused basis configurations. -/
def NativeMarkedTapeLayout.read {size K width : ℕ} (A : NativeMarkedTapeLayout size K width)
    (x : Qubits width) : RSPMarkedTape K where
  marks i := x (A.mark i)
  families i := match (List.ofFn (id : Fin 121 → Fin 121)).find? (fun j => x (A.family i j)) with
    | none => none
    | some j => sourceDefectFamilyIndex.symm j

theorem NativeMarkedTapeLayout.read_eq {size K width : ℕ} (A : NativeMarkedTapeLayout size K width)
    (x : Qubits width) (aux : RSPMarkedTape K)
    (hMark : ∀ i, x (A.mark i) = aux.marks i)
    (hFamily : ∀ i j, x (A.family i j) = decide (sourceDefectFamilyIndex (aux.families i) = j)) :
    A.read x = aux := by
  have hDraw (i : Fin K) :
      (List.ofFn (id : Fin 121 → Fin 121)).find? (fun j => x (A.family i j)) =
        some (sourceDefectFamilyIndex (aux.families i)) := by
    apply (List.find?_ofFn_eq_some_of_injective (f := id) (p := fun j => x (A.family i j))
      (i := sourceDefectFamilyIndex (aux.families i)) Function.injective_id).mpr
    refine ⟨?_,?_⟩
    · simp only [id,hFamily,decide_true]
    · intro j hj
      have hNe : sourceDefectFamilyIndex (aux.families i) ≠ j := fun h => lt_irrefl _ (h ▸ hj)
      simp [hFamily,hNe]
  have hF (i : Fin K) : (A.read x).families i = aux.families i := by
    simp only [NativeMarkedTapeLayout.read,hDraw,Equiv.symm_apply_apply]
  cases aux
  exact congrArg₂ RSPMarkedTape.mk (funext hMark) (funext hF)

theorem NativeMarkedTapeLayout.read_congr {size K width : ℕ} (A : NativeMarkedTapeLayout size K width)
    (x y : Qubits width) (hMark : ∀ i, x (A.mark i) = y (A.mark i))
    (hFamily : ∀ i j, x (A.family i j) = y (A.family i j)) : A.read x = A.read y := by
  refine congrArg₂ RSPMarkedTape.mk (funext hMark) (funext fun i => ?_)
  have hRow : (fun j => x (A.family i j)) = fun j => y (A.family i j) := funext (hFamily i)
  simp only [hRow]

def rspMarkedStaticTemplate {size width : ℕ} (C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width) : Template width :=
  let original := (rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes).map (Sum.map id A.original)
  let marks := List.ofFn fun i => Sum.inr (A.mark i)
  let rows := List.ofFn (fun i => List.ofFn (fun j => Sum.inr (A.family i j))) ++
    [literal (List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex none = j))]
  tuple [original, marks, tuple rows, literal (unary modes.length), literal (unary d), literal (unary (round % 2))]

private theorem cvqcPrivate8_placed_input {a b : ℕ} (e : Fin a ↪ Fin b) (x : Qubits b) (w : Template a) :
    instantiate x (w.map (Sum.map id e)) = instantiate (x ∘ e) w := by
  simp only [instantiate, List.map_map]
  apply congrArg (fun f => w.map f)
  funext y
  cases y <;> rfl

theorem rspMarkedStaticTemplate_instantiate {size width : ℕ} (C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (x : Qubits width) (aux : RSPMarkedTape modes.length)
    (hMarks : ∀ i, x (A.mark i) = aux.marks i)
    (hFamilies : ∀ i j, x (A.family i j) = decide (sourceDefectFamilyIndex (aux.families i) = j)) :
    instantiate x (rspMarkedStaticTemplate C₀ d κ L bits round modes A) =
      rspIndexedMarkedStaticInput C₀ d κ L bits round modes (List.ofFn (x ∘ A.original)) aux := by
  have hReadMarks : instantiate x (List.ofFn (fun i => Sum.inr (A.mark i))) = aux.markWord := by
    rw [instantiate, List.map_ofFn]
    exact congrArg List.ofFn (funext hMarks)
  have hRead (i : Fin modes.length) : instantiate x (List.ofFn (fun j => Sum.inr (A.family i j))) =
      List.ofFn (fun j => decide (sourceDefectFamilyIndex (aux.families i) = j)) := by
    rw [instantiate, List.map_ofFn]
    exact congrArg List.ofFn (funext (hFamilies i))
  simp only [rspMarkedStaticTemplate, instantiate_tuple, List.map_cons, List.map_nil,
    instantiate_literal, cvqcPrivate8_placed_input, rspIndexedRequestTemplate_instantiate, hReadMarks,
    List.map_append, List.map_ofFn, Function.comp_def, hRead, rspIndexedMarkedStaticInput]
  rfl

/-- The same stack program produces every public request from the
pre-sampled marked tape. It needs no private raw-reply input. -/
theorem rspMarkedStaticTape_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
        (A : NativeMarkedTapeLayout size modes.length width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ i, x (A.mark i) = aux.marks i) →
        (∀ i j, x (A.family i j) = decide (sourceDefectFamilyIndex (aux.families i) = j)) →
        f (instantiate x (rspMarkedStaticTemplate C₀ d κ L bits round modes A)) =
          rspIndexedMarkedMessage S κ L bits C₀ d round modes (List.ofFn (x ∘ A.original)) reference aux := by
  obtain ⟨f, ⟨M⟩, hf⟩ := rspIndexedMarkedStaticMessage_polytime hS reference
  refine ⟨f, M, ?_⟩
  intro size width C₀ d κ L bits round modes A x aux hC hd hK hm hF
  rw [rspMarkedStaticTemplate_instantiate C₀ d κ L bits round modes A x aux hm hF]
  exact hf C₀ d κ L bits round modes (List.ofFn (x ∘ A.original)) aux hC hd hK

/-- Prepare a separate actual message output bank for every round.
A coherent tape can drive these circuits before any prover response. -/
theorem rspMarkedStaticMessageTape_basis {S : QFHEScheme} {f : Str → Str} {size width m rounds : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (P : ProgramListLayout m width rounds (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (aux : RSPMarkedTape modes.length)
    (hMessage : ∀ i : Fin rounds,
      f (instantiate (x ∘ P.source) (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A)) =
        rspIndexedMarkedMessage S κ L bits C₀ d i.val modes (List.ofFn (x ∘ P.source ∘ A.original)) reference aux)
    (hZero : ∀ i j, x ((P.slot i).work j) = false)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length + t * pushMax M.tm.m ≤ cap) :
    let W := fun i : Fin rounds => rspMarkedStaticTemplate C₀ d κ L bits i.val modes A
    ∃ y, runLayered (programListCircuit M cap t P W) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range P.workspace → y j = x j) ∧
      ∀ i : Fin rounds, y ∘ readyOutput M cap t P i = paddedBank cap
        (rspIndexedMarkedMessage S κ L bits C₀ d i.val modes (List.ofFn (x ∘ P.source ∘ A.original)) reference aux) := by
  obtain ⟨y, hy, hOff, hRead⟩ := programListCircuit_basis M cap t P _ x hZero hTime hCap
  exact ⟨y, hy, hOff, fun i => (hRead i).trans (congrArg (paddedBank cap) (hMessage i))⟩

/-- The presampled marked output banks can drive all marked prover rounds
through the original wire-loading interface. -/
theorem rspMarkedStaticMessageTape_runtimeReady {S : QFHEScheme} {f : Str → Str}
    {size width m rounds : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (layout : ProgramListLayout m width rounds (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (aux : RSPMarkedTape modes.length)
    (P : Prover) (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length m)
    (hPorts : ∀ i : Fin P.steps.length, ∀ hi : i.val < rounds, ∀ j : Fin P.steps[i.val].inW.length,
      ∃ hj : j.val < 2 * cap, (bank i).input j = readyOutput M cap t layout ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (hApart : ∀ i j, (bank i).scratch j ∉ Set.range layout.workspace)
    (hScratch : ∀ i j, x ((bank i).scratch j) = false)
    (hMessage : ∀ i : Fin rounds,
      f (instantiate (x ∘ layout.source) (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A)) =
        rspIndexedMarkedMessage S κ L bits C₀ d i.val modes (List.ofFn (x ∘ layout.source ∘ A.original)) reference aux)
    (hZero : ∀ i j, x ((layout.slot i).work j) = false)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length + t * pushMax M.tm.m ≤ cap) :
    let W := fun i : Fin rounds => rspMarkedStaticTemplate C₀ d κ L bits i.val modes A
    ∃ y, runLayered (programListCircuit M cap t layout W) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
      RuntimeReady P bank y (fun i => rspIndexedMarkedMessage S κ L bits C₀ d i modes
        (List.ofFn (x ∘ layout.source ∘ A.original)) reference aux) rounds := by
  obtain ⟨y, hy, hOff, hOut⟩ := rspMarkedStaticMessageTape_basis M cap t C₀ d κ L bits modes A
    layout reference x aux hMessage hZero hTime hCap
  refine ⟨y, hy, hOff, ?_⟩
  intro i hi
  constructor
  · intro j
    obtain ⟨hj, hLoc⟩ := hPorts i hi j
    rw [hLoc]
    exact congrFun (hOut ⟨i.val, hi⟩) ⟨j.val, hj⟩
  · intro j
    exact (hOff ((bank i).scratch j) (hApart i j)).trans (hScratch i j)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTicketSchedule


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate HNTest

def MarkFamilySlot.ready {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n) : Prop :=
  x L.zero = false ∧ x L.family.zero = false ∧
    restrictBasis L.mark x bits = false ∧
    (∀ j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis L.mark x j = false) ∧
    (∀ i, restrictBasis (L.family.comp i) x bits = false) ∧
    ∀ i j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis (L.family.comp i) x j = false

def MarkFamilySlot.tickets {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n) : Fin (2^bits) × Fin (2^bits) :=
  (readTicket bits L.mark x,readTicket bits (L.family.comp 0) x)

theorem placedSlot_input_congr {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (x y : Qubits n) (h : ∀ j ∈ Set.range e, x j = y j) :
    let L := MarkFamilySlot.placed bits e
    (L.ready x ↔ L.ready y) ∧ L.tickets x = L.tickets y := by
  intro L
  have hBasis {k : ℕ} (w : Fin k ↪ Fin n) (hw : ∀ j, w j ∈ Set.range e) :
      restrictBasis w x = restrictBasis w y := by
    funext j
    unfold restrictBasis
    split
    · exact h _ (hw _)
    · rfl
  have hm : restrictBasis L.mark x = restrictBasis L.mark y :=
    hBasis _ (MarkFamilySlot.placed_mark_mem e)
  have hf (i : Fin 121) : restrictBasis (L.family.comp i) x = restrictBasis (L.family.comp i) y :=
    hBasis _ (MarkFamilySlot.placed_family_mem e i)
  have hz : x L.zero = y L.zero := h _ (MarkFamilySlot.placed_zero_mem e)
  have hzf : x L.family.zero = y L.family.zero := h _ (MarkFamilySlot.placed_familyZero_mem e)
  refine ⟨?_,?_⟩
  · simp only [MarkFamilySlot.ready,hz,hzf,hm,hf]
  · unfold MarkFamilySlot.tickets readTicket
    rw [hm,hf]

/-- The power-of-two ticket banks of distinct retained slots are
addressed separately in the marked experiment's private tape. -/
def markedTicketSlotPlace {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin K) : Fin (MarkFamilySlot.width bits) ↪ Fin n :=
  ⟨fun j => bank (i,j),fun _ _ h => congrArg Prod.snd (bank.injective h)⟩

def markedTicketSlot {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin K) : MarkFamilySlot bits n :=
  MarkFamilySlot.placed bits (markedTicketSlotPlace bank i)

private theorem cvqcPrivate9_markedTicketSlots_disjoint {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i j : Fin K) (hij : i ≠ j) :
    Disjoint (Set.range (markedTicketSlotPlace bank i)) (Set.range (markedTicketSlotPlace bank j)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a,ha⟩ ⟨b,hb⟩
  exact hij (congrArg Prod.fst (bank.injective (ha.trans hb.symm)))

def markedTicketTapeCircuit {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (d : ℕ) : Layered n :=
  (List.finRange K).flatMap fun i => (markedTicketSlot bank i).circuit K d

/-- All the original mark/family comparators together write the product
ticket tape while preserving the original private source setup and
every coordinate outside those allocated private blocks. -/
theorem markedTicketTapeCircuit_basis {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (d : ℕ) (hd : d ≤ K) (x : Qubits n) (hReady : ∀ i, (markedTicketSlot bank i).ready x) :
    let slot := markedTicketSlot bank
    let draw (i : Fin K) := nativeSourceTicketDraw K d (2^bits) ((slot i).tickets x)
    ∃ y, runLayered (markedTicketTapeCircuit bank d) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ i, y ((slot i).markRead) = (draw i).1) ∧
      (∀ i j, y ((slot i).familyRead j) = decide (sourceDefectFamilyIndex (draw i).2 = j)) ∧
      (∀ i, (slot i).tickets y = (slot i).tickets x) ∧
      ∀ j, j ∉ Set.range bank → y j = x j := by
  intro slot draw
  let block := markedTicketSlotPlace bank
  let Body (order : List (Fin K)) := order.flatMap fun i => (slot i).circuit K d
  let read (x : Qubits n) (i : Fin K) := nativeSourceTicketDraw K d (2^bits) ((slot i).tickets x)
  have hRun (order : List (Fin K)) (hOrder : order.Nodup) (u : Qubits n)
      (hLocal : ∀ i ∈ order, (slot i).ready u) :
      ∃ y, runLayered (Body order) (basisAmplitudes u) = basisAmplitudes y ∧
        (∀ i ∈ order, y ((slot i).markRead) = (read u i).1) ∧
        (∀ i ∈ order, ∀ j, y ((slot i).familyRead j) = decide (sourceDefectFamilyIndex (read u i).2 = j)) ∧
        (∀ i, (slot i).tickets y = (slot i).tickets u) ∧
        (∀ j, (∀ i ∈ order, j ∉ Set.range (block i)) → y j = u j) := by
    induction order generalizing u with
    | nil => exact ⟨u,rfl,by simp,by simp,fun _ => rfl,fun _ _ => rfl⟩
    | cons i rest ih =>
      obtain ⟨hz,hfz,hm,hm',hf,hf'⟩ := hLocal i (List.mem_cons_self ..)
      obtain ⟨z,hzCircuit,hzMark,hzFamily,hzM,hzF,hzOff⟩ :=
        (slot i).circuit_basis K d hd u hz hfz hm hm' hf hf'
      have hzBlock (j : Fin n) (hj : j ∉ Set.range (block i)) : z j = u j :=
        hzOff j (fun k h => hj (h ▸ MarkFamilySlot.placed_mark_mem (block i) k))
          (fun f k h => hj (h ▸ MarkFamilySlot.placed_family_mem (block i) f k))
      have hzOther (j : Fin K) (hj : j ≠ i) :
          ((slot j).ready z ↔ (slot j).ready u) ∧ (slot j).tickets z = (slot j).tickets u :=
        placedSlot_input_congr (block j) z u (fun w hw =>
          hzBlock w (fun he => Set.disjoint_left.mp (cvqcPrivate9_markedTicketSlots_disjoint bank j i hj) hw he))
      have hzTickets (j : Fin K) : (slot j).tickets z = (slot j).tickets u := by
        by_cases hji : j = i
        · subst j
          have hRead (e : Fin (3*(bits+1)+3) ↪ Fin n)
              (he : ∀ t : Fin bits, z (e ⟨t.val,by omega⟩) = u (e ⟨t.val,by omega⟩)) :
              readTicket bits e z = readTicket bits e u := by
            apply congrArg (ticketOfBits bits)
            funext t
            have hp : t.val < 3*(bits+1)+3 := by omega
            simp only [restrictBasis,dif_pos hp]
            exact he t
          exact Prod.ext (hRead _ (congrFun hzM)) (hRead _ (congrFun hzF))
        · exact (hzOther j hji).2
      obtain ⟨y,hy,hMark,hFamily,hTickets,hOff⟩ := ih (List.nodup_cons.mp hOrder).2 z
        (fun j hj => (hzOther j (fun he => (List.nodup_cons.mp hOrder).1 (he ▸ hj))).1.mpr
          (hLocal j (List.mem_cons_of_mem _ hj)))
      have hyBlock (j : Fin n) (hj : j ∈ Set.range (block i)) : y j = z j := by
        apply hOff j
        intro k hk
        have hne : i ≠ k := fun he => (List.nodup_cons.mp hOrder).1 (he.symm ▸ hk)
        exact fun h => Set.disjoint_left.mp (cvqcPrivate9_markedTicketSlots_disjoint bank i k hne) hj h
      refine ⟨y,?_,?_,?_,fun j => (hTickets j).trans (hzTickets j),?_⟩
      · change runLayered ((slot i).circuit K d ++ Body rest) (basisAmplitudes u) = _
        rw [show ∀ (c e : Layered n) ψ, runLayered (c++e) ψ = runLayered e (runLayered c ψ) from fun _ _ _ => List.foldl_append ..,
          hzCircuit,hy]
      · intro j hj
        rcases List.mem_cons.mp hj with he | hj
        · subst j
          exact (hyBlock _ (MarkFamilySlot.placed_mark_mem (block i) _)).trans hzMark
        · have hs : (read z j).1 = (read u j).1 :=
            congrArg (fun q => (nativeSourceTicketDraw K d (2^bits) q).1) (hzTickets j)
          exact (hMark j hj).trans hs
      · intro j hj f
        rcases List.mem_cons.mp hj with he | hj
        · subst j
          exact (hyBlock _ (MarkFamilySlot.placed_family_mem (block i) f _)).trans (hzFamily f)
        · have hs : decide (sourceDefectFamilyIndex (read z j).2 = f) =
              decide (sourceDefectFamilyIndex (read u j).2 = f) :=
            congrArg (fun q => decide (sourceDefectFamilyIndex (nativeSourceTicketDraw K d (2^bits) q).2 = f))
              (hzTickets j)
          exact (hFamily j hj f).trans hs
      · intro j hj
        exact (hOff j (fun k hk => hj k (List.mem_cons_of_mem _ hk))).trans (hzBlock j (hj i (List.mem_cons_self ..)))
  obtain ⟨y,hy,hMark,hFamily,hTickets,hOff⟩ :=
    hRun (List.finRange K) (List.nodup_finRange K) x (fun i _ => hReady i)
  refine ⟨y,hy,fun i => hMark i (List.mem_finRange i),fun i => hFamily i (List.mem_finRange i),hTickets,?_⟩
  intro j hj
  exact hOff j (fun i _ h => hj (by obtain ⟨k,hk⟩ := h; exact ⟨(i,k),hk⟩))

/-- Expose the sampled mark and family outputs to the exact original
message, diagnosis, continuation and counter programs. -/
def markedTicketMarkBank {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    Fin K ↪ Fin n where
  toFun i := (markedTicketSlot bank i).markRead
  inj' := by
    intro i j h
    obtain ⟨a,ha⟩ := MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank i) _
    obtain ⟨b,hb⟩ := MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank j) _
    exact congrArg Prod.fst (bank.injective (ha.trans (h.trans hb.symm)))

def markedTicketFamilyBank {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    Fin K × Fin 121 ↪ Fin n where
  toFun p := (markedTicketSlot bank p.1).familyRead p.2
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨r,hr⟩ := MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank i) a _
    obtain ⟨s,hs⟩ := MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank j) b _
    have hi : i = j := congrArg Prod.fst (bank.injective (hr.trans (h.trans hs.symm)))
    subst j
    exact congrArg (Prod.mk i) ((markedTicketSlot bank i).familyRead.injective h)

def markedTicketTapeLayout {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (original : Fin size ↪ Fin n) : NativeMarkedTapeLayout size K n where
  original := original
  mark i := (markedTicketSlot bank i).markRead
  family i j := (markedTicketSlot bank i).familyRead j

theorem markedTicketTapeCircuit_reads {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (original : Fin size ↪ Fin n) (hOff : ∀ j, original j ∉ Set.range bank)
    (d : ℕ) (hd : d ≤ K) (x : Qubits n) (hReady : ∀ i, (markedTicketSlot bank i).ready x) :
    let layout := markedTicketTapeLayout bank original
    let draw (i : Fin K) := nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets x)
    let tape : RSPMarkedTape K := ⟨fun i => (draw i).1,fun i => (draw i).2⟩
    ∃ y, runLayered (markedTicketTapeCircuit bank d) (basisAmplitudes x) = basisAmplitudes y ∧
      y ∘ original = x ∘ original ∧ layout.read y = tape ∧
      (∀ i j, y (layout.family i j) = decide (sourceDefectFamilyIndex (tape.families i) = j)) ∧
      (∀ i, (markedTicketSlot bank i).tickets y = (markedTicketSlot bank i).tickets x) := by
  intro layout draw tape
  obtain ⟨y,hy,hMark,hFamily,hTickets,hOutside⟩ := markedTicketTapeCircuit_basis bank d hd x hReady
  exact ⟨y,hy,funext (fun j => hOutside _ (hOff j)),layout.read_eq y tape hMark hFamily,hFamily,hTickets⟩

end QSampVerif.SourceMarkNativeTicket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTicketFairWires


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

def MarkFamilySlot.fairWires {bits n : ℕ} (L : MarkFamilySlot bits n) : (Fin bits ⊕ Fin bits) ↪ Fin n where
  toFun := Sum.elim (markTicketWires bits L.mark) L.family.ticketWires
  inj' := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl ((markTicketWires bits L.mark).injective h)
    · exact (L.familyOffMark 0 _ _ h.symm).elim
    · exact (L.familyOffMark 0 _ _ h).elim
    · exact congrArg Sum.inr (L.family.ticketWires.injective h)

theorem MarkFamilySlot.tickets_eq_fairWires {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n) :
    L.tickets x = (ticketEquiv bits (fun j => x (L.fairWires (.inl j))),
      ticketEquiv bits (fun j => x (L.fairWires (.inr j)))) := by
  have h (w : Fin (3*(bits+1)+3) ↪ Fin n) :
      readTicket bits w x = ticketEquiv bits (fun j => x (w ⟨j.val,by omega⟩)) := by
    have hBits : (fun j : Fin bits => restrictBasis w x j.val) =
        fun j => x (w ⟨j.val,by omega⟩) := by
      funext j
      have hj : j.val < 3*(bits+1)+3 := by omega
      simp only [restrictBasis,dif_pos hj]
    exact congrArg (ticketOfBits bits) hBits
  exact congrArg₂ Prod.mk (h L.mark) (h (L.family.comp 0))

theorem MarkFamilySlot.fairWires_read_eq {bits n : ℕ} (L : MarkFamilySlot bits n)
    {x y : Qubits n} (h : L.tickets x = L.tickets y) : x ∘ L.fairWires = y ∘ L.fairWires := by
  rw [L.tickets_eq_fairWires x,L.tickets_eq_fairWires y] at h
  have hm := (ticketEquiv bits).injective (congrArg Prod.fst h)
  have hf := (ticketEquiv bits).injective (congrArg Prod.snd h)
  funext j
  cases j with
  | inl j => exact congrFun hm j
  | inr j => exact congrFun hf j

private theorem MarkFamilySlot.cvqcPrivate10_markScratch_off {bits n : ℕ} (L : MarkFamilySlot bits n)
    (j : Fin (3*(bits+1)+3)) (hj : bits ≤ j.val) : L.mark j ∉ Set.range L.fairWires := by
  rintro ⟨i,hi⟩
  cases i with
  | inl i => exact markTicket_aux_off bits L.mark j hj ⟨i,hi⟩
  | inr i => exact L.familyOffMark 0 _ j hi

private theorem MarkFamilySlot.cvqcPrivate10_familyScratch_off {bits n : ℕ} (L : MarkFamilySlot bits n)
    (i : Fin 121) (j : Fin (3*(bits+1)+3)) (hj : bits ≤ j.val) :
    L.family.comp i j ∉ Set.range L.fairWires := by
  rintro ⟨a,ha⟩
  cases a with
  | inl a => exact L.familyOffMark i j _ ha.symm
  | inr a => exact L.family.ticketWires_off_comparatorScratch i j hj ⟨a,ha⟩

/-- Every comparator workspace used to load the same pair of fair
tickets starts blank when the other allocated coordinates are zero. -/
theorem MarkFamilySlot.ready_of_blank {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n)
    (hBlank : ∀ j, j ∉ Set.range L.fairWires → x j = false) : L.ready x := by
  have hMarkZero : L.zero ∉ Set.range L.fairWires := by
    rintro ⟨a,ha⟩
    cases a with
    | inl a => exact L.zeroOff _ ha
    | inr a => exact L.markZeroOffFamily 0 _ ha
  have hFamilyZero : L.family.zero ∉ Set.range L.fairWires := by
    rintro ⟨a,ha⟩
    cases a with
    | inl a => exact L.familyZeroOffMark _ ha
    | inr a => exact L.family.zeroOff 0 _ ha
  have hMark (j : ℕ) (hj : bits ≤ j) : restrictBasis L.mark x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (L.cvqcPrivate10_markScratch_off _ hj)
    · rfl
  have hFamily (i : Fin 121) (j : ℕ) (hj : bits ≤ j) : restrictBasis (L.family.comp i) x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (L.cvqcPrivate10_familyScratch_off i _ hj)
    · rfl
  exact ⟨hBlank _ hMarkZero,hBlank _ hFamilyZero,hMark bits le_rfl,fun j hj _ => hMark j (by omega),
    fun i => hFamily i bits le_rfl,fun i j hj _ => hFamily i j (by omega)⟩

theorem markedTicket_fair_in_slot {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin K) (j : Fin bits ⊕ Fin bits) :
    (markedTicketSlot bank i).fairWires j ∈ Set.range (markedTicketSlotPlace bank i) := by
  cases j with
  | inl j => exact MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank i) _
  | inr j => exact MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank i) 0 _

/-- The fair selector input consists of two nonoverlapping bit arrays
for each retained slot of the coherent source experiment. -/
def markedTicketFairWire {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    (Fin K × (Fin bits ⊕ Fin bits)) ↪ Fin n where
  toFun q := (markedTicketSlot bank q.1).fairWires q.2
  inj' := by
    intro p q h
    have hpq : p.1 = q.1 := by
      by_contra hne
      obtain ⟨a,ha⟩ := markedTicket_fair_in_slot bank p.1 p.2
      obtain ⟨b,hb⟩ := markedTicket_fair_in_slot bank q.1 q.2
      exact hne (congrArg (fun u : Fin K × Fin (MarkFamilySlot.width bits) => u.1)
        (bank.injective (ha.trans (h.trans hb.symm))))
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    change i = j at hpq
    subst j
    exact congrArg (Prod.mk i) ((markedTicketSlot bank i).fairWires.injective h)

/-- The allocation for the entire fair ticket word, in retained rank
order with each mark ticket preceding its family ticket. -/
def markedTicketFairArray {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    Fin (K*(bits+bits)) ↪ Fin n :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)).toEmbedding.trans
    (markedTicketFairWire bank)

private theorem cvqcPrivate10_markedTicket_block_only_own_fair {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (i : Fin K) (j : Fin n)
    (hj : j ∈ Set.range (markedTicketSlotPlace bank i)) (h : j ∈ Set.range (markedTicketFairArray bank)) :
    j ∈ Set.range (markedTicketSlot bank i).fairWires := by
  obtain ⟨u,hu⟩ := hj
  obtain ⟨v,hv⟩ := h
  let q : Fin K × (Fin bits ⊕ Fin bits) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)) v
  change (markedTicketSlot bank q.1).fairWires q.2 = j at hv
  obtain ⟨w,hw⟩ := markedTicket_fair_in_slot bank q.1 q.2
  have hq : q.1 = i := congrArg Prod.fst (bank.injective (hw.trans (hv.trans hu.symm)))
  exact ⟨q.2,(congrArg (fun k => (markedTicketSlot bank k).fairWires q.2) hq).symm.trans hv⟩

/-- The coherent fair initialization leaves all comparator work
coordinates blank in each occupied private ticket basis branch. -/
theorem markedTicketFairArray_ready {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (a : Qubits (K*(bits+bits))) (i : Fin K) :
    (markedTicketSlot bank i).ready (Steane.replaceBits (markedTicketFairArray bank) (fun _ => false) a) := by
  let x := Steane.replaceBits (markedTicketFairArray bank) (fun _ => false) a
  let L := markedTicketSlot bank i
  have hBlank (j : Fin n) (hj : j ∈ Set.range (markedTicketSlotPlace bank i))
      (hOff : j ∉ Set.range L.fairWires) : x j = false :=
    Steane.replaceBits_outside _ _ _ _ (fun h => hOff (cvqcPrivate10_markedTicket_block_only_own_fair bank i j hj h))
  have hz : x L.zero = false := hBlank _ (MarkFamilySlot.placed_zero_mem (markedTicketSlotPlace bank i)) (by
    rintro ⟨j,hj⟩
    cases j
    · exact L.zeroOff _ hj
    · exact L.markZeroOffFamily 0 _ hj)
  have hfz : x L.family.zero = false := hBlank _ (MarkFamilySlot.placed_familyZero_mem (markedTicketSlotPlace bank i)) (by
    rintro ⟨j,hj⟩
    cases j
    · exact L.familyZeroOffMark _ hj
    · exact L.family.zeroOff 0 _ hj)
  have hm (j : ℕ) (hj : bits ≤ j) : restrictBasis L.mark x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank i) _) (L.cvqcPrivate10_markScratch_off _ hj)
    · rfl
  have hf (k : Fin 121) (j : ℕ) (hj : bits ≤ j) : restrictBasis (L.family.comp k) x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank i) k _) (L.cvqcPrivate10_familyScratch_off k _ hj)
    · rfl
  exact ⟨hz,hfz,hm bits le_rfl,fun j hj _ => hm j (by omega),fun k => hf k bits le_rfl,
    fun k j hj _ => hf k j (by omega)⟩

end QSampVerif.SourceMarkNativeTicket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTicketFairLaw


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate HNTest
open scoped Classical

private def cvqcPrivate11_markedTicketFairIndex (bits K : ℕ) :
    Fin (K*(bits+bits)) ≃ Fin K × (Fin bits ⊕ Fin bits) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)

private def cvqcPrivate11_emptySeed (n : ℕ) : Fin 0 ↪ Fin n := ⟨Fin.elim0,fun i => Fin.elim0 i⟩

private def cvqcPrivate11_markedTicketFairEquiv (bits K : ℕ) :
    Qubits (K*(bits+bits)) ≃ (Fin K → Fin (2^bits) × Fin (2^bits)) :=
  ((Equiv.arrowCongr (cvqcPrivate11_markedTicketFairIndex bits K) (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ =>
      (Equiv.sumArrowEquivProdArrow _ _ Bool).trans (Equiv.prodCongr (ticketEquiv bits) (ticketEquiv bits)))

private theorem cvqcPrivate11_markedTicketFairEquiv_apply {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (x : Qubits n) (a : Qubits (K*(bits+bits)))
    (hArray : x ∘ markedTicketFairArray bank = a) (i : Fin K) :
    (markedTicketSlot bank i).tickets x = cvqcPrivate11_markedTicketFairEquiv bits K a i := by
  let e := cvqcPrivate11_markedTicketFairIndex bits K
  let L := markedTicketSlot bank i
  have h (q : Fin bits ⊕ Fin bits) : x (L.fairWires q) = a (e.symm (i,q)) := by
    have he : markedTicketFairArray bank (e.symm (i,q)) = L.fairWires q := by
      change (markedTicketFairWire bank) (e (e.symm (i,q))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← he]
    exact congrFun hArray _
  rw [L.tickets_eq_fairWires x]
  change (ticketEquiv bits (fun j => x (L.fairWires (.inl j))),ticketEquiv bits (fun j => x (L.fairWires (.inr j)))) =
    (ticketEquiv bits (fun j => a (e.symm (i,.inl j))),ticketEquiv bits (fun j => a (e.symm (i,.inr j))))
  exact congrArg₂ Prod.mk (congrArg (ticketEquiv bits) (funext fun j => h (.inl j)))
    (congrArg (ticketEquiv bits) (funext fun j => h (.inr j)))

private theorem cvqcPrivate11_markedTicketFair_eq_of_tickets {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) {x y : Qubits n}
    (h : ∀ i, (markedTicketSlot bank i).tickets x = (markedTicketSlot bank i).tickets y) :
    x ∘ markedTicketFairArray bank = y ∘ markedTicketFairArray bank := by
  funext j
  let e := cvqcPrivate11_markedTicketFairIndex bits K
  exact congrFun ((markedTicketSlot bank (e j).1).fairWires_read_eq (h (e j).1)) (e j).2

/-- The actual native mark/family sampler on its coherent fair input
has the exact independent dyadic law for every complete retained tape. -/
theorem markedTicketTapeCircuit_fair_mass {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (d : ℕ) (hd : d ≤ K)
    (target : Fin K → Bool × Option SourceDefectFamily) :
    let layout := markedTicketTapeLayout bank (cvqcPrivate11_emptySeed n)
    let event (y : Qubits n) := decide (∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i)
    let ψ := runLayered (markedTicketTapeCircuit bank d)
      (runLayered (fairTapeCircuit (markedTicketFairArray bank)) (zeroState n))
    (∑ y : Qubits n, if event y then ‖ψ y‖^2 else 0) =
      ∏ i, FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
        ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  intro layout event ψ
  let e := markedTicketFairArray bank
  let width := K*(bits+bits)
  let x (a : Qubits width) := Steane.replaceBits e (fun _ => false) a
  let body := markedTicketTapeCircuit bank d
  let draw (a : Qubits width) (i : Fin K) := nativeSourceTicketDraw K d (2^bits) (cvqcPrivate11_markedTicketFairEquiv bits K a i)
  have hBasis (a : Qubits width) :
      ∃ y, runLayered body (basisAmplitudes (x a)) = basisAmplitudes y ∧ y ∘ e = a ∧
        event y = decide (∀ i, draw a i = target i) := by
    obtain ⟨y,hy,_,hRead,_,hTickets⟩ := markedTicketTapeCircuit_reads bank (cvqcPrivate11_emptySeed n) (fun i => Fin.elim0 i) d hd (x a)
      (markedTicketFairArray_ready bank a)
    have hInitial : x a ∘ e = a := by
      funext j
      change Steane.replaceBits e (fun _ => false) a (e j) = a j
      exact Steane.replaceBits_inside e (fun _ => false) a j
    have hSeed : y ∘ e = a := (cvqcPrivate11_markedTicketFair_eq_of_tickets bank hTickets).trans hInitial
    refine ⟨y,hy,hSeed,?_⟩
    change decide (∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i) = _
    change layout.read y = _ at hRead
    rw [hRead]
    have hDraw (i : Fin K) :
        nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets (x a)) = draw a i :=
      congrArg (nativeSourceTicketDraw K d (2^bits)) (cvqcPrivate11_markedTicketFairEquiv_apply bank (x a) a hInitial i)
    simp only [hDraw]
  have hOrth (a : Qubits width) (y : Qubits n)
      (h : runLayered body (basisAmplitudes (x a)) y ≠ 0) : y ∘ e = a := by
    obtain ⟨z,hz,hRead,_⟩ := hBasis a
    have he : y = z := by
      by_contra hne
      rw [hz] at h
      exact h (by simp [basisAmplitudes,hne])
    exact he.symm ▸ hRead
  change (∑ y : Qubits n, if event y then ‖runLayered body (runLayered (fairTapeCircuit e) (zeroState n)) y‖^2 else 0) = _
  rw [fairTapeCircuit_event e body (fun y => y ∘ e) event hOrth]
  have hSum (a : Qubits width) : (∑ y : Qubits n,
      if event y then ‖runLayered body (basisAmplitudes (x a)) y‖^2 else 0) =
        if ∀ i, draw a i = target i then 1 else 0 := by
    obtain ⟨z,hz,_,hEvent⟩ := hBasis a
    rw [hz,Finset.sum_eq_single z]
    · simp [basisAmplitudes,hEvent]
    · intro y _ hy
      simp [basisAmplitudes,hy]
    · simp
  have hSumAll : (∑ a : Qubits width, ∑ y : Qubits n,
      if event y then ‖runLayered body (basisAmplitudes (x a)) y‖^2 else (0 : ℝ)) =
        ∑ a : Qubits width, if ∀ i, draw a i = target i then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl (fun a _ => hSum a)
  change ((2 : ℝ)^width)⁻¹ * (∑ a : Qubits width, ∑ y : Qubits n,
    if event y then ‖runLayered body (basisAmplitudes (x a)) y‖^2 else 0) = _
  rw [hSumAll]
  let payoff (a : Fin K → Fin (2^bits) × Fin (2^bits)) : ℝ :=
    if ∀ i, nativeSourceTicketDraw K d (2^bits) (a i) = target i then 1 else 0
  have hReindex : (∑ a : Qubits width, if ∀ i, draw a i = target i then (1 : ℝ) else 0) =
      ∑ a, payoff a := Equiv.sum_comp (cvqcPrivate11_markedTicketFairEquiv bits K) payoff
  rw [hReindex,Finset.mul_sum]
  have hWeight : ((2 : ℝ)^width)⁻¹ = ((1 : ℝ)/(2^bits : ℕ))^(2*K) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,one_div,← inv_pow,← pow_mul]
    congr 1
    unfold width
    ring
  simp only [payoff,mul_ite,mul_one,mul_zero,hWeight]
  exact nativeSourceTicketTape_mass (2^bits) K d (pow_pos (by decide) _) hd target

/-- The coherent fair array carries both the original and auxiliary
source coins and the independent pair of tickets for every retained rank. -/
def markedSourceFairArray {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (seed : Fin size ↪ Fin n) (hOff : ∀ j, seed j ∉ Set.range bank) : Fin (size+K*(bits+bits)) ↪ Fin n :=
  finSumFinEquiv.symm.toEmbedding.trans
    { toFun := Sum.elim seed (markedTicketFairArray bank)
      inj' := by
        have hTicket (i : Fin (K*(bits+bits))) : markedTicketFairArray bank i ∈ Set.range bank := by
          let q := cvqcPrivate11_markedTicketFairIndex bits K i
          obtain ⟨j,hj⟩ := markedTicket_fair_in_slot bank q.1 q.2
          exact ⟨(q.1,j),hj⟩
        intro i j h
        rcases i with i | i <;> rcases j with j | j
        · exact congrArg Sum.inl (seed.injective h)
        · change seed i = markedTicketFairArray bank j at h
          exact (hOff i (h.symm ▸ hTicket j)).elim
        · change markedTicketFairArray bank i = seed j at h
          exact (hOff j (h ▸ hTicket i)).elim
        · exact congrArg Sum.inr ((markedTicketFairArray bank).injective h) }

theorem markedSourceFairArray_seed {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (seed : Fin size ↪ Fin n) (hOff : ∀ j, seed j ∉ Set.range bank) (j : Fin size) :
    markedSourceFairArray bank seed hOff (finSumFinEquiv (.inl j)) = seed j := by
  change Sum.elim seed (markedTicketFairArray bank) (finSumFinEquiv.symm (finSumFinEquiv (.inl j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem markedSourceFairArray_ticket {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (seed : Fin size ↪ Fin n) (hOff : ∀ j, seed j ∉ Set.range bank) (j : Fin (K*(bits+bits))) :
    markedSourceFairArray bank seed hOff (finSumFinEquiv (.inr j)) = markedTicketFairArray bank j := by
  change Sum.elim seed (markedTicketFairArray bank) (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The fair source coins leave every ticket comparator workspace in
its required initial blank state. -/
theorem markedSourceFairArray_ready {bits K n size : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (seed : Fin size ↪ Fin n)
    (hOff : ∀ j, seed j ∉ Set.range bank) (a : Qubits (size+K*(bits+bits))) (i : Fin K) :
    let e := markedSourceFairArray bank seed hOff
    let x := Steane.replaceBits e (fun _ => false) a
    (markedTicketSlot bank i).ready x := by
  intro e x
  let fair := markedTicketFairArray bank
  let v := Steane.replaceBits fair (fun _ => false) (x ∘ fair)
  apply ((placedSlot_input_congr (markedTicketSlotPlace bank i) x v ?_).1).mpr (markedTicketFairArray_ready bank (x ∘ fair) i)
  intro j hj
  by_cases ht : j ∈ Set.range fair
  · obtain ⟨q,rfl⟩ := ht
    exact (Steane.replaceBits_inside fair (fun _ => false) (x ∘ fair) q).symm
  · have he : j ∉ Set.range e := by
      rintro ⟨q,hq⟩
      change markedSourceFairArray bank seed hOff q = j at hq
      rcases h : finSumFinEquiv.symm q with l | r
      · have hq' : q = finSumFinEquiv (.inl l) := by rw [← h,Equiv.apply_symm_apply]
        rw [hq',markedSourceFairArray_seed] at hq
        obtain ⟨a,ha⟩ := hj
        exact hOff l ⟨(i,a),ha.trans hq.symm⟩
      · have hq' : q = finSumFinEquiv (.inr r) := by rw [← h,Equiv.apply_symm_apply]
        rw [hq',markedSourceFairArray_ticket] at hq
        exact ht ⟨r,hq⟩
    exact (Steane.replaceBits_outside e (fun _ => false) a j he).trans
      (Steane.replaceBits_outside fair (fun _ => false) (x ∘ fair) j ht).symm

/-- Each basis input of the coherent source tape is extended
deterministically and retains its full original fair assignment. -/
theorem markedSourceFairArray_basis {bits K n size : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (seed : Fin size ↪ Fin n)
    (hOff : ∀ j, seed j ∉ Set.range bank) (d : ℕ) (hd : d ≤ K) (a : Qubits (size+K*(bits+bits))) :
    let e := markedSourceFairArray bank seed hOff
    let x := Steane.replaceBits e (fun _ => false) a
    ∃ y, runLayered (markedTicketTapeCircuit bank d) (basisAmplitudes x) = basisAmplitudes y ∧ y ∘ e = a := by
  intro e x
  obtain ⟨y,hy,_,_,hTickets,hOut⟩ := markedTicketTapeCircuit_basis bank d hd x
    (markedSourceFairArray_ready bank seed hOff a)
  have hf := cvqcPrivate11_markedTicketFair_eq_of_tickets bank hTickets
  refine ⟨y,hy,?_⟩
  funext j
  change y (e j) = a j
  have hRead : x (e j) = a j := Steane.replaceBits_inside e (fun _ => false) a j
  rw [← hRead]
  change y (markedSourceFairArray bank seed hOff j) = x (markedSourceFairArray bank seed hOff j)
  rcases h : finSumFinEquiv.symm j with l | r
  · have hj : j = finSumFinEquiv (.inl l) := by rw [← h,Equiv.apply_symm_apply]
    rw [hj,markedSourceFairArray_seed]
    exact hOut _ (hOff l)
  · have hj : j = finSumFinEquiv (.inr r) := by rw [← h,Equiv.apply_symm_apply]
    rw [hj,markedSourceFairArray_ticket]
    exact congrFun hf r

/-- Occupied outputs of the coherent prepass carry the physical mark
and one-hot family records at every retained rank. -/
theorem markedSourceFairArray_occupied {bits K n size : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (seed : Fin size ↪ Fin n)
    (hOff : ∀ j, seed j ∉ Set.range bank) (d : ℕ) (hd : d ≤ K) (y : Qubits n)
    (hy : runLayered (markedTicketTapeCircuit bank d)
      (runLayered (fairTapeCircuit (markedSourceFairArray bank seed hOff)) (zeroState n)) y ≠ 0) :
    let A := markedTicketTapeLayout bank seed
    let tape := A.read y
    (∀ i, y (A.mark i) = tape.marks i) ∧
      (∀ i j, y (A.family i j) = decide (sourceDefectFamilyIndex (tape.families i) = j)) ∧
      ∀ j, j ∉ Set.range bank → j ∉ Set.range seed → y j = false := by
  intro A tape
  rw [fairTapeCircuit_basis_sum,← nativeCircuitLinear_apply,map_sum,Finset.sum_apply] at hy
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  let e := markedSourceFairArray bank seed hOff
  let x := Steane.replaceBits e (fun _ => false) a
  have ha' : runLayered (markedTicketTapeCircuit bank d) (basisAmplitudes x) y ≠ 0 := by
    simp only [map_smul,nativeCircuitLinear_apply,Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff] at ha
    exact ha.2
  obtain ⟨z,hz,hMark,hFamily,_,hOutside⟩ := markedTicketTapeCircuit_basis bank d hd x
    (markedSourceFairArray_ready bank seed hOff a)
  have hY : y = z := by
    by_contra hz'
    exact ha' (by rw [hz]; simp [basisAmplitudes,hz'])
  subst y
  let draw := fun i : Fin K => nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets x)
  have hRead : A.read z = ⟨fun i => (draw i).1,fun i => (draw i).2⟩ := A.read_eq z _ hMark hFamily
  change (∀ i, z (A.mark i) = (A.read z).marks i) ∧
    (∀ i j, z (A.family i j) = decide (sourceDefectFamilyIndex ((A.read z).families i) = j)) ∧ _
  rw [hRead]
  refine ⟨hMark,hFamily,?_⟩
  intro j hjBank hjSeed
  rw [hOutside j hjBank]
  apply Steane.replaceBits_outside
  rintro ⟨u,hu⟩
  change markedSourceFairArray bank seed hOff u = j at hu
  rcases h : finSumFinEquiv.symm u with l | r
  · have hU : u = finSumFinEquiv (.inl l) := by rw [← h,Equiv.apply_symm_apply]
    rw [hU,markedSourceFairArray_seed] at hu
    exact hjSeed ⟨l,hu⟩
  · have hU : u = finSumFinEquiv (.inr r) := by rw [← h,Equiv.apply_symm_apply]
    rw [hU,markedSourceFairArray_ticket] at hu
    let q := cvqcPrivate11_markedTicketFairIndex bits K r
    obtain ⟨s,hs⟩ := markedTicket_fair_in_slot bank q.1 q.2
    exact hjBank ⟨(q.1,s),hs.trans hu⟩

/-- Every joint original seed and completed ticket tape has exactly
its uniform seed mass times the independent rounded ticket mass. -/
theorem markedSourceFairArray_mass {bits K n size : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (seed : Fin size ↪ Fin n)
    (hOff : ∀ j, seed j ∉ Set.range bank) (d : ℕ) (hd : d ≤ K)
    (seedValue : Qubits size) (target : Fin K → Bool × Option SourceDefectFamily) :
    let layout := markedTicketTapeLayout bank seed
    let e := markedSourceFairArray bank seed hOff
    let event (y : Qubits n) := decide (y ∘ seed = seedValue ∧
      ∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i)
    let ψ := runLayered (markedTicketTapeCircuit bank d) (runLayered (fairTapeCircuit e) (zeroState n))
    (∑ y : Qubits n, if event y then ‖ψ y‖^2 else 0) =
      (2^size : ℝ)⁻¹ * ∏ i,
        FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
        ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  intro layout e event ψ
  let len := K*(bits+bits)
  let ticket := markedTicketFairArray bank
  let u : Qubits (size+len) ≃ Qubits size × Qubits len :=
    ((Equiv.arrowCongr (finSumFinEquiv.symm : Fin (size+len) ≃ Fin size ⊕ Fin len) (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))
  let x (a : Qubits (size+len)) := Steane.replaceBits e (fun _ => false) a
  let word := markedTicketTapeCircuit bank d
  let draws (t : Qubits len) (i : Fin K) := nativeSourceTicketDraw K d (2^bits) (cvqcPrivate11_markedTicketFairEquiv bits K t i)
  have hLeft (j : Fin size) : e (finSumFinEquiv (.inl j)) = seed j := markedSourceFairArray_seed bank seed hOff j
  have hRight (j : Fin len) : e (finSumFinEquiv (.inr j)) = ticket j := markedSourceFairArray_ticket bank seed hOff j
  have hSplit (y : Qubits n) : u (y ∘ e) = (y ∘ seed,y ∘ ticket) := by
    exact congrArg₂ Prod.mk (funext fun j => congrArg y (hLeft j)) (funext fun j => congrArg y (hRight j))
  have hInputs (a : Qubits (size+len)) : u a = (x a ∘ seed,x a ∘ ticket) := by
    have ha : x a ∘ e = a := funext (Steane.replaceBits_inside e (fun _ => false) a)
    exact (congrArg u ha).symm.trans (hSplit (x a))
  have hBasis (a : Qubits (size+len)) : ∃ y, runLayered word (basisAmplitudes (x a)) = basisAmplitudes y ∧
      y ∘ e = a ∧ event y = decide ((u a).1 = seedValue ∧ ∀ i, draws (u a).2 i = target i) := by
    obtain ⟨y,hy,hSeed,hRead,_,hTickets⟩ := markedTicketTapeCircuit_reads bank seed hOff d hd (x a)
      (markedSourceFairArray_ready bank seed hOff a)
    have hT := cvqcPrivate11_markedTicketFair_eq_of_tickets bank hTickets
    refine ⟨y,hy,u.injective ((hSplit y).trans ((congrArg₂ Prod.mk hSeed hT).trans (hInputs a).symm)),?_⟩
    have hDraw (i : Fin K) :
        nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets (x a)) = draws (u a).2 i :=
      congrArg (nativeSourceTicketDraw K d (2^bits))
        (cvqcPrivate11_markedTicketFairEquiv_apply bank (x a) (u a).2 (congrArg Prod.snd (hInputs a)).symm i)
    have hS : y ∘ seed = (u a).1 := hSeed.trans (congrArg Prod.fst (hInputs a)).symm
    change decide (y ∘ seed = seedValue ∧ ∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i) = _
    rw [hRead,hS]
    change decide ((u a).1 = seedValue ∧ ∀ i,
      nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets (x a)) = target i) = _
    simp only [hDraw]
  have hOrth (a : Qubits (size+len)) (y : Qubits n)
      (h : runLayered word (basisAmplitudes (x a)) y ≠ 0) : y ∘ e = a := by
    obtain ⟨z,hz,hRead,_⟩ := hBasis a
    have he : y = z := by
      by_contra hne
      rw [hz] at h
      exact h (by simp [basisAmplitudes,hne])
    exact he.symm ▸ hRead
  change (∑ y : Qubits n, if event y then ‖runLayered word (runLayered (fairTapeCircuit e) (zeroState n)) y‖^2 else 0) = _
  rw [fairTapeCircuit_event e word (fun y => y ∘ e) event hOrth]
  let payoff (a : Qubits size × Qubits len) : ℝ :=
    if a.1 = seedValue ∧ ∀ i, draws a.2 i = target i then 1 else 0
  have hSum (a : Qubits (size+len)) : (∑ y : Qubits n,
      if event y then ‖runLayered word (basisAmplitudes (x a)) y‖^2 else 0) = payoff (u a) := by
    obtain ⟨z,hz,_,hEvent⟩ := hBasis a
    rw [hz,Finset.sum_eq_single z]
    · simp [basisAmplitudes,hEvent,payoff]
    · intro y _ hy
      simp [basisAmplitudes,hy]
    · simp
  rw [show (∑ a, ∑ y : Qubits n, if event y then ‖runLayered word (basisAmplitudes (x a)) y‖^2 else 0) =
      ∑ a, payoff (u a) from Finset.sum_congr rfl (fun a _ => hSum a),Equiv.sum_comp u payoff]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single seedValue]
  · have hSeedSum : (∑ t : Qubits len, payoff (seedValue,t)) =
        ∑ a : Fin K → Fin (2^bits) × Fin (2^bits),
          if ∀ i, nativeSourceTicketDraw K d (2^bits) (a i) = target i then (1 : ℝ) else 0 := by
      simp only [payoff,true_and]
      exact Equiv.sum_comp (cvqcPrivate11_markedTicketFairEquiv bits K) (fun a =>
        if ∀ i, nativeSourceTicketDraw K d (2^bits) (a i) = target i then (1 : ℝ) else 0)
    rw [hSeedSum,pow_add,mul_inv,mul_assoc]
    apply congrArg (fun p : ℝ => (2^size : ℝ)⁻¹ * p)
    rw [Finset.mul_sum]
    have hWeight : ((2 : ℝ)^(K*(bits+bits)))⁻¹ = ((1 : ℝ)/(2^bits : ℕ))^(2*K) := by
      simp only [Nat.cast_pow,Nat.cast_ofNat,one_div,← inv_pow,← pow_mul]
      congr 1
      ring
    simp only [mul_ite,mul_one,mul_zero,hWeight]
    exact nativeSourceTicketTape_mass (2^bits) K d (pow_pos (by decide) _) hd target
  · intro a _ ha
    simp [payoff,ha]
  · simp

end QSampVerif.SourceMarkNativeTicket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPLoggedRetainedFields


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The private retained summary carries the attempt address, tag labels,
and computation label for each kept preparation. -/
def rspLoggedRetainedFields (log : RSPAttemptLog) (j : Fin 3) : List Str :=
  ![log.retained.reverse.map (fun row => unary row.attempt),
    rspLoggedTagRows log,
    log.retained.reverse.map (fun row => (rspComputationLabel row).encode)] j

theorem rspLoggedRetainedFields_length (log : RSPAttemptLog) (j : Fin 3) :
    (rspLoggedRetainedFields log j).length = log.retained.length := by
  fin_cases j <;> simp [rspLoggedRetainedFields,rspLoggedTagRows]

/-- A row-oriented encoding of the retained fields, preserving their
chronological order. -/
def rspLoggedRetainedWord (log : RSPAttemptLog) : Str :=
  tup [tup ((List.range log.retained.length).map fun i =>
    tup (List.ofFn fun j => (rspLoggedRetainedFields log j).getD i [])),unary log.retained.length]

/-- Project any of the three actual retained fields in polynomial time.
No source coin parsing or secret key enters this projection. -/
theorem rspLoggedRetainedField_polytime (j : Fin 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ log : RSPAttemptLog,
      f (rspLoggedRetainedWord log) = tup (rspLoggedRetainedFields log j) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun k : Fin 2 => tupField_polytime k)
  obtain ⟨project,hProject,hp⟩ := tupField_polytime j
  let one (w : Str) := selfDelim (project (lookup (tup [field 1 w,field 0 w])))
  have hOne : PolyTimeComputable one :=
    StringTransducers.selfDelim_polytime.comp (hProject.comp (hLookup.comp ((hField 1).tup2 (hField 0))))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro log
  let n := log.retained.length
  let row (i : ℕ) := tup (List.ofFn fun k => (rspLoggedRetainedFields log k).getD i [])
  let rows := (List.range n).map row
  have hSingle (i : ℕ) (hi : i < n) :
      one (tup [tup rows,unary i]) = selfDelim ((rspLoggedRetainedFields log j).getD i []) := by
    let w := tup [tup rows,unary i]
    have hRows : field 0 w = tup rows := hF 0 ![tup rows,unary i]
    have hIndex : field 1 w = unary i := hF 1 ![tup rows,unary i]
    have hLen : i < rows.length := by simpa only [rows,List.length_map,List.length_range] using hi
    change selfDelim (project (lookup (tup [field 1 w,field 0 w]))) = _
    rw [hRows,hIndex,hl rows i hLen]
    have hAt : rows[i] = row i := by simp [rows]
    rw [hAt]
    exact congrArg selfDelim (hp (fun k => (rspLoggedRetainedFields log k).getD i []))
  change f (tup [tup rows,unary n]) = _
  rw [hs]
  change (List.range n).flatMap (fun i => one (tup [tup rows,unary i])) = _
  rw [List.flatMap_congr (fun i hi => hSingle i (List.mem_range.mp hi))]
  have he : (List.range n).map (fun i => (rspLoggedRetainedFields log j).getD i []) = rspLoggedRetainedFields log j := by
    apply List.ext_getElem
    · simpa only [List.length_map,List.length_range] using (rspLoggedRetainedFields_length log j).symm
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]
  calc
    _ = tup ((List.range n).map (fun i => (rspLoggedRetainedFields log j).getD i [])) := by
      simp only [tup,List.flatMap_map]
    _ = _ := congrArg tup he

/-- The grouped retained addresses produce the same public Bell request
without revealing the private labels from either protected field. -/
theorem rspLoggedTagMessage_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (r : ℕ) (log : RSPAttemptLog),
      f (tup [unary r,rspLoggedRetainedWord log]) = rspVerifierTagMessage r log := by
  obtain ⟨addresses,hAddresses,ha⟩ := rspLoggedRetainedField_polytime 0
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => tup [field 0 w,addresses (field 1 w)],(hField 0).tup2 (hAddresses.comp (hField 1)),?_⟩
  intro r log
  change tup [field 0 (tup [unary r,rspLoggedRetainedWord log]),addresses (field 1 (tup [unary r,rspLoggedRetainedWord log]))] = _
  rw [show field 0 (tup [unary r,rspLoggedRetainedWord log]) = unary r from hF 0 ![unary r,rspLoggedRetainedWord log],
    show field 1 (tup [unary r,rspLoggedRetainedWord log]) = rspLoggedRetainedWord log from hF 1 ![unary r,rspLoggedRetainedWord log],
    ha]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPLoggedTagStart


set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Both source counters and the protected retained addresses are
available once the last source reply has been recorded. -/
def rspLoggedTagStartInput (C₀ d K r : ℕ) (log : RSPAttemptLog) : Str :=
  tup [tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins],
    tup [unary r,rspLoggedRetainedWord log]]

/-- The first post-source callback sends the literal Bell packet exactly
when the grouped score and kept-count predicates pass. -/
theorem rspLoggedTagStart_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d K r : ℕ) (log : RSPAttemptLog),
        f (rspLoggedTagStartInput C₀ d K r log) =
          if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else [] := by
  obtain ⟨score,hScore,hs⟩ := rspLoggedAttemptChecks_polytime
  obtain ⟨send,hSend,hb⟩ := rspLoggedTagMessage_polytime
  obtain ⟨emit,hEmit,he⟩ := RepeatEmitter.repeatPayload_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  let args (w : Str) := frame (score (field 0 w)) ++ send (field 1 w)
  have hArgs : PolyTimeComputable args :=
    ((TicketWordAssembly.affineField_polytime _ _).comp (hScore.comp (hField 0))).append
      (hSend.comp (hField 1))
  refine ⟨emit ∘ args,hEmit.comp hArgs,?_⟩
  intro C₀ d K r log
  let counts := tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins]
  let sendInput := tup [unary r,rspLoggedRetainedWord log]
  let w := tup [counts,sendInput]
  have hCount : field 0 w = counts := hF 0 ![counts,sendInput]
  have hPacket : field 1 w = sendInput := hF 1 ![counts,sendInput]
  change emit (args w) = _
  unfold args frame
  rw [hCount,hPacket,show score counts = _ from hs C₀ d K log,show send sendInput = _ from hb r log,
    TicketWordAssembly.affineField_spec,Nat.one_mul,Nat.add_zero,he]
  cases rspAttemptChecks C₀ d K log <;> simp [RepeatEmitter.repeatPayload]

/-- On every complete original source prefix the logged callback agrees
with the original verifier, including rejection on its score check. -/
theorem rspLoggedTagStart_exact {S : QFHEScheme} :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (κ L bits C₀ d r : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
        (tape : Str) (raw : List Str),
        raw.length = 2*rspAttemptCount C₀ modes.length d →
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
        f (rspLoggedTagStartInput C₀ d modes.length r log) =
          rspVerifierNext S κ L bits C₀ d r modes decode tape raw := by
  obtain ⟨f,hTime,hf⟩ := rspLoggedTagStart_polytime
  refine ⟨f,hTime,?_⟩
  intro κ L bits C₀ d r modes decode tape raw hLen log
  let N := rspAttemptCount C₀ modes.length d
  have hCount : log.attempts = N := by
    rw [show log.attempts = raw.length/2 from rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw,hLen]
    change (2*N)/2 = N
    omega
  rw [hf]
  change _ = rspVerifierNext S κ L bits C₀ d r modes decode tape raw
  unfold rspVerifierNext
  change _ = if log.attempts < N then _ else if raw.length = 2*N ∧ rspAttemptChecks C₀ d modes.length log then
    rspVerifierTagMessage r log else []
  have hRaw : raw.length = 2*N := hLen
  simp only [hCount,lt_self_iff_false,if_false,hRaw,true_and]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPProtectedLabelRows


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic

/-- A retained axis and result occupy four cells in a protected row,
independent of the axis label's eventual string encoding. -/
noncomputable def rspProtectedAxisWord (a : Axis) (b : Bool) : Str :=
  let j : Fin 8 := ⟨a.val,by have h := a.isLt; omega⟩
  List.ofFn ((bitsEquivFin 3).symm j) ++ [b]

theorem rspProtectedAxisWord_length (a : Axis) (b : Bool) :
    (rspProtectedAxisWord a b).length = 4 := by simp [rspProtectedAxisWord]

noncomputable def readProtectedAxis (w : Str) : Axis × Bool :=
  let j := bitsEquivFin 3 (fun i => w.getD i.val false)
  (if h : j.val < 5 then ⟨j.val,h⟩ else Z,w.getD 3 false)

theorem readProtectedAxis_word (a : Axis) (b : Bool) : readProtectedAxis (rspProtectedAxisWord a b) = (a,b) := by
  let j : Fin 8 := ⟨a.val,by have h := a.isLt; omega⟩
  let bits := (bitsEquivFin 3).symm j
  have hBits : (fun i : Fin 3 => (List.ofFn bits ++ [b]).getD i.val false) = bits := by
    funext i
    have hi : i.val < (List.ofFn bits).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getElem?_ofFn,dif_pos i.isLt]
    rfl
  have hBit : (List.ofFn bits ++ [b]).getD 3 false = b := by
    have hRight : (List.ofFn bits).length ≤ 3 := by simp
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hRight,List.length_ofFn,Nat.sub_self]
    rfl
  change (if h : (bitsEquivFin 3 (fun i => (List.ofFn bits ++ [b]).getD i.val false)).val < 5 then
    ⟨_,h⟩ else Z, (List.ofFn bits ++ [b]).getD 3 false) = _
  rw [hBits,Equiv.apply_symm_apply,hBit,dif_pos a.isLt]

/-- The physically available labels of one bank are framed as nine
fixed-width private axes and bits. -/
noncomputable def rspProtectedPreparationWord (row : RSPRetainedPreparation) : Str :=
  tup (List.ofFn fun i : Fin 9 => rspProtectedAxisWord (row.axes i) (row.label i))

private noncomputable def cvqcPrivate14_compLabelFromPair (val : Axis × Bool) : Str :=
  (rspComputationLabel ⟨0,fun _ => val.1,fun _ => val.2⟩).encode

theorem rspProtectedComputationWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ row : RSPRetainedPreparation,
      f (rspProtectedPreparationWord row) = (rspComputationLabel row).encode := by
  obtain ⟨field,hField,hf⟩ := tupField_polytime (0 : Fin 9)
  obtain ⟨convert,hConvert,hc⟩ := FiniteStateReadout.bounded_polytime 4 (cvqcPrivate14_compLabelFromPair ∘ readProtectedAxis)
  refine ⟨convert ∘ field,hConvert.comp hField,?_⟩
  intro row
  change convert (field (tup (List.ofFn fun i : Fin 9 => rspProtectedAxisWord (row.axes i) (row.label i)))) = _
  rw [hf,hc _ (rspProtectedAxisWord_length _ _).le]
  simp only [Function.comp_apply,readProtectedAxis_word,cvqcPrivate14_compLabelFromPair]
  rfl

theorem rspProtectedTagWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ row : RSPRetainedPreparation,
      f (rspProtectedPreparationWord row) = tagBankRecord row := by
  choose field hField hf using (fun i : Fin 9 => tupField_polytime i)
  obtain ⟨convert,hConvert,hc⟩ := FiniteStateReadout.bounded_polytime 4 (rspTagLabelCode ∘ readProtectedAxis)
  let blank := StringTransducers.rewriteBits [] [] (fun _ => [])
  let funcs := List.ofFn (fun j : Fin 8 => convert ∘ field j.succ)
  refine ⟨fun w => tup ((blank::funcs).map fun f => f w),tuple_polytime (blank::funcs) ?_,?_⟩
  · intro f h
    rcases List.mem_cons.mp h with rfl | h
    · exact StringTransducers.rewriteBits_polytime ..
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hConvert.comp (hField i.succ)
  · intro row
    let w := rspProtectedPreparationWord row
    have hBlank : blank w = [] := by simp [blank,StringTransducers.rewriteBits]
    change tup (blank w :: funcs.map (fun f => f w)) = tagBankRecord row
    rw [hBlank,List.map_ofFn]
    apply congrArg (fun rows => tup ([]::rows))
    apply congrArg List.ofFn
    funext j
    change convert (field j.succ (tup (List.ofFn fun i : Fin 9 => rspProtectedAxisWord (row.axes i) (row.label i)))) = _
    rw [hf,hc _ (rspProtectedAxisWord_length _ _).le]
    simp only [Function.comp_apply,readProtectedAxis_word]

/-- The fixed-size protected label records can be decoded into the exact
grouped MBQC computation and Bell tag words in polynomial time. -/
theorem rspProtectedLabelTables_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ log : RSPAttemptLog,
      f (tup (log.retained.reverse.map rspProtectedPreparationWord)) =
        tup [tup ((log.retained.reverse.map rspComputationLabel).map RSPComputationLabel.encode),
          tup (rspLoggedTagRows log)] := by
  obtain ⟨comp,hComp,hc⟩ := rspProtectedComputationWord_polytime
  obtain ⟨tag,hTag,ht⟩ := rspProtectedTagWord_polytime
  obtain ⟨comps,hComps,hcs⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hComp)
  obtain ⟨tags,hTags,hts⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hTag)
  refine ⟨fun w => tup [comps w,tags w],hComps.tup2 hTags,?_⟩
  intro log
  let w := tup (log.retained.reverse.map rspProtectedPreparationWord)
  change tup [comps w,tags w] = _
  rw [hcs,hts]
  simp only [List.flatMap_map,Function.comp_def,rspLoggedTagRows,List.map_map,hc,ht,tup]

end QSampVerif.HNTest

end


