-- Prove2me | Definitions.hex_e5.hex_7c.Def_CVQC_TargetCircuit_bc821ddf8b
-- name    : CVQC_TargetCircuit_bc821ddf8b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:16:54.197481+00:00
-- url     : https://prove2.me/theorems/e57cd855-b1cc-54fe-a435-60357166eb39
-- title:
--   Target Actual Native Guard
-- statement:
--   - **Target Actual Native Guard.** Finite strict guards for a complete arbitrary prover path are the original output condition and, on that same support, the common physically selected callback. The prover may have spectators outside the public layout and its reports may contain extra bits.
--   - **Target Initial Pad Mass.** The independent original starting pads average the complete target input dyad before any target report. The same earlier rectangular operator acts on both sides.
--   - **Target Physical Fresh Cipher.** The actual original unopened gate input is exactly the clear resource column with the original retained H or CCZ keys in its physical packet positions.
--   - **Target Physical Future Cipher.** The original collection of future encrypted resource columns coincides with the independent pad product in the gate chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetActualNativeGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetActualNativeGuard.lean), [Lem_QSampVerif_ProtocolTargetInitialPadMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetInitialPadMass.lean), [Lem_QSampVerif_ProtocolTargetPhysicalFreshCipher](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPhysicalFreshCipher.lean), [Lem_QSampVerif_ProtocolTargetPhysicalFutureCipher](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPhysicalFutureCipher.lean), [Lem_QSampVerif_ProtocolTargetPlacementContraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPlacementContraction.lean), [Lem_QSampVerif_ProtocolTargetInitializedCipherPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetInitializedCipherPlacement.lean), [Lem_QSampVerif_ProtocolTargetPublicCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPublicCommands.lean), [Lem_QSampVerif_ProtocolNativeTargetCutDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeTargetCutDensity.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestWeight.lean), [Lem_QSampVerif_ProtocolNativeTargetPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeTargetPair.lean), [Lem_QSampVerif_ProtocolTargetFromCompletedCCZ](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFromCompletedCCZ.lean), [Lem_QSampVerif_ProtocolNativeTargetPhysicalPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeTargetPhysicalPair.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetActualNativeGuard.lean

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

import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d
import Definitions.hex_70.hex_91.Def_CVQC_TargetCircuit_ad354713d8
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
import Definitions.hex_29.hex_b6.Def_CVQC_TargetCircuit_bec30cd157
import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
import Definitions.hex_ad.hex_67.Def_CVQC_TargetCircuit_5e4c13b5b8
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_1c.hex_96.Def_CVQC_TargetCircuit_2b8f8c9846
import Definitions.hex_24.hex_61.Def_CVQC_Protocol_5a03fb3a0a
import Definitions.hex_bd.hex_6e.Def_CVQC_TargetCircuit_01288f33c6
import Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
import Definitions.hex_0d.hex_0c.Def_CVQC_Protocol_70ef754643
import Definitions.hex_33.hex_e7.Def_CVQC_Protocol_813e6ead02


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetActualNativeGuard


set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate1_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate1_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Finite strict guards for a complete arbitrary prover path are the
original output condition and, on that same support, the common
physically selected callback. The prover may have spectators outside
the public layout and its reports may contain extra bits. -/
theorem targetActualNativePath_guards
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSeedSpec : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (past : Transcript)
    (ambient first offsetBits gates reports stepStart : ℕ) (P : Prover) (ψ : QState P.n)
    (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cap := V.msgBound x
    let start := clock x
    let count := (targetReadRounds lam C).length
    let n := cvqcPrivate1_Last lam C
    let actual (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let decision (tr : Transcript) := V.output (V.view x tape tr)
    let order (i : TargetCCZIndex lam C × Fin 3) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C offsetBits tape) i.2
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate1_Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let commandAt (s : (TargetCCZIndex lam C × Fin 3) → Bool) (tr : Transcript) :=
        (input.command split tracks s gates reports (tr.length-start)).take cap
      let book (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement order
      let selected (d : TargetStrictGateTape lam C) := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
      let strict (d : TargetStrictGateTape lam C) (a : Path P stepStart count) :=
        let b := book d
        let pad := keys.tape R.π split tracks b
        (targetNativePauliPath_adaptive R.π cap b z P actual stepStart a past).passes 0 count
          (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b pad).1
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → past.length = start →
      (∀ tr, past <+: tr → let view := V.view x tape tr
        R.stateAt split tracks first cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ tr, past <+: tr → ∀ r : Fin count, start+r.val = tr.length → ∀ table : Str,
        live tr (targetCompletedLogicalGates lam C r.val) = some table →
        V.next (V.view x tape tr) = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
          (tup [V.view x tape tr,table])) →
      (∀ tr, past <+: tr → tr.length = start+count →
        TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (live tr n)) →
      ∀ a : Path P stepStart count,
        let full := past ++ (adaptiveRecords P actual stepStart count a past).map Prod.snd
        let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (stepStart+j)).outW.length
        let accepted := decision (adaptivePath P actual stepStart count a past ψ).1 = some (List.ofFn z)
        (accepted → hasWidth ∧ ∃! d : TargetStrictGateTape lam C, strict d a) ∧
        (hasWidth → ∀ d : TargetStrictGateTape lam C, strict d a → accepted ∧
          ∀ j < count, actual (full.take (past.length+j)) = commandAt (selected d) (full.take (past.length+j))) := by
  intro x μ v depth cap start count n actual decision order live B R hJobs hDepth state initial input keys commandAt book selected strict
    hPerm hRoster hPast hAt hOffset hBounds hGates hReports hDispatch hOutput a full hasWidth accepted
  let S := NativePacketPathFields.adaptive P actual stepStart count a past
  let view := V.view x tape full
  let ctx := tup [context view,retained view]
  let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
  let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C n ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
  have hFullLength : full.length = start+count := by
    dsimp only [full]
    rw [List.length_append,List.length_map,adaptiveRecords_length,hPast]
  have hFullPrefix : past <+: full := ⟨_,rfl⟩
  have hFrozen := hAt full hFullPrefix
  have hCuts (tr : Transcript) (hAfter : start ≤ tr.length) (hBefore : tr <+: full) :
      R.stateAt split tracks first cap tr = some state ∧ retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
    have hP : past <+: tr := List.prefix_iff_eq_take.mpr
      ((List.prefix_iff_eq_take.mp hFullPrefix).trans (by
        rw [List.prefix_iff_eq_take.mp hBefore,List.take_take,min_eq_left (hPast.trans_le hAfter)]))
    exact ⟨(hAt tr hP).1,(hAt tr hP).2.1,(hAt tr hP).2.2.1⟩
  have hNext (r : Fin count) (table : Str) :
      live (full.take (start+r.val)) (targetCompletedLogicalGates lam C r.val) = some table →
      V.next (V.view x tape (full.take (start+r.val))) = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
        (tup [V.view x tape (full.take (start+r.val)),table]) := by
    let tr := full.take (start+r.val)
    have hL : tr.length = start+r.val := List.length_take_of_le (by rw [hFullLength]; exact Nat.add_le_add_left r.isLt.le _)
    have hEarlier : past.length ≤ start+r.val := by rw [hPast]; exact Nat.le_add_right ..
    have hPrefix : past <+: tr := List.prefix_iff_eq_take.mpr
      ((List.prefix_iff_eq_take.mp hFullPrefix).trans (by dsimp only [tr]; rw [List.take_take,min_eq_left hEarlier]))
    exact hDispatch tr hPrefix r hL.symm table
  have hFinal : replay n = live full n := by
    change (((targetLiveCompiledInstructions lam C n ctx).take n).foldl _ _) = _
    rw [List.take_of_length_le (by simp only [targetLiveCompiledInstructions,List.length_map,List.length_range,le_rfl])]
    rfl
  have hOutput' : TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape full R.π (replay n) :=
    hFinal.symm ▸ hOutput full hFullPrefix hFullLength
  have hRecords (j : ℕ) (hj : j < count) :
      (full.getD (start+j) ([],[])).2.take cap = (List.ofFn (S.raw j)).take cap := by
    have h := NativePacketPathFields.adaptive_raw_at P actual stepStart count a past j hj
    change List.ofFn (S.raw j) = (full.getD (past.length+j) ([],[])).2 at h
    rw [hPast] at h
    exact congrArg (fun r : Str => r.take cap) h.symm
  have hWidths : hasWidth ↔ ∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (S.raw j)).take cap).length := by
    change (∀ j < count, _) ↔ _
    apply forall_congr'
    intro j
    refine imp_congr_right (fun hj => ?_)
    have hStep := NativePacketPathFields.adaptive_step P actual stepStart count a past j hj
    change S.step j = nativePacketProverStep P (stepStart+j) at hStep
    rw [List.length_take,List.length_ofFn,hStep]
  have hFull : (adaptivePath P actual stepStart count a past ψ).1 = full :=
    congrArg Prod.fst (adaptivePath_eq_replay P actual stepStart count a past ψ)
  change (decision (adaptivePath P actual stepStart count a past ψ).1 = some (List.ofFn z) → _) ∧
    (hasWidth → ∀ d, strict d a → (decision (adaptivePath P actual stepStart count a past ψ).1 = some (List.ofFn z)) ∧ _)
  rw [hFull]
  constructor
  · intro hAccept
    obtain ⟨hWidths',hUnique⟩ := targetSuccessfulRefinement_of_actualOutput hContext hSendContext hSeedSpec hRoots hPrepare split tracks
      hHadamard hHStep hCCZ hCStep hCmd hSend V lam C hOut tape full ambient first offsetBits gates reports S.step S.msg S.raw z
      B R hJobs hDepth state initial hPerm hRoster hCuts hOffset hBounds hFrozen.2.2.2 hFullLength hGates hReports hRecords hOutput' hAccept
    exact ⟨hWidths.mpr hWidths',hUnique⟩
  · intro hGood d hPass
    have hOrder (i : TargetCCZIndex lam C) : targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C offsetBits tape) = (book d).order i.val := by
      funext g
      exact ((d.withOutput z).padRefinement_order order i g).symm
    have hMember (i g) : targetRefinedCCZMember (book d) i.val g = selected d (i,g) := by
      let E := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz
      have h := (d.withOutput z).reindexed_member (selected d) i g
      change targetRefinedCCZMember ((d.withOutput z).padRefinement (E.symm (selected d))) i.val g = _
        at h
      rw [show E.symm (selected d) = order from E.symm_apply_apply order] at h
      exact h
    obtain ⟨hAccepted,hSent⟩ := targetSelectedGuard_onActualLayout hContext hSendContext hSeedSpec hRoots hPrepare split tracks
      hHadamard hHStep hCCZ hCStep hCmd hSend hSendH hSendZ hWrap V lam C hOut tape full ambient first offsetBits gates reports
      (book d) S.step S.msg S.raw (selected d) z B R hJobs hDepth state initial hPerm hRoster hCuts hOffset hBounds hFrozen.2.2.2
      hFullLength hGates hReports hRecords hNext hOutput' (hWidths.mp hGood) hOrder hMember hPass
    refine ⟨hAccepted,fun j hj => ?_⟩
    let tr := full.take (start+j)
    have hL : tr.length = start+j := List.length_take_of_le (by rw [hFullLength]; exact Nat.add_le_add_left hj.le _)
    rw [hPast]
    change (V.next (V.view x tape tr)).take cap = (input.command split tracks (selected d) gates reports (tr.length-start)).take cap
    rw [hL,Nat.add_sub_cancel_left]
    exact congrArg (fun s : Str => s.take cap) (hSent ⟨j,hj⟩)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetInitialPadMass


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

private theorem cvqcPrivate2_targetInitialDyad_trace {A : Type} [Fintype A] (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace = (nativePlainMass ψ : ℂ) := by
  simp only [nativePlainMass,Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

/-- The independent original starting pads average the complete target
input dyad before any target report. The same earlier rectangular
operator acts on both sides. -/
theorem targetPhysicalInitialPad_rowDensity {v lam : ℕ} {C : TargetCircuit} {Outer : Type*}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix Outer (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let pad (p : TargetPhysicalPadInput v lam C) :=
      targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C, amplitudeDensity (G *ᵥ (pad p *ᵥ ψ))) =
    (nativePlainMass ψ : ℂ) • physicalConjugation G (nativePacketUniformReference B) := by
  intro B pad
  let P := OriginalTargetPadTape π split tracks b
  let tape : TargetPhysicalPadInput v lam C ≃ P := TargetPhysicalPadInput.tapeEquiv π split tracks b
  let D (p : P) := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
  let ρ := amplitudeDensity ψ
  let row (p : P) := amplitudeDensity (G *ᵥ (D p *ᵥ ψ))
  have hRow (p : P) : row p = physicalConjugation G (D p * ρ * (D p)ᴴ) := by
    unfold row ρ amplitudeDensity
    rw [← physicalConjugation_dyad G,← physicalConjugation_dyad (D p)]
    rfl
  have hPad : (Fintype.card (OriginalTargetPadTape π split tracks b) : ℂ)⁻¹ •
      (∑ p : OriginalTargetPadTape π split tracks b, D p * ρ * (D p)ᴴ) =
      (nativePlainMass ψ : ℂ) • nativePacketUniformReference B := by
    have h := targetChronologicalInitialPad_average hOut π split tracks b ρ
    rw [show ρ.trace = (nativePlainMass ψ : ℂ) from cvqcPrivate2_targetInitialDyad_trace ψ] at h
    exact h
  change (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
    (∑ p : TargetPhysicalPadInput v lam C, row (tape p)) = _
  have hCard : Fintype.card (TargetPhysicalPadInput v lam C) = Fintype.card (OriginalTargetPadTape π split tracks b) :=
    Fintype.card_congr (TargetPhysicalPadInput.tapeEquiv π split tracks b)
  have hSum : (∑ p : TargetPhysicalPadInput v lam C, row (tape p)) =
      ∑ p : OriginalTargetPadTape π split tracks b, row p :=
    (TargetPhysicalPadInput.tapeEquiv π split tracks b).sum_comp row
  rw [hCard,hSum]
  simpa only [map_smul,map_sum,← hRow] using congrArg (physicalConjugation G) hPad

private theorem cvqcPrivate2_targetPhysicalInitialClear_mass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (order : ℕ → Fin 3 → Bool) :
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    nativePlainMass (targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E) = 1 := by
  intro E
  rw [nativePlainMass_comp_equiv,targetClearLoadedGate_mass,targetClearInitialCore_mass]
  simp [nativePlainMass,targetGatePastBasis]

/-- For the original normalized zero, H and CCZ start, the full
physical density after the earlier operator is its image of the
uniform chronological reference. -/
theorem targetPhysicalInitialClear_averageDensity {v lam : ℕ} {C : TargetCircuit} {Outer : Type*}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix Outer (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let order (j : ℕ) := if h : j < cvqcPrivate2_Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let clear : B → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
    let pad (p : TargetPhysicalPadInput v lam C) :=
      targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C, amplitudeDensity (G *ᵥ (pad p *ᵥ clear))) =
    physicalConjugation G (nativePacketUniformReference B) := by
  intro B E order clear pad
  simpa only [show nativePlainMass clear = 1 from cvqcPrivate2_targetPhysicalInitialClear_mass hOut split tracks order,
    Complex.ofReal_one,one_smul] using targetPhysicalInitialPad_rowDensity hOut π split tracks b G clear

/-- The input budget for each common target history is exactly the
original pad-averaged mass of its physical input under the same
earlier native operator. -/
theorem targetPhysicalInitialPad_refMass {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
      (∑ p : TargetPhysicalPadInput v lam C, bornWeight
        (G *ᵥ (targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0 *ᵥ ψ))) =
    nativePlainMass ψ * refMass (nativePacketUniformReference B) G := by
  intro B
  let P := OriginalTargetPadTape π split tracks b
  let _ : Fintype P := inferInstanceAs (Fintype (OriginalTargetPadTape π split tracks b))
  let tape := TargetPhysicalPadInput.tapeEquiv π split tracks b
  let pad (p : P) := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hPad (p : P) :
      refMass (pad p * ρ * (pad p)ᴴ) G = bornWeight (G *ᵥ (pad p *ᵥ ψ)) := by
    rw [show pad p * ρ * (pad p)ᴴ =
      Matrix.vecMulVec (pad p *ᵥ ψ) (star (pad p *ᵥ ψ)) from physicalConjugation_dyad (pad p) ψ ψ,
      refMass_ket]
    rfl
  have h := congrArg (fun D : Matrix B B ℂ => refMass D G)
    (targetChronologicalInitialPad_average hOut π split tracks b ρ)
  change refMass ((Fintype.card (OriginalTargetPadTape π split tracks b) : ℂ)⁻¹ •
    (∑ p : OriginalTargetPadTape π split tracks b, pad p * ρ * (pad p)ᴴ)) G =
    refMass (ρ.trace • nativePacketUniformReference B) G at h
  rw [show ρ.trace = (nativePlainMass ψ : ℂ) from cvqcPrivate2_targetInitialDyad_trace ψ, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] at h
  simp only [refMass_realScale,refMass_sum,hPad] at h
  change (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
    (∑ p : TargetPhysicalPadInput v lam C, bornWeight (G *ᵥ (pad (tape p) *ᵥ ψ))) = _
  rw [Fintype.card_congr tape, tape.sum_comp (fun p => bornWeight (G *ᵥ (pad p *ᵥ ψ)))]
  exact h

/-- For the literal clear gate-start product the reference budget is
the padded mass itself. This is the budget batch carried through
the original target high-weight estimate. -/
theorem targetPhysicalInitialClear_refMass {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let order (j : ℕ) := if h : j < cvqcPrivate2_Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let clear : B → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
      (∑ p : TargetPhysicalPadInput v lam C, bornWeight
        (G *ᵥ (targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0 *ᵥ clear))) =
    refMass (nativePacketUniformReference B) G := by
  intro B E order clear
  have h := targetPhysicalInitialPad_refMass hOut π split tracks b G clear
  have hClear : nativePlainMass clear = 1 := cvqcPrivate2_targetPhysicalInitialClear_mass hOut split tracks order
  simpa only [hClear,one_mul] using h

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPhysicalFreshCipher


set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate3_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate3_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem cvqcPrivate3_targetFreshCipher_reindex {A B : Type*} [Fintype A] [Fintype B]
    (E : A ≃ B) (old : Matrix A A ℂ) (new : Matrix B B ℂ) (clear : A → ℂ) (φ : B → ℂ)
    (hMatrix : old.submatrix E.symm E.symm = new) (hClear : clear = φ ∘ E) (x : A) :
    (old *ᵥ clear) x = (new *ᵥ φ) (E x) := by
  have h := congrFun (Matrix.submatrix_mulVec_equiv old φ E.symm E.symm) (E x)
  rw [hMatrix] at h
  change (new *ᵥ φ) (E x) = (old *ᵥ (φ ∘ E)) (E.symm (E x)) at h
  rw [E.symm_apply_apply,← hClear] at h
  exact h.symm

/-- The actual original unopened gate input is exactly the clear
resource column with the original retained H or CCZ keys in its
physical packet positions. -/
theorem targetPhysicalFreshCipher_fromAccepted {ambient lam : ℕ} {C : TargetCircuit}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (cvqcPrivate3_Last lam C)) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate3_Width lam C)) (resource : QState ambient) (support : Set (Fin ambient)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let s := targetGatePadStateAt R.π split tracks b (keys.tape R.π split tracks b) i.val i.isLt.le
      let order (j : ℕ) := if hj : j < cvqcPrivate3_Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) resource support →
      ∀ x : Qubits ambient,
        (targetGateFreshPad R.π split tracks b i (s.openFuture i).1 *ᵥ targetClearGateFresh v lam C order i)
          (targetPhysicalFreshRead input i x) = resource x := by
  intro μ v depth B R hJobs hDepth state initial resource support input keys s order hResource x
  let pad := (s.openFuture i).1
  let clear := targetClearGateFresh v lam C order i
  let row := targetPhysicalFreshRead input i x
  have hOrder : order i = b.order i := dif_pos i.isLt
  rcases hResource with ⟨q,hGate,pads,hSupport,hResource,hPads⟩ | ⟨op,hGate,bank,hResource,hSupport⟩
  · let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
    let pair := keys.hadamard j
    let E := Equiv.cast (targetGateFresh_hadamard v i q hGate)
    let φ (a : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2
    have hPad : cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard R.π split tracks b i q hGate)) pad = pair :=
      keys.tape_hadamard R.π split tracks b i q hGate
    have hM := targetGateFreshPad_hadamard R.π split tracks b i q hGate pad
    dsimp only at hM
    rw [hPad] at hM
    have hMove := cvqcPrivate3_targetFreshCipher_reindex E (targetGateFreshPad R.π split tracks b i pad)
      (packetPairPadMatrix v R.π (padComponents _ pair.1) (padComponents _ pair.2)) clear φ hM
      (funext (targetClearGateFresh_hadamard order i q hGate)) row
    let place := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
    have hRead : E row = ((ambientPacketBasis place x).1 0,(ambientPacketBasis place x).1 1) := by
      have h := targetPhysicalFreshRead_hadamard input i x q hGate
      change E row = _ at h
      rw [h]
      have hPlace : input.hadamard j = place := B.selectedPhysicalInput_hadamard R hJobs hDepth state i q hGate
      apply Prod.ext
      · funext p
        exact (congrArg (packetBit ∘ x) (congrFun hPlace (0,finProdFinEquiv p))).trans
          (ambientPacketBasis_used place x 0 p).symm
      · funext p
        exact (congrArg (packetBit ∘ x) (congrFun hPlace (1,finProdFinEquiv p))).trans
          (ambientPacketBasis_used place x 1 p).symm
    obtain ⟨L,_,_,_,hRoster,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
      lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
    have hKeys := B.selectedPadInput_hadamard R hJobs hDepth state initial j L hRoster
    have hFirst : padComponents _ pair.1 = pads 0 := hKeys.1.trans (hPads L hRoster 0).symm
    have hLast : padComponents _ pair.2 = pads 1 := hKeys.2.trans (hPads L hRoster 1).symm
    refine hMove.trans ((targetHadamardFreshPad_originalColumn R.π _ _ (E row)).trans ?_)
    rw [hFirst,hLast,hRead]
    exact (hResource x).symm
  · let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    let a := op 0
    let d := op 1
    let e := op 2
    let fresh := keys.ccz j
    let E := Equiv.cast (targetGateFresh_ccz v i a d e hGate)
    have hOp : (![a,d,e] : Fin 3 → Fin (cvqcPrivate3_Width lam C)) = op := by funext r; fin_cases r <;> rfl
    have hPad : cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz R.π split tracks b i op hGate)) pad = fresh := by
      have h := keys.tape_ccz R.π split tracks b j a d e hGate
      have hc (u w : Fin 3 → Fin (cvqcPrivate3_Width lam C)) (hu : (compiledTargetWord lam C)[i] = .ccz (u 0) (u 1) (u 2))
          (hw : (compiledTargetWord lam C)[i] = .ccz (w 0) (w 1) (w 2)) (e : u = w) :
          cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz R.π split tracks b i u hu)) pad =
          cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz R.π split tracks b i w hw)) pad := by
        cases e
        rfl
      exact (hc ![a,d,e] op hGate hGate hOp).symm.trans h
    have hM := targetGateFreshPad_ccz R.π split tracks b i op hGate pad
    dsimp only at hM
    rw [hPad] at hM
    have hCipher : clear = targetClearCCZFresh (b.order i) ∘ E := by
      funext x
      have h := targetClearGateFresh_ccz order i a d e hGate x
      rw [hOrder] at h
      exact h
    have hMove := cvqcPrivate3_targetFreshCipher_reindex E (targetGateFreshPad R.π split tracks b i pad) (targetCCZGateFreshPad R.π fresh)
      clear (targetClearCCZFresh (b.order i)) hM hCipher row
    let k := targetCCZRootOrdinal lam C i.val
    let hk := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at j)).choose
    let root := R.rootAt ⟨k,hk⟩
    let P := root.layout
    let rootPlace := targetCCZRootPlacement P hDepth (k*cczDistillationNodes depth) state
    let auxKey (r : TargetCCZAuxPacket) :=
      let origin := bank.keyOrigin r
      nativePreparedPacketKeys origin.kind v origin.bank origin.first origin.height origin.row
    have hRead := targetPhysicalFreshRead_ccz input i x a d e hGate
    have hPlaces := B.selectedPhysicalInput_ccz R hJobs hDepth state j
    change input.root j = rootPlace ∧ input.auxiliary j = P.targetUseFreshPlacement at hPlaces
    have hRootRead : (E row).1 = (ambientPacketBasis rootPlace x).1 := by
      have h : E row = _ := hRead
      rw [h]
      funext i r
      rw [ambientPacketBasis_used]
      exact congrArg (packetBit ∘ x) (congrFun hPlaces.1 (i,finProdFinEquiv r))
    have hAuxRead : (E row).2 = fun r (w : Positions v) => packetBit (x (P.targetUseFreshPlacement (r,finProdFinEquiv w))) := by
      have h : E row = _ := hRead
      rw [h]
      funext i r
      exact congrArg (packetBit ∘ x) (congrFun hPlaces.2 (i,finProdFinEquiv r))
    have hPads := B.selectedPadInput_ccz R hJobs hDepth state initial j
    have hRootPad : padComponents _ ∘ fresh.1 =
        state.live rootPlace (targetCCZRootOrigin P hDepth (k*cczDistillationNodes depth) state root.keyDigits) :=
      funext fun r => (hPads.1 r).symm
    have hAuxPad : padComponents _ ∘ fresh.2 = auxKey := funext fun r => (hPads.2 bank r).symm
    refine hMove.trans ((targetCCZGateFreshPad_originalColumn R.π fresh (b.order i) (E row)).trans ?_)
    rw [hRootRead,hAuxRead,hRootPad,hAuxPad,hResource]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPhysicalFutureCipher


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix

private abbrev cvqcPrivate4_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

private theorem cvqcPrivate4_targetFutureCipher_cast {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (order : ℕ → Fin 3 → Bool) (i : ℕ) {h h' : ℕ} (e : h = h')
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i h)
    (row : targetGateFutureBasis v lam C i h) :
    let p' := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) p
    let row' := cast (congrArg (targetGateFutureBasis v lam C i) e) row
    (targetGateFuturePad π split tracks b i h p *ᵥ targetClearGateFuture v lam C order i h) row =
      (targetGateFuturePad π split tracks b i h' p' *ᵥ targetClearGateFuture v lam C order i h') row' := by
  cases e
  rfl

private theorem cvqcPrivate4_targetPhysicalFutureRead_cast {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x : Qubits ambient)
    (i : ℕ) {h h' : ℕ} (e : h = h') (fit : i+h ≤ cvqcPrivate4_Last lam C) (fit' : i+h' ≤ cvqcPrivate4_Last lam C) :
    cast (congrArg (targetGateFutureBasis v lam C i) e) (targetPhysicalFutureRead input x i h fit) =
      targetPhysicalFutureRead input x i h' fit' := by
  cases e
  rfl

/-- The original collection of future encrypted resource columns
coincides with the independent pad product in the gate chart. -/
theorem targetPhysicalFutureCipher_product {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (order : ℕ → Fin 3 → Bool)
    (resource : Fin (cvqcPrivate4_Last lam C) → QState ambient) (x : Qubits ambient)
    (hGate : ∀ i : Fin (cvqcPrivate4_Last lam C),
      let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
      (targetGateFreshPad π split tracks b i (s.openFuture i).1 *ᵥ targetClearGateFresh v lam C order i)
        (targetPhysicalFreshRead input i x) = resource i x) :
    ∀ i (hi : i ≤ cvqcPrivate4_Last lam C),
      let s := targetGatePadStateAt π split tracks b p i hi
      (targetGateFuturePad π split tracks b i (cvqcPrivate4_Last lam C-i) s.future *ᵥ targetClearGateFuture v lam C order i (cvqcPrivate4_Last lam C-i))
          (targetPhysicalFutureRead input x i (cvqcPrivate4_Last lam C-i) (Nat.add_sub_of_le hi).le) =
        targetRemainingResources resource i x := by
  let n := cvqcPrivate4_Last lam C
  let good (i : ℕ) (hi : i ≤ n) :=
    let s := targetGatePadStateAt π split tracks b p i hi
    (targetGateFuturePad π split tracks b i (n-i) s.future *ᵥ targetClearGateFuture v lam C order i (n-i))
      (targetPhysicalFutureRead input x i (n-i) (Nat.add_sub_of_le hi).le) = targetRemainingResources resource i x
  have hLast : good n le_rfl := by
    let s := targetGatePadStateAt π split tracks b p n le_rfl
    have h := cvqcPrivate4_targetFutureCipher_cast π split tracks b order n (Nat.sub_self n) s.future
      (targetPhysicalFutureRead input x n (n-n) (Nat.add_sub_of_le (le_refl n)).le)
    change _ = (targetGateFuturePad π split tracks b n 0 _ *ᵥ targetClearGateFuture v lam C order n 0) _ at h
    refine h.trans ?_
    have hClear : targetClearGateFuture v lam C order n 0 = 1 := by
      funext a
      rw [targetClearGateFuture.eq_def]
      rfl
    rw [targetGateFuturePad,hClear,Matrix.one_mulVec,targetRemainingResources_end]
    rfl
  have hStep (i : ℕ) (hi : i < n) (h : good (i+1) hi) : good i hi.le := by
    let j : Fin n := ⟨i,hi⟩
    let s := targetGatePadStateAt π split tracks b p i hi.le
    let e := targetGateRemaining_succ j
    have hFit : i+(n-i) ≤ cvqcPrivate4_Last lam C := (Nat.add_sub_of_le hi.le).le
    have hFit' : i+((n-(i+1))+1) ≤ cvqcPrivate4_Last lam C := e ▸ hFit
    have hTail : (i+1)+(n-(i+1)) ≤ cvqcPrivate4_Last lam C := (Nat.add_sub_of_le hi).le
    let row := targetPhysicalFutureRead input x i (n-i) hFit
    have hCast := cvqcPrivate4_targetFutureCipher_cast π split tracks b order i e s.future row
    have hRow := cvqcPrivate4_targetPhysicalFutureRead_cast input x i e hFit hFit'
    let next := targetPhysicalFutureRead input x (i+1) (n-(i+1)) hTail
    have hSplit : cast (congrArg (targetGateFutureBasis v lam C i) e) row =
        (targetPhysicalFreshRead input j x,next) := hRow
    have hHead : cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) s.future = s.openFuture j := rfl
    dsimp only at hCast
    rw [hHead,hSplit] at hCast
    refine hCast.trans ?_
    have hFactor := targetGateFuturePad_clear_succ π split tracks b order i (n-(i+1)) (s.openFuture j)
      (targetPhysicalFreshRead input j x,next)
    refine hFactor.trans ?_
    rw [hGate j]
    change (targetGateFuturePad π split tracks b (i+1) (n-(i+1)) (s.openFuture j).2 *ᵥ
        targetClearGateFuture v lam C order (i+1) (n-(i+1))) next = targetRemainingResources resource (i+1) x at h
    rw [h,← targetRemainingResources_succ resource j x]
  exact fun i hi => Nat.decreasingInduction (motive := good) hStep hLast hi

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPlacementContraction


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

/-- Insert a clear physical register into the full prover basis with
an arbitrary correlated reference amplitude. The same position map
is held fixed under changes of the original independent target pads. -/
noncomputable def targetPlacedReferenceOperator {A B : Type*} [DecidableEq A]
    (read : B → A) (reference : B → ℂ) : Matrix B A ℂ :=
  Matrix.of fun x q => if read x = q then reference x else 0

theorem targetPlacedReferenceOperator_mulVec {A B : Type*} [Fintype A] [DecidableEq A]
    (read : B → A) (reference : B → ℂ) (φ : A → ℂ) (x : B) :
    (targetPlacedReferenceOperator read reference *ᵥ φ) x = reference x * φ (read x) := by
  simp only [targetPlacedReferenceOperator,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- Composition with the actual earlier operator preserves the exact
joint target factor and leaves its reference mass on the same basis. -/
theorem targetPlacedReference_afterOperator {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (read : B → A) (reference : B → ℂ) (K : Matrix C B ℂ) (φ : A → ℂ) (Ω : Matrix A A ℂ) :
    let E := targetPlacedReferenceOperator read reference
    (K * E) *ᵥ φ = K *ᵥ (fun x => reference x * φ (read x)) ∧
      refMass Ω (K * E) = refMass (E * Ω * Eᴴ) K := by
  intro E
  constructor
  · rw [← Matrix.mulVec_mulVec]
    exact congrArg (K *ᵥ ·) (funext (targetPlacedReferenceOperator_mulVec read reference φ))
  · unfold refMass
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem cvqcPrivate5_targetPlacedReference_rowGram {A B : Type*} [Fintype A] [DecidableEq A]
    (read : B → A) (reference : B → ℂ) (x y : B) :
    let E := targetPlacedReferenceOperator read reference
    (E * Eᴴ) x y = if read x = read y then reference x * star (reference y) else 0 := by
  intro E
  unfold E targetPlacedReferenceOperator
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  rw [Finset.sum_eq_single (read x)]
  · by_cases h : read x = read y
    · simp [h]
    · simp only [if_neg h,if_neg (Ne.symm h),star_zero,mul_zero]
  · intro a _ ha
    rw [if_neg (Ne.symm ha),zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Placing a completely mixed target ciphertext carries the original
spectator dyad on the same joint physical indices. The formula keeps
the off-diagonal spectator entries through every shared padded basis cell. -/
theorem targetPlacedReference_uniformDensity {A B R : Type*} [Fintype A] [DecidableEq A]
    (read : B → A) (outside : B → R) (reference : R → ℂ) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    let chart (x : B) := (read x,outside x)
    E * nativePacketUniformReference A * Eᴴ =
      (nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)).submatrix chart chart := by
  intro E chart
  rw [nativePacketUniformReference,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,chart,
    Matrix.vecMulVec_apply,Pi.star_apply,Matrix.one_apply]
  rw [show (E * Eᴴ) x y = if read x = read y then reference (outside x) * star (reference (outside y)) else 0 from
    cvqcPrivate5_targetPlacedReference_rowGram read (reference ∘ outside) x y]
  by_cases h : read x = read y <;> simp only [h,if_true,if_false,mul_one,mul_zero,zero_mul]

/-- The chronological target reference bound can be evaluated directly
on the prepared mixed ciphertext and its original carried spectator. -/
theorem targetPlacedReference_uniformMass {A B R C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (read : B → A) (outside : B → R) (reference : R → ℂ) (K : Matrix C B ℂ) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    let chart (x : B) := (read x,outside x)
    refMass (nativePacketUniformReference A) (K * E) =
      refMass ((nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)).submatrix chart chart) K := by
  intro E chart
  have hMass := (targetPlacedReference_afterOperator read (reference ∘ outside) K (0 : A → ℂ)
    (nativePacketUniformReference A)).2
  change refMass (nativePacketUniformReference A) (K * E) = refMass (E * nativePacketUniformReference A * Eᴴ) K at hMass
  rw [hMass,targetPlacedReference_uniformDensity read outside reference]

/-- The placed reference has at most the carried spectator mass.
An injective joint chart suffices, since missing chart cells have
nonnegative mass in the full product basis. -/
theorem targetPlacedReference_uniformTrace_le {A B R : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [Fintype R]
    (read : B → A) (outside : B → R) (reference : R → ℂ)
    (hChart : Function.Injective (fun x => (read x,outside x))) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    (E * nativePacketUniformReference A * Eᴴ).trace.re ≤ ∑ r, ‖reference r‖^2 := by
  intro E
  let chart : B ↪ A × R := ⟨fun x => (read x,outside x),hChart⟩
  let mass (p : A × R) := ‖reference p.2‖^2
  let weight := ((Fintype.card A : ℝ))⁻¹
  have hWeight : 0 ≤ weight := by unfold weight; positivity
  have hCast : (weight : ℂ) = (Fintype.card A : ℂ)⁻¹ := by
    simp only [weight,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hDiag (x : B) :
      ((nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)) (chart x) (chart x)).re =
        weight * mass (chart x) := by
    simp only [nativePacketUniformReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,if_true,mul_one,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← hCast]
    change (((weight : ℂ) * (mass (chart x) : ℂ))).re = _
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
  have hCells : ∑ x : B, mass (chart x) ≤ ∑ p : A × R, mass p := by
    calc
      _ = ∑ p ∈ (Finset.univ : Finset B).map chart, mass p := (Finset.sum_map _ _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => by unfold mass; positivity)
  rw [targetPlacedReference_uniformDensity read outside reference]
  change ((nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)).submatrix chart chart).trace.re ≤ _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum,hDiag,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hCells hWeight).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc,show weight = (Fintype.card A : ℝ)⁻¹ from rfl,inv_mul_cancel₀ hCard,one_mul]

/-- Every retained earlier instrument branch uses the same placed
chronological reference. Summing its refined records costs at most the
norm of the original carried amplitude. -/
theorem targetPlacedReference_uniformFamilyMass_le {A B R C S : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype R] [Fintype C] [Fintype S]
    (read : B → A) (outside : B → R) (reference : R → ℂ)
    (hChart : Function.Injective (fun x => (read x,outside x)))
    (K : S → Matrix C B ℂ) (hK : (∑ s, (K s)ᴴ * K s) ≤ 1) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    (∑ s, refMass (nativePacketUniformReference A) (K s * E)) ≤ ∑ r, ‖reference r‖^2 := by
  intro E
  let Ω := nativePacketUniformReference A
  let ρ := E * Ω * Eᴴ
  have hρ : ρ.PosSemidef := (nativePacketUniformReference_posSemidef A).mul_mul_conjTranspose_same E
  have hMass (s : S) : refMass Ω (K s * E) = refMass ρ (K s) :=
    (targetPlacedReference_afterOperator read (reference ∘ outside) (K s) (0 : A → ℂ) Ω).2
  calc
    _ = ∑ s, refMass ρ (K s) := Finset.sum_congr rfl fun s _ => hMass s
    _ ≤ _ := (referenceMass_family_le ρ hρ K hK).trans
      (targetPlacedReference_uniformTrace_le read outside reference hChart)

/-- The positive ideal prepared product supplies one common zero-step
operator for the original target column. It can retain every prior
literal prover operation and arbitrary spectator/reference amplitude. -/
theorem targetOriginalPhysicalProduct_afterOperator {v lam ambient n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (order : ℕ → Fin 3 → Bool)
    (read : Qubits ambient → TargetGateBoundaryBasis v lam C Unit 0)
    (reference : QState ambient) (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let base := fun _ : Unit => (1 : ℂ)
    let clear : B 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore base) ∘ E
    let physical : QState ambient := fun x =>
      reference x * ((∏ q, cipherBasis v π (padComponents _ (p.1 q)) false ((read x).1 q)) *
        (targetGateFuturePad π split tracks b 0 (compiledTargetWord lam C).length p.2 *ᵥ
          targetClearGateFuture v lam C order 0 (compiledTargetWord lam C).length) (read x).2.1)
    let G : Matrix (Qubits n) (B 0) ℂ := K * targetPlacedReferenceOperator (E.symm ∘ read) reference
    K *ᵥ physical = G *ᵥ (targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0 *ᵥ clear) := by
  intro B E base clear physical G
  let ψ := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0 *ᵥ clear
  have hPoint (x : Qubits ambient) : reference x * ψ (E.symm (read x)) = physical x := by
    have h := targetChronologicalInitialPad_clearProduct Unit hOut π split tracks b p (1 : Matrix Unit Unit ℂ)
      order base (E.symm (read x))
    change ψ (E.symm (read x)) = _ at h
    rw [E.apply_symm_apply,Matrix.one_mulVec] at h
    unfold base at h
    rw [mul_one] at h
    exact congrArg (reference x * ·) h
  have hPlace := (targetPlacedReference_afterOperator (E.symm ∘ read) reference K ψ
    (nativePacketUniformReference (B 0))).1
  exact (congrArg (K *ᵥ ·) (funext hPoint)).symm.trans hPlace.symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetInitializedCipherPlacement


set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker
attribute [local irreducible] protocolScale

private abbrev cvqcPrivate6_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate6_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- After uniform original target pads, the physical register and
carried reference retain the exact joint prepared covariance under any
common earlier matrix. -/
theorem targetPhysicalInitialClear_placedAverageDensity {v lam ambient : ℕ} {C : TargetCircuit} {Outer : Type*}
    (input : TargetSelectedPhysicalInput v lam C ambient) (η : TargetInitialOutside input → ℂ)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (K : Matrix Outer (Qubits ambient) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let read (x : Qubits ambient) : B := e.symm (targetPhysicalInitialRead input x)
    let outside (x : Qubits ambient) : TargetInitialOutside input := fun w => x w.val
    let placed := targetPlacedReferenceOperator read (η ∘ outside)
    let order (j : ℕ) := if h : j < cvqcPrivate6_Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let clear : B → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ e
    let pad (p : TargetPhysicalPadInput v lam C) :=
      targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0
    let joint (x : Qubits ambient) := (read x,outside x)
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C, amplitudeDensity ((K * placed) *ᵥ (pad p *ᵥ clear))) =
    physicalConjugation K ((nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix joint joint) := by
  intro B e read outside placed order clear pad joint
  have h := targetPhysicalInitialClear_averageDensity hOut π split tracks b (K * placed)
  refine h.trans ?_
  have hCov := targetPlacedReference_uniformDensity read outside η
  change placed * nativePacketUniformReference B * placedᴴ =
    (nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix joint joint at hCov
  change (K * placed) * nativePacketUniformReference B * (K * placed)ᴴ =
    K * (nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix joint joint * Kᴴ
  rw [← hCov,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A trace-nonincreasing family at the original target boundary has a
common budget on the genuine outside wires, summed over its refined
records. -/
theorem targetPhysicalInitialPlaced_familyMass_le {v lam ambient : ℕ} {C : TargetCircuit}
    {Outer S : Type*} [Fintype Outer] [Fintype S]
    (input : TargetSelectedPhysicalInput v lam C ambient) (η : TargetInitialOutside input → ℂ)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (K : S → Matrix Outer (Qubits ambient) ℂ) (hK : (∑ s, (K s)ᴴ * K s) ≤ 1) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let read (x : Qubits ambient) : B := e.symm (targetPhysicalInitialRead input x)
    let outside (x : Qubits ambient) : TargetInitialOutside input := fun w => x w.val
    let placed := targetPlacedReferenceOperator read (η ∘ outside)
    (∑ s, refMass (nativePacketUniformReference B) (K s * placed)) ≤ targetInitialOutsideMass input η := by
  intro B e read outside placed
  let _ : Nonempty B := ⟨read (fun _ => false)⟩
  have hInjective : Function.Injective (fun x => (read x,outside x)) := by
    intro x y h
    have hCore : read x = read y := congrArg Prod.fst h
    have hRest : outside x = outside y := congrArg Prod.snd h
    exact targetPhysicalInitialRead_joint_injective input (Prod.ext (e.symm.injective hCore) hRest)
  exact targetPlacedReference_uniformFamilyMass_le read outside η hInjective K hK

/-- The initial read's packet coordinates are exactly the initialized
live bank and the supports of all actual frozen original resources. -/
theorem targetInitializedPhysicalWires_eq {lam ambient : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (orders : Fin (cvqcPrivate6_Last lam C) → Fin 3 → Bool) (resource : Fin (cvqcPrivate6_Last lam C) → QState ambient)
      (support : Fin (cvqcPrivate6_Last lam C) → Set (Fin ambient)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (orders i) (resource i) (support i)) →
      input.initialWires = Set.range input.initial ∪ targetActiveFutureWires support 0 := by
  intro μ v depth B R hJobs hDepth state orders resource support input hResource
  have hHadamard (i : TargetHadamardIndex lam C) : support i.val = Set.range (input.hadamard i) := by
    rcases hResource i.val with ⟨q,hGate,pads,hSupport,_,_⟩ | ⟨op,hGate,bank,hColumn,hSupport⟩
    · have hPlace : input.hadamard i = (targetHadamardResourceAddress v depth lam C i.val q hGate).trans B.place :=
        B.selectedPhysicalInput_hadamard R hJobs hDepth state i.val q hGate
      exact hSupport.trans (congrArg Set.range hPlace).symm
    · have hTag := i.2
      simp only [hGate,PhysicalEmitter.gateTag,Bool.true_eq_false] at hTag
  have hCCZ (i : TargetCCZIndex lam C) : support i.val = Set.range (input.root i) ∪ Set.range (input.auxiliary i) := by
    rcases hResource i.val with ⟨q,hGate,pads,hSupport,hColumn,hPads⟩ | ⟨op,hGate,bank,hColumn,hSupport⟩
    · exact (i.2 (by rw [hGate]; rfl)).elim
    · let k := targetCCZRootOrdinal lam C i.val.val
      let hk := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at i)).choose
      let P := (R.rootAt ⟨k,hk⟩).layout
      let root := targetCCZRootPlacement P hDepth (k*cczDistillationNodes depth) state
      have hPlace : input.root i = root ∧ input.auxiliary i = P.targetUseFreshPlacement :=
        B.selectedPhysicalInput_ccz R hJobs hDepth state i
      have hSupport' : support i.val = Set.range root ∪ Set.range P.targetUseFreshPlacement := hSupport
      exact hSupport'.trans (congrArg₂ (· ∪ ·) (congrArg Set.range hPlace.1).symm (congrArg Set.range hPlace.2).symm)
  ext w
  constructor
  · rintro (h | ⟨i,h⟩ | ⟨i,h⟩ | ⟨i,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val,Nat.zero_le _,(hHadamard i).symm ▸ h⟩
    · exact Or.inr ⟨i.val,Nat.zero_le _,(hCCZ i).symm ▸ Or.inl h⟩
    · exact Or.inr ⟨i.val,Nat.zero_le _,(hCCZ i).symm ▸ Or.inr h⟩
  · rintro (h | ⟨i,_,h⟩)
    · exact Or.inl h
    · cases hGate : (compiledTargetWord lam C)[i] with
      | h q =>
        let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
        exact Or.inr (Or.inl ⟨j,hHadamard j ▸ h⟩)
      | ccz a d e =>
        let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
        have hOn : w ∈ Set.range (input.root j) ∪ Set.range (input.auxiliary j) := hCCZ j ▸ h
        exact Or.inr (Or.inr (hOn.elim (fun r => Or.inl ⟨j,r⟩) (fun p => Or.inr ⟨j,p⟩)))

/-- Keep an explicitly supplied reference amplitude fixed while
placing the independently padded, original ideal target packets. -/
theorem targetInitializedResidueCipherPlacement {lam ambient : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate6_Width lam C)) (resources : Fin (cvqcPrivate6_Last lam C) → QState ambient)
      (support : Fin (cvqcPrivate6_Last lam C) → Set (Fin ambient)) (φ reference : QState ambient),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let order (j : ℕ) := if hj : j < cvqcPrivate6_Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let L := targetChronologicalBasis v lam C Unit hOut split tracks
      let clear : L 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
      let pad := targetChronologicalPad hOut R.π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      let read (x : Qubits ambient) := E.symm (targetPhysicalInitialRead input x)
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      (∀ x : Qubits ambient, φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v R.π (initial q) false ((targetPhysicalInitialRead input x).1 q)) *
        reference x) →
      ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
        K *ᵥ φ = (K * targetPlacedReferenceOperator read reference) *ᵥ (pad *ᵥ clear) := by
  intro μ v depth B R hJobs hDepth state initial resources support φ reference input keys p order E L clear pad read hResources hInput n K
  let chart := targetPhysicalInitialRead input
  let physical : QState ambient := fun x =>
    reference x * ((∏ q, cipherBasis v R.π (padComponents _ (p.1 q)) false ((chart x).1 q)) *
      (targetGateFuturePad R.π split tracks b 0 (cvqcPrivate6_Last lam C) p.2 *ᵥ targetClearGateFuture v lam C order 0 (cvqcPrivate6_Last lam C)) (chart x).2.1)
  have hCore : φ = physical := by
    funext x
    have hF :
        (targetGateFuturePad R.π split tracks b 0 (cvqcPrivate6_Last lam C) p.2 *ᵥ targetClearGateFuture v lam C order 0 (cvqcPrivate6_Last lam C)) (chart x).2.1 =
          targetRemainingResources resources 0 x :=
      targetPhysicalFutureCipher_product input R.π split tracks b p order resources x
        (fun i => targetPhysicalFreshCipher_fromAccepted split tracks b i B R hJobs hDepth state initial (resources i) (support i) (hResources i) x)
        0 (Nat.zero_le _)
    have hPad (q : Fin (cvqcPrivate6_Width lam C)) : padComponents _ (p.1 q) = initial q :=
      (padComponents (Positions v)).apply_symm_apply _
    unfold physical
    rw [hF,hInput x]
    simp only [hPad]
    ac_rfl
  rw [hCore]
  exact targetOriginalPhysicalProduct_afterOperator hOut R.π split tracks b p order chart reference K

/-- An original clean prepared target product, with its carried
spectator amplitude, is exactly the input column for the original
whole-word Pauli expansion. The earlier native operator and the
spectator are part of the explicit rectangular ciphertext operator. -/
theorem targetInitializedJointCipherPlacement {lam ambient : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate6_Width lam C)) (resources : Fin (cvqcPrivate6_Last lam C) → QState ambient)
      (support : Fin (cvqcPrivate6_Last lam C) → Set (Fin ambient)) (φ : QState ambient),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let order (j : ℕ) := if hj : j < cvqcPrivate6_Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let L := targetChronologicalBasis v lam C Unit hOut split tracks
      let clear : L 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
      let pad := targetChronologicalPad hOut R.π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      let read (x : Qubits ambient) := E.symm (targetPhysicalInitialRead input x)
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      TargetInitializedJoint B.place resources support R.π initial φ →
      ∃ reference : QState ambient,
        (∀ x y : Qubits ambient,
          (∀ w ∉ Set.range input.initial ∪ targetActiveFutureWires support 0, x w = y w) → reference x = reference y) ∧
        ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
          K *ᵥ φ = (K * targetPlacedReferenceOperator read reference) *ᵥ (pad *ᵥ clear) := by
  intro μ v depth B R hJobs hDepth state initial resources support φ input keys p order E L clear pad read hResources hInit
  obtain ⟨residue,hSupport,hInput⟩ := hInit
  let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
  let reference (x : Qubits ambient) := residue (ambientPacketBasis place x).2
  refine ⟨reference,?_,?_⟩
  · intro x y h
    apply hSupport
    intro j hj
    have hw : j.val ∉ Set.range input.initial ∪ targetActiveFutureWires support 0 := by
      exact fun h => h.elim j.2 hj
    exact h j.val hw
  · have hFactor (x : Qubits ambient) : φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v R.π (initial q) false ((targetPhysicalInitialRead input x).1 q)) * reference x := by
      have hI (q : Fin (cvqcPrivate6_Width lam C)) : (targetPhysicalInitialRead input x).1 q = (ambientPacketBasis place x).1 q := by
        funext w
        rw [ambientPacketBasis_used]
        rfl
      simpa only [hI] using hInput x
    exact targetInitializedResidueCipherPlacement hOut split tracks b B R hJobs hDepth state initial
      resources support φ reference hResources hFactor

/-- A clean original target product carries a reference on exactly
the outside wires. The original normalized ciphertext covariance uses
at most the squared norm of that reference, with the same placed
operator as the exact initialized ket. -/
theorem targetInitializedJointCipherPlacement_uniformReference {lam ambient : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (cvqcPrivate6_Width lam C)) (resources : Fin (cvqcPrivate6_Last lam C) → QState ambient)
      (support : Fin (cvqcPrivate6_Last lam C) → Set (Fin ambient)) (φ : QState ambient),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let order (j : ℕ) := if hj : j < cvqcPrivate6_Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let L := targetChronologicalBasis v lam C Unit hOut split tracks
      let clear : L 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
      let pad := targetChronologicalPad hOut R.π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      let read (x : Qubits ambient) : L 0 := E.symm (targetPhysicalInitialRead input x)
      let Outside := TargetInitialOutside input
      let outside (x : Qubits ambient) : Outside := fun w => x w.val
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      TargetInitializedJoint B.place resources support R.π initial φ →
      ∃ η : Outside → ℂ,
        let A := targetPlacedReferenceOperator read (η ∘ outside)
        (∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ), K *ᵥ φ = (K * A) *ᵥ (pad *ᵥ clear)) ∧
          (A * nativePacketUniformReference (L 0) * Aᴴ).trace.re ≤ targetInitialOutsideMass input η := by
  intro μ v depth B R hJobs hDepth state initial resources support φ input keys p order E L clear pad read Outside outside hResources hInit
  obtain ⟨reference,hSupport,hState⟩ := targetInitializedJointCipherPlacement hOut split tracks b B R hJobs hDepth state
    initial resources support φ hResources hInit
  have hSet := targetInitializedPhysicalWires_eq B R hJobs hDepth state b.order resources support hResources
  have hRef (x y : Qubits ambient) (h : ∀ w ∈ {w : Fin ambient | w ∉ input.initialWires}, x w = y w) :
      reference x = reference y := by
    apply hSupport x y
    intro w hw
    exact h w (fun e => hw (hSet ▸ e))
  obtain ⟨η,hη⟩ := targetHistory_restrict {w : Fin ambient | w ∉ input.initialWires} reference hRef
  have hReference : reference = η ∘ outside := funext hη
  have hInjective : Function.Injective (fun x => (read x,outside x)) := by
    intro x y h
    have hCore : read x = read y := congrArg Prod.fst h
    have hRest : outside x = outside y := congrArg Prod.snd h
    apply targetPhysicalInitialRead_joint_injective input
    exact Prod.ext (E.symm.injective hCore) hRest
  refine ⟨η,?_,?_⟩
  · intro n K
    rw [← hReference]
    exact hState n K
  · let _ : Nonempty (L 0) := ⟨read (fun _ => false)⟩
    unfold targetInitialOutsideMass
    exact targetPlacedReference_uniformTrace_le read outside η hInjective

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix

/-- The disclosed ordered real copies fix the same original target
positions even when the private roster keys and permutation differ. -/
theorem TargetAcceptedLayout.place_eq_of_publicSelection {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B D : TargetAcceptedLayout v depth ambient lam C) (hBase : B.base = D.base)
    (hSelected : ∀ j : Fin (protocolPreparationJobs lam C).length,
      ((preparationRosterRevealRows v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes).getD j.val ([],[])).2 =
      ((preparationRosterRevealRows v depth D.bits D.perm (protocolPreparationJobs lam C) D.tapes).getD j.val ([],[])).2) :
    B.place = D.place := by
  rcases B with ⟨bits,base,rounds,perm,tapes,keys,hLen,hData,hKeys,hDigits⟩
  rcases D with ⟨bits',base',rounds',perm',tapes',keys',hLen',hData',hKeys',hDigits'⟩
  change base = base' at hBase
  subst base'
  exact preparationRosterWirePlacement_eq_of_publicSelection v depth base ambient (protocolPreparationJobs lam C)
    bits rounds bits' rounds' perm perm' tapes keys tapes' keys' hLen hLen' hData hData' hKeys hKeys' hSelected

private theorem cvqcPrivate7_preparationRosterWirePlacement_apply_of_roster {v depth ambient : ℕ}
    {jobs jobs' : List PreparationTreeKind} (hJobs : jobs = jobs')
    (bits base rounds bits' base' rounds' : ℕ) (perm perm' : Equiv.Perm (Fin (3*7^v)))
    (tapes keys tapes' keys' : List Str) (hLen : jobs.length = tapes.length) (hLen' : jobs'.length = tapes'.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits perm jobs tapes) ≤ ambient)
    (hData' : base'+mbqcPlanVertices (preparationRosterPlans v depth bits' perm' jobs' tapes') ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 rounds (preparationRosterPlans v depth bits perm jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (hKeys' : ((mbqcVerifierCopies 0 0 rounds' (preparationRosterPlans v depth bits' perm' jobs' tapes')).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys'.length)
    (hRoster : preparationSelectedRosterBank v base jobs (preparationRosterRevealRows v depth bits perm jobs tapes)
      (mbqcVerifierCopies 0 0 rounds (preparationRosterPlans v depth bits perm jobs tapes)) keys =
      preparationSelectedRosterBank v base' jobs' (preparationRosterRevealRows v depth bits' perm' jobs' tapes')
        (mbqcVerifierCopies 0 0 rounds' (preparationRosterPlans v depth bits' perm' jobs' tapes')) keys')
    (a : PreparedRosterAddress v depth jobs) :
    preparationRosterWirePlacement v depth bits base ambient rounds perm jobs tapes keys hLen hData hKeys a =
      preparationRosterWirePlacement v depth bits' base' ambient rounds' perm' jobs' tapes' keys' hLen' hData' hKeys'
        ((Equiv.cast (congrArg (PreparedRosterAddress v depth) hJobs)) a) := by
  subst jobs'
  exact DFunLike.congr_fun (preparationRosterWirePlacement_eq_of_roster v depth ambient jobs bits base rounds bits' base' rounds'
    perm perm' tapes keys tapes' keys' hLen hLen' hData hData' hKeys hKeys' hRoster) a

private theorem cvqcPrivate7_targetCCZPlaces_eq_of_originalCharts {v depth ambient lam : ℕ} {C : TargetCircuit}
    {before after before' after' : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (B D : TargetAcceptedLayout v depth ambient lam C) (hPlace : B.place = D.place)
    (hL : cczGlobalJobs depth before after = protocolPreparationJobs lam C)
    (hQ : cczGlobalJobs depth before' after' = protocolPreparationJobs lam C)
    (hCut : before.length = before'.length) (hLB : L.roster = B.roster) (hQD : Q.roster = D.roster)
    (hDepth : 0 < depth) (first : ℕ) (s t : NativeCCZKeyState v)
    (hMembers : cczStateMembers (depth := depth) first s.verifierState = cczStateMembers (depth := depth) first t.verifierState) :
    targetCCZRootPlacement L hDepth first s = targetCCZRootPlacement Q hDepth first t ∧
    L.targetUseFreshPlacement = Q.targetUseFreshPlacement := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq (hL.trans hQ.symm) hCut
  let jobs := cczGlobalJobs depth before after
  let left := preparationRosterWirePlacement v depth L.bits L.base ambient L.sourceRounds L.π jobs L.tapes L.keys
    L.tapes_length L.dataFits L.keysFit
  let right := preparationRosterWirePlacement v depth Q.bits Q.base ambient Q.sourceRounds Q.π jobs Q.tapes Q.keys
    Q.tapes_length Q.dataFits Q.keysFit
  have hGlobal : left = right := by
    apply Function.Embedding.ext
    intro a
    have hLeft := cvqcPrivate7_preparationRosterWirePlacement_apply_of_roster hL L.bits L.base L.sourceRounds B.bits B.base B.sourceRounds
      L.π B.perm L.tapes L.keys B.tapes B.keys L.tapes_length B.tapesLength L.dataFits B.dataFits L.keysFit B.keysFit hLB a
    have hRight := cvqcPrivate7_preparationRosterWirePlacement_apply_of_roster hL Q.bits Q.base Q.sourceRounds D.bits D.base D.sourceRounds
      Q.π D.perm Q.tapes Q.keys D.tapes D.keys Q.tapes_length D.tapesLength Q.dataFits D.dataFits Q.keysFit D.keysFit hQD a
    refine hLeft.trans ?_
    change B.place ((Equiv.cast (congrArg (PreparedRosterAddress v depth) hL)) a) = right a
    rw [hPlace]
    exact hRight.symm
  constructor
  · unfold targetCCZRootPlacement
    rw [hMembers]
    unfold CCZGlobalPreparationLayout.place
    exact congrArg (fun global => CCZTreeNode.placePackets
      (cczRetainedPacket (cczTreeRoot hDepth) (cczStateMembers first t.verifierState))
      ((⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩ :
        CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs).trans global)) hGlobal
  · unfold CCZGlobalPreparationLayout.targetUseFreshPlacement
    exact congrArg (fun global =>
      (⟨fun a => targetCCZFreshPreparedAddress v depth before after a.1 a.2,
        targetCCZFreshPreparedAddress_injective v depth before after⟩ :
        TargetCCZAuxPacket × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs).trans global) hGlobal

private theorem cvqcPrivate7_targetSelectedPhysicalInput_ext {v lam ambient : ℕ} {C : TargetCircuit}
    (L R : TargetSelectedPhysicalInput v lam C ambient)
    (hInitial : L.initial = R.initial) (hHadamard : L.hadamard = R.hadamard)
    (hRoot : L.root = R.root) (hAux : L.auxiliary = R.auxiliary) : L = R := by
  cases L
  cases R
  cases hInitial
  cases hHadamard
  cases hRoot
  cases hAux
  rfl

/-- The common prepared wire placement and selected member choices
fix the physical chart for each original target announcement. -/
theorem TargetAcceptedLayout.selectedPhysicalInput_eq_of_place {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B D : TargetAcceptedLayout v depth ambient lam C) (R S : NativeCCZRun v depth ambient)
    (hR : R.jobs = protocolPreparationJobs lam C) (hS : S.jobs = protocolPreparationJobs lam C)
    (hDepth : 0 < depth) (s t : NativeCCZKeyState v)
    (hPlace : B.place = D.place) (hBR : B.roster = R.roster) (hDS : D.roster = S.roster)
    (hMembers : ∀ i : TargetCCZIndex lam C,
      let first := (targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes depth
      cczStateMembers (depth := depth) first s.verifierState = cczStateMembers (depth := depth) first t.verifierState) :
    B.selectedPhysicalInput R hR hDepth s = D.selectedPhysicalInput S hS hDepth t := by
  let left := B.selectedPhysicalInput R hR hDepth s
  let right := D.selectedPhysicalInput S hS hDepth t
  have hInitial : left.initial = right.initial := congrArg
    (fun place => ((targetInitialLiveGeometry v depth lam C).place.trans place :
      Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) → Fin ambient)) hPlace
  have hHadamard : left.hadamard = right.hadamard := by
    funext i
    unfold left right TargetAcceptedLayout.selectedPhysicalInput
    dsimp only
    rw [hPlace]
  have hCCZ (i : TargetCCZIndex lam C) : left.root i = right.root i ∧ left.auxiliary i = right.auxiliary i := by
    let j := targetCCZRootIndexEquiv lam C i
    let l := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hR.symm) j
    let r := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hS.symm) j
    let L := R.rootAt l
    let Q := S.rootAt r
    have hJobEq : L.before.length = Q.before.length := by
      have hLeft : (cczRootJobIndices R.jobs)[j.val]? = some L.before.length :=
        (List.getElem?_eq_getElem l.isLt).trans (congrArg some L.prefixLength.symm)
      have hRight : (cczRootJobIndices S.jobs)[j.val]? = some Q.before.length :=
        (List.getElem?_eq_getElem r.isLt).trans (congrArg some Q.prefixLength.symm)
      rw [hR] at hLeft
      rw [hS] at hRight
      exact Option.some.inj (hLeft.symm.trans hRight)
    obtain ⟨hRoots,hAux⟩ := cvqcPrivate7_targetCCZPlaces_eq_of_originalCharts L.layout Q.layout B D hPlace
      (L.jobsEq.symm.trans hR) (Q.jobsEq.symm.trans hS) hJobEq (L.rosterEq.trans hBR.symm) (Q.rosterEq.trans hDS.symm)
      hDepth (j.val*cczDistillationNodes depth) s t (hMembers i)
    exact ⟨congrArg DFunLike.coe hRoots,congrArg DFunLike.coe hAux⟩
  exact cvqcPrivate7_targetSelectedPhysicalInput_ext left right hInitial hHadamard
    (funext fun i => (hCCZ i).1) (funext fun i => (hCCZ i).2)

/-- Fixing the disclosed real-copy indices and final public root
member choices fixes every target announcement across the original
private permutations, priorities, and packet pads. -/
theorem TargetAcceptedLayout.selectedPhysicalInput_eq_of_publicSelection {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B D : TargetAcceptedLayout v depth ambient lam C) (R S : NativeCCZRun v depth ambient)
    (hR : R.jobs = protocolPreparationJobs lam C) (hS : S.jobs = protocolPreparationJobs lam C)
    (hDepth : 0 < depth) (s t : NativeCCZKeyState v)
    (hBase : B.base = D.base) (hBR : B.roster = R.roster) (hDS : D.roster = S.roster)
    (hSelected : ∀ j : Fin (protocolPreparationJobs lam C).length,
      ((preparationRosterRevealRows v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes).getD j.val ([],[])).2 =
      ((preparationRosterRevealRows v depth D.bits D.perm (protocolPreparationJobs lam C) D.tapes).getD j.val ([],[])).2)
    (hMembers : ∀ i : TargetCCZIndex lam C,
      let first := (targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes depth
      cczStateMembers (depth := depth) first s.verifierState = cczStateMembers (depth := depth) first t.verifierState) :
    B.selectedPhysicalInput R hR hDepth s = D.selectedPhysicalInput S hS hDepth t :=
  B.selectedPhysicalInput_eq_of_place D R S hR hS hDepth s t
    (B.place_eq_of_publicSelection D hBase hSelected) hBR hDS hMembers

/-- After the original accepted route has identified the selected
physical command at each clock, its strict trace can use one common
prefix of that length throughout the hidden key average. -/
theorem targetNativeSelectedPath_trace_prefix_congr {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (z : Qubits C.outW.length)
    (P : Prover) (send : ℕ → Str) (start : ℕ) (past common : Transcript) (hClock : past.length = common.length)
    (a : Path P start (targetReadRounds lam C).length)
    (mask : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let count := (targetReadRounds lam C).length
    let next := send ∘ List.length
    let path (history : Transcript) := targetNativePauliPath_adaptive π cap b z P next start a history
    let K (history : Transcript) := adaptivePathKraus P next start count a history
    (if (path past).passes 0 count mask then (K past * ρ * (K past)ᴴ).trace else 0) =
      if (path common).passes 0 count mask then (K common * ρ * (K common)ᴴ).trace else 0 := by
  intro count next path K
  have hPass : (path past).passes 0 count mask ↔ (path common).passes 0 count mask :=
    targetNativePauliPath_adaptive_passes_prefix_congr π cap b z P next next start a past common mask
  have hK : K past = K common := adaptivePathKraus_eq_of_clock P send start count a past common hClock
  simp only [hPass,hK]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeTargetCutDensity


set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The original raw histories through the two guarded prefix cuts. -/
abbrev ProtocolNativeTargetCutPath (front prior : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (start : ℕ) :=
  let x := commonInput lam C
  Path P start (front.rounds x-start) × Path P (front.rounds x) (prior.rounds x-front.rounds x)

/-- The exact accepted input density at the original target boundary.
Both earlier checks are imposed on the same original path history. -/
noncomputable def protocolNativeTargetCutTransfer
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (path : ProtocolNativeTargetCutPath front prior P lam C start) :
    Transcript × Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let firstCount := front.rounds x-start
  let secondCount := prior.rounds x-front.rounds x
  let first := adaptiveResourceHistory P next start firstCount path.1 history
  let last := adaptiveResourceHistory P next (front.rounds x) secondCount path.2 first
  let A := adaptivePathKraus P next start firstCount path.1 history
  let B := adaptivePathKraus P next (front.rounds x) secondCount path.2 first
  (last, if (front.output (front.view x tape first)).isSome && (prior.output (prior.view x tape last)).isSome
    then B * (A * ρ * Aᴴ) * Bᴴ else 0)

private theorem cvqcPrivate8_adaptiveCut_trace_sum (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (∑ a : Path P start count, ((adaptivePathKraus P next start count a history) * ρ *
        (adaptivePathKraus P next start count a history)ᴴ).trace.re) = ρ.trace.re := by
  let A (a : Path P start count) := adaptivePathKraus P next start count a history
  calc
    _ = ∑ a : Path P start count, ((A a)ᴴ * A a * ρ).trace.re :=
      Finset.sum_congr rfl fun a _ => congrArg Complex.re ((Matrix.trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc]))
    _ = _ := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
      change ((∑ a : Path P start count, (A a)ᴴ * A a) * ρ).trace.re = _
      rw [show (∑ a : Path P start count, (A a)ᴴ * A a) = 1 from adaptivePathKraus_gram P next start count history,
        Matrix.one_mul]

theorem protocolNativeTargetCutTransfer_pos
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hρ : ρ.PosSemidef) (path : ProtocolNativeTargetCutPath front prior P lam C start) :
    (protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path).2.PosSemidef := by
  unfold protocolNativeTargetCutTransfer
  dsimp only
  split
  · exact (hρ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _
  · exact Matrix.PosSemidef.zero

/-- Summing the original accepted front and resource histories spends
at most the entering trace, with the adaptive prover kept fixed. -/
theorem protocolNativeTargetCutTransfer_total_le
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hρ : ρ.PosSemidef) :
    (∑ path : ProtocolNativeTargetCutPath front prior P lam C start,
      (protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path).2.trace.re) ≤ ρ.trace.re := by
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let firstCount := front.rounds x-start
  let secondCount := prior.rounds x-front.rounds x
  let A (a : Path P start firstCount) := adaptivePathKraus P next start firstCount a history
  let first (a : Path P start firstCount) := adaptiveResourceHistory P next start firstCount a history
  let B (a : Path P start firstCount) (b : Path P (front.rounds x) secondCount) :=
    adaptivePathKraus P next (front.rounds x) secondCount b (first a)
  let enter (a : Path P start firstCount) := A a * ρ * (A a)ᴴ
  have hEntry (a : Path P start firstCount) : (enter a).PosSemidef := hρ.mul_mul_conjTranspose_same _
  change (∑ path : Path P start firstCount × Path P (front.rounds x) secondCount, _) ≤ _
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : Path P start firstCount, ∑ b : Path P (front.rounds x) secondCount,
      (B a b * enter a * (B a b)ᴴ).trace.re := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      unfold protocolNativeTargetCutTransfer
      dsimp only
      split
      · exact le_rfl
      · rw [Matrix.trace_zero,Complex.zero_re]
        exact (Complex.nonneg_iff.mp ((hEntry a).mul_mul_conjTranspose_same (B a b)).trace_nonneg).1
    _ = ∑ a : Path P start firstCount, (enter a).trace.re :=
      Finset.sum_congr rfl fun a _ => cvqcPrivate8_adaptiveCut_trace_sum P next (front.rounds x) secondCount (first a) (enter a)
    _ = _ := cvqcPrivate8_adaptiveCut_trace_sum P next start firstCount history ρ

/-- The actual weighted source continuation can be read from one
common table of target-boundary densities, including signed entries. -/
theorem protocolNativeTargetCutTransfer_weighted {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (decode : Str → Option O) (weight : O → ℝ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace =
      ∑ path : ProtocolNativeTargetCutPath front prior P lam C start,
        let row := protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path
        ∑ o, (weight o : ℂ) * nativeAcceptedOutput P next output (prior.rounds x) (targetReadRounds lam C).length row.1 row.2 o := by
  intro x next output
  rw [protocolNativeWeightedTargetCuts_trace]
  let aCount := front.rounds x-start
  let bCount := prior.rounds x-front.rounds x
  conv_rhs =>
    change ∑ path : Path P start aCount × Path P (front.rounds x) bCount, _
    rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let first := adaptiveResourceHistory P next start aCount a history
  let A := adaptivePathKraus P next start aCount a history
  let last (b : Path P (front.rounds x) bCount) := adaptiveResourceHistory P next (front.rounds x) bCount b first
  let B (b : Path P (front.rounds x) bCount) := adaptivePathKraus P next (front.rounds x) bCount b first
  let admitFront := (front.output (front.view x tape first)).isSome
  let admitPrior (b : Path P (front.rounds x) bCount) := (prior.output (prior.view x tape (last b))).isSome
  let state (b : Path P (front.rounds x) bCount) := B b * (A * ρ * Aᴴ) * (B b)ᴴ
  let cut := prior.rounds x
  let count := (targetReadRounds lam C).length
  let E (b : Path P (front.rounds x) bCount) :=
    nativeAcceptedWeightedEffect P next output cut count (last b) weight
  let F (b : Path P (front.rounds x) bCount) := nativeAcceptedOutput P next output cut count (last b)
  change (if admitFront then ∑ b, if admitPrior b then (E b * state b).trace else 0 else 0) =
    ∑ b, ∑ o, (weight o : ℂ) * F b (if admitFront && admitPrior b then state b else 0) o
  cases admitFront
  · simp only [Bool.false_eq_true,if_false,Bool.false_and,map_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  · simp only [if_true,Bool.true_and]
    apply Finset.sum_congr rfl
    intro b _
    cases admitPrior b
    · simp only [Bool.false_eq_true,if_false,map_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    · simp only [if_true]
      exact nativeAcceptedWeightedEffect_trace P next output cut count (last b) weight (state b)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestWeight


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 320000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical

noncomputable section

/-- The physical Section 10 fold on the original accepted Four forest
multiplies its incoming Born mass by the weights of its CCZ roots. -/
theorem targetOriginalForest_fold_weight {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (act : TargetCCZIndex lam C → QState ambient → QState ambient)
    (result : TargetCCZIndex lam C → QState ambient) (w : TargetCCZIndex lam C → ℝ) :
    let F := B.fourReplay gates reports hSlots
    let W := targetOriginalCCZBlockWires B.place
    let seed := targetOriginalCCZBlockColumn B.place F.preparedLeaf
    (∀ i, SupportedWithin (W i) (result i)) →
    (∀ i (external : QState ambient), SupportedAwayFrom (W i) external →
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x)) →
    (∀ i (external : QState ambient), SupportedAwayFrom (W i) external →
      bornWeight (act i (fun x => seed i x * external x)) = w i * bornWeight (fun x => seed i x * external x)) →
    ∀ (φ history : QState ambient),
      SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) history →
      (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf F.preparedLeaf x * history x) →
      bornWeight ((targetOriginalCCZSchedule lam C).foldl (fun f j => act j f) φ) = (∏ i, w i) * bornWeight φ := by
  intro F W seed hResult hStep hWeight φ history hHistory hInput
  let roots := targetOriginalFourRoots v depth lam C
  let leaf := fun a => a ∈ Set.range roots
  let fixedW := forestSelectedWires B.place leaf
  let fixed := forestSelectedProduct B.place leaf F.preparedLeaf
  obtain ⟨hFixedDisjoint,hDisjoint⟩ := targetOriginalForest_block_disjoint B.place
  have hFixedSubset : fixedW ⊆ forestSelectedWires B.place FourRosterReplay.isPreparedLeaf := by
    rintro z ⟨a,⟨i,hi⟩,hz⟩
    exact ⟨a,hi ▸ targetOriginalFourRoots_prepared v depth lam C i,hz⟩
  have hPending (i : TargetCCZIndex lam C) : SupportedAwayFrom (W i) history := by
    apply hHistory.of_subset
    rintro z ⟨a,ha,hz⟩
    exact ⟨a,ha.1,hz⟩
  have hEmpty (f : QState ambient) : SupportedAwayFrom ∅ f := by
    intro x y h
    exact congrArg f (funext fun z => h z (Set.notMem_empty z))
  have hStep' (i : TargetCCZIndex lam C) (external : QState ambient) (h : SupportedAwayFrom (W i) external) :
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧ SupportedAwayFrom ∅ ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x) := by
    obtain ⟨ρ,hScoped,hAct⟩ := hStep i external h
    exact ⟨ρ,hScoped,hEmpty ρ,hAct⟩
  have hSame : φ = fun x => fixed x * preparedBlockProduct ∅ seed result history x := by
    funext x
    rw [hInput x,targetOriginalForest_partition B.place F.preparedLeaf x]
    simp only [preparedBlockProduct,Finset.notMem_empty,if_false]
    exact mul_assoc ..
  rw [hSame]
  have hFold := fold_preparedBlockProduct_fixed_weight W ∅ fixedW fixed seed result act w hDisjoint hFixedDisjoint
    (forestSelectedProduct_within B.place leaf F.preparedLeaf) (fun _ => forestSelectedProduct_within B.place _ F.preparedLeaf)
    hResult hStep' hWeight (targetOriginalCCZSchedule lam C) (targetOriginalCCZSchedule_nodup lam C)
    ∅ (fun i _ => Finset.notMem_empty i) history (hEmpty history) (hHistory.of_subset hFixedSubset) (fun i _ => hPending i)
  rw [← List.prod_toFinset w (targetOriginalCCZSchedule_nodup lam C),targetOriginalCCZSchedule_toFinset] at hFold
  exact hFold

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeTargetPair


set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval _root_.QSampVerif.NativeEvalProgram TrapCode TriorthogonalCCZ UnaryTupleArithmetic Distillation RealCompilerLayout

attribute [local irreducible] protocolScale


/-- Locate the original preparation coins using the public verifier
clock and the actual suffix coin budget. -/
theorem protocolNativeTargetOffset_polytime {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : front.IsPPT) (hSpec : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C, f (commonInput lam C) = offset (commonInput lam C) := by
  obtain ⟨coins,hCoins,hc⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  refine ⟨fun x => subtract (tup [unary (front.coinLen x),coins x]),
    hSubtract.comp (hFront.2.2.2.1.tup2 hCoins),?_⟩
  intro lam C
  have h := hSpec lam C []
  obtain ⟨_,_,_,_,hoff,_,_,hCoin,_,_⟩ := h
  change subtract (tup [unary (front.coinLen (commonInput lam C)),coins (commonInput lam C)]) = _
  rw [hc]
  change subtract (input (![front.coinLen (commonInput lam C),(protocolPreparationCoinWidths lam C).sum] : Fin 2 → ℕ)) = _
  rw [hs]
  change unary (front.coinLen (commonInput lam C)-(protocolPreparationCoinWidths lam C).sum) = _
  rw [hCoin,Nat.add_sub_cancel]
  exact hoff.symm

/-- The actual polynomial-time verifier and honest prover through the
compiled target word. The native commands and feedback use the same
original preparation roster, Section 10 state, and private tape. -/
theorem protocolNativeTargetPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (front beforeCCZ prior V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource)
      (context seed hadamardStep cczStep : Str → Str) (capacity : Str → ℕ)
      (decode : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ prior.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧ ProtocolSharedEvalFits V Pprep ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      (∀ n g r (E : EvalCircuit) (hFit : E.N ≤ n),
        decode (NativeProgramEncoding.evalProgram n g r E hFit) = NativeProgramEncoding.rawEvalProgram n g r E hFit) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
      (∀ lam C, let x := commonInput lam C
        prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
        V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hadamardStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (accepted = false → V.output view = none) ∧
        ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (current = none → V.output view = none) ∧
          ∀ (roster : List Str),
            let μ := protocolScale lam C.encode.length
            let v := Nat.clog 3 (μ^3)
            ∀ (π : Equiv.Perm (Positions v))
              (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin (Pprep lam C).n)
              (key : Fin (targetTerminalWires lam C).length → Pad (Positions v))
              (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
              (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
              current = some (tup live) →
              bank view = tup [wireList (List.ofFn (flatTrapPermutation π)),tup roster] →
              (∀ i : Fin (targetTerminalWires lam C).length,
                live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
              let raw (i : Fin (targetTerminalWires lam C).length) :=
                (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
              let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
                MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
              else none
              V.output view = if accepted then targetTerminalOutput answers else none)) ∧
      TargetFrontContextSpec prior.rounds bank context ∧ TargetInitialFromViewSpec context seed ∧
      (∀ lam C tape tr perm roster,
        let x := commonInput lam C
        let view := V.view x tape tr
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        bank view = tup [perm,tup roster] →
        capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n) ∧
      ∃ hadamard ccz terminal bounds : Str → Str,
      (∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
        unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal ∧
      (∃ roots offsetOf prepare feedback command send sendContext : Str → Str,
        TargetFrontContextSpec prior.rounds bank sendContext ∧
        (∀ lam C, offsetOf (commonInput lam C) = offset (commonInput lam C)) ∧
        TargetCCZRootFromViewSpec roots ∧ TargetCCZPrepareRequestSpec roots offsetOf prepare ∧
        TargetCCZTranscriptAdvanceSpec split tracks feedback ∧ TargetCCZTranscriptCommandSpec split tracks command ∧
        TargetCCZAdvanceFromViewSpec prepare feedback bounds cczStep ∧ TargetCCZSendFromViewSpec sendContext prepare command bounds send ∧
        ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
          ccz args = send (tup [args,retained view])) ∧
      (∃ hadamardFeedback : Str → Str, TargetHadamardTranscriptAdvanceSpec hadamardFeedback ∧
        ∀ ctx state i live, hadamardStep (tup [tup [tup [ctx,state],unary i],live]) =
          hadamardFeedback (tup [tup [ctx,unary i],live])) ∧
      (∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hadamardStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (∀ (i : Fin (targetReadRounds lam C).length), start+i.val = tr.length →
            V.next view = if accepted then (current.map fun s =>
              TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else [])) ∧
      V.msgBound = prior.msgBound ∧ ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
      (∀ lam C tape tr,
        let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) ∧
      ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      (∀ lam C, ProtocolEvalCommandSpec V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) ∧
      ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank ∧
      ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained ∧
      ProtocolFourGadgetActivePathSpec front beforeCCZ Pprep offset physicalBase ∧
      ProtocolCCZActivePathSpec front beforeCCZ prior Pprep offset physicalBase ∧
      ProtocolTargetCompactCommandSpec V prior Pprep offset physicalBase ∧
      (∀ lam C, ProtocolEvalCommandSpecWith V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
        (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd)) ∧
      ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained ∧
      ProtocolNativeSourceSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true ∧
      ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank ∧
      ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks ∧
      ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks := by
  obtain ⟨front,beforeCCZ,prior,Pprep,Pbefore,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,bounds,
    state,decode,check,family,M,alphabet,hFront,hBeforeCCZ,hPrior,hPrep,hPBefore,hState,hBounds,hBank,hGeo,hBase,
    hFrontSpec,hAuth,hMsg,hCoin,hDecode,hSize,hFirst,hBefore,hAccept,hComplete,hRun,hFits,hContinuations,hPreparationLayout,hImpl,hFourQuotient,hCCZQuotient,hFourActive,hCCZActive,hOriginalFour⟩ := protocolNativeCCZPair hS b split tracks
  let _ := alphabet
  have hClock (lam : ℕ) (C : TargetCircuit) : prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C := by
    rw [(hSize lam C).1]
    exact (hSize lam C).2.2.1
  have hBoundsAt (lam : ℕ) (C : TargetCircuit) := (hSize lam C).2.2.2.2.2
  obtain ⟨context,hContext,hContextAt⟩ := targetFrontContext_polytime hPrior.2.2.1 hBank
  obtain ⟨roots,hRoots,hRootsAt⟩ := targetCCZRootFromView_polytime
  obtain ⟨offsetOf,hOffset,hOffsetAt⟩ := protocolNativeTargetOffset_polytime hFront hFrontSpec
  obtain ⟨prepare,hPrepare,hPrepareAt⟩ := targetCCZPrepareRequest_polytime hRoots hOffset
  obtain ⟨feedback,hFeedback,hFeedbackAt⟩ := targetCCZTranscriptAdvance_polytime split tracks
  obtain ⟨command,hCommand,hCommandAt⟩ := targetCCZTranscriptCommand_polytime split tracks
  obtain ⟨step,hStep,hStepAt⟩ := targetCCZAdvanceFromView_polytime hPrepare hFeedback hBounds
  obtain ⟨send,hSend,hSendAt⟩ := targetCCZSendFromView_polytime hContext hPrepare hCommand hBounds
  obtain ⟨V,P,readContext,seed,hStepModel,hadamard,ccz,terminal,capacity,hV,hP,hVMsg,hVCoin,hVSize,hCCZAt,hOutputWidth,hReadContext,hSeedAt,hHadamardAt,hTerminalAt,hHStepAt,hPublicCap,hRuntime⟩ :=
    protocolAppendTargetFromRetained Pprep hPrior hPrep M hBounds hBank hState hStep hSend hBoundsAt hClock
  have hFitsV : ProtocolSharedEvalFits V Pprep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hVMsg]
    exact hFits
  have hPriorAccepted (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true := by
    intro x hOutput
    cases hPriorState : prior.output (prior.view x tape (tr.take (prior.rounds x))) with
    | some y => rfl
    | none =>
      have hReject := (hRuntime lam C tape tr).2.1 (by
        change (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = false
        rw [hPriorState]
        rfl)
      change V.output (V.view x tape tr) = none at hReject
      rw [hReject] at hOutput
      cases hOutput
  have hTargetCompact : ProtocolTargetCompactCommandSpec V prior Pprep offset physicalBase := by
    intro lam C tape tr cut x core gates reports hLen hStart hCut hAccept
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let start := prior.rounds x
    let first := beforeCCZ.rounds x
    have hPriorRound : start = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    have hVTotal : V.rounds x = start+(targetReadRounds lam C).length := (hVSize lam C).1
    have hDepth : 0 < depth := by
      have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
      apply Nat.clog_pos (by decide)
      have : 0 < μ^3 := pow_pos hμ _
      omega
    obtain ⟨hFeedbackModel,hHadamardFeedback,hHadamardStep⟩ := hHStepAt
    have hLater : start ≤ tr.length := hStart.trans hCut.le
    have hBefore : front.rounds x ≤ tr.length := by omega
    obtain ⟨hPrepPassed,R,s,hJobs,hAt⟩ := targetAcceptedPrior_fixed hContinuations hVMsg lam C tape tr hPriorRound hLater
      (hPriorAccepted lam C tape tr hAccept)
    have hWhole := hAt tr.length hLater le_rfl
    dsimp only at hWhole
    rw [List.take_length] at hWhole
    have hPrefix := hAt cut hStart hCut.le
    obtain ⟨layout,hPerm,hRoster,hOffsetActual,hActiveBase,hPlans⟩ := targetAcceptedLayout_fromFront_active hFrontSpec hAuth hPreparationLayout
      (hVMsg.trans hMsg) lam C tape tr R hBefore hPrepPassed hWhole.2.2
    have hOffsetOf : offsetOf x = unary (offset x).length := (hOffsetAt lam C).trans hOffsetActual
    have hSlots := protocolTargetSlots_fit lam C
    have hHist : (tr.take cut).length = cut := by rw [List.length_take,Nat.min_eq_left hCut.le]
    have hFinalCap := hPublicCap lam C tape tr _ _ hWhole.2.2
    have hPrefixCap := hPublicCap lam C tape (tr.take cut) _ _ hPrefix.2.2
    have hPassed : (prior.output (prior.view x tape (tr.take start))).isSome = true := hPriorAccepted lam C tape tr hAccept
    obtain ⟨cmd,hRead,hExact,hPlaced⟩ := targetCommand_onAcceptedCut_placed hReadContext hSeedAt hHadamardFeedback hHadamardStep hRootsAt hPrepareAt split tracks
      hFeedbackAt hStepAt hHadamardAt hTerminalAt hContextAt hCommandAt hSendAt hCCZAt V lam C tape tr cut core first
      (offset x).length gates reports layout R s hPerm hRoster.symm hJobs hDepth (by
        intro history hm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl
        · exact hWhole
        · exact hPrefix)
      hOffsetOf (hBoundsAt lam C) hSlots.1 hSlots.2 (hLen.trans hVTotal) hStart hCut (by
        intro hFit
        have hF := hFit
        rw [← hFinalCap] at hF
        have hReject := ((hRuntime lam C tape tr).2.2 hF).2.1
        apply Option.isSome_iff_ne_none.mpr
        intro hNone
        have hBad := hReject hNone
        rw [hBad] at hAccept
        contradiction) (by
        intro hFit i hi
        have hF := hFit
        rw [← hPrefixCap] at hF
        have hClipped : (tr.take cut).take start = tr.take start := by
          rw [List.take_take,Nat.min_eq_left hStart]
        have hStepAt' := ((hRuntime lam C tape (tr.take cut)).2.2 (by simpa only [hHist] using hF)).1 i (hi.trans hHist.symm)
        dsimp only [start,x] at hClipped hPassed
        rw [hClipped,hPassed,if_pos rfl,hHist] at hStepAt'
        exact hStepAt')
    have hActiveCore := congrArg mbqcPlanVertices hPlans
    have hActiveFit := (hPreparationLayout lam C).2.2 tape
    refine ⟨cmd,hRead,by rw [hExact]; exact hFitsV.takeProgram lam C cmd.circuit cmd.dataFits,?_⟩
    exact ⟨hActiveFit,SharedEvalCommand.PlacedOn.wireOffset_congr hActiveBase hActiveCore cmd layout.dataFits hActiveFit hPlaced⟩
  have hCompactAll (lam : ℕ) (C : TargetCircuit) :
      ProtocolEvalCommandSpecWith V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
        (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd) := by
    let x := commonInput lam C
    have hBefore : beforeCCZ.rounds x ≤ prior.rounds x := by
      rw [(hSize lam C).2.1,(hSize lam C).2.2.1,protocolThroughCCZRounds]
      omega
    have hAfter : prior.rounds x ≤ V.rounds x := by rw [(hVSize lam C).1]; exact Nat.le_add_right ..
    exact hTargetCompact.appendTarget lam C (front.rounds x+1) (hContinuations.activePath hFourActive hCCZActive lam C hBefore)
      hAfter hVMsg (fun tape tr h => (hRuntime lam C tape tr).1 h) (hPriorAccepted lam C)
  have hTargetQuotient : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank state := by
    obtain ⟨_,hFeedbackModel,hHadamardStep⟩ := hHStepAt
    exact protocolTargetSuffixQuotient_of_replay hFrontSpec hAuth hPreparationLayout hContinuations hVMsg (hVMsg.trans hMsg)
      (fun lam C => ⟨(hSize lam C).2.2.1,(hVSize lam C).1⟩)
      hReadContext hSeedAt hFeedbackModel hHadamardStep hRootsAt hPrepareAt hOffsetAt hFeedbackAt hStepAt
      hHadamardAt hTerminalAt hContextAt hCommandAt hSendAt hCCZAt hBoundsAt hPublicCap hRuntime
  have hPriorClock (lam : ℕ) (C : TargetCircuit) :
      prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C :=
    (hSize lam C).2.2.1
  have hFinalClock (lam : ℕ) (C : TargetCircuit) :
      V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C := by
    rw [(hVSize lam C).1,hPriorClock lam C,protocolThroughTargetRounds]
    omega
  have hNextFront (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr) := by
    intro x h
    have hBound : front.rounds x ≤ prior.rounds x := by
      change front.rounds (commonInput lam C) ≤ prior.rounds (commonInput lam C)
      rw [hPriorClock lam C]
      omega
    exact ((hRuntime lam C tape tr).1 (h.trans_le hBound)).trans (hBefore lam C tape tr h)
  have hNativeSourceQuotient : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family :=
    protocolNativeSource_suffix_callbacks_paired hFrontSpec hAuth hPreparationLayout hContinuations
      hFourQuotient hCCZQuotient hTargetQuotient hVMsg (hVMsg.trans hMsg) (fun lam C => ⟨hPriorClock lam C,hFinalClock lam C⟩)
      (fun lam C tape tr h => (hRuntime lam C tape tr).1 h) hNextFront hPriorAccepted
  have hPrepared (omitOutgoing : Bool) : ProtocolPreparedLabelSuffixCallbacksWith S b front V suffix offset family omitOutgoing :=
    protocolPreparedLabelSuffixCallbacksWith_of_pair hFrontSpec hAuth hPreparationLayout hContinuations
      hFourQuotient hCCZQuotient hTargetQuotient hVMsg (hVMsg.trans hMsg) (fun lam C => ⟨hPriorClock lam C,hFinalClock lam C⟩)
      (fun lam C tape tr h => (hRuntime lam C tape tr).1 h) hPriorAccepted omitOutgoing
  have hPostBell (omitOutgoing : Bool) : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing :=
    protocolPostBellSuffixCallbacksWith_of_pair hFrontSpec hAuth hPreparationLayout hContinuations hFourQuotient
      (hPrepared omitOutgoing) hVMsg (hVMsg.trans hMsg) (fun lam C => ⟨hPriorClock lam C,hFinalClock lam C⟩)
      (fun lam C tape tr h => (hRuntime lam C tape tr).1 h) hNextFront hPriorAccepted
  obtain ⟨hadamardFeedback,hHadamardFeedback,hHadamardStep⟩ := hHStepAt
  have hPrepareOnOffset : TargetCCZPrepareRequestSpec roots offset prepare := by
    intro W lam C tape tr i operand live hLive retained perm roster block width leaves start first magic hGate
      x view c base orders hOff hOrders hRoot
    exact hPrepareAt W lam C tape tr i operand live hLive retained perm roster block width leaves start first
      magic hGate ((hOffsetAt lam C).trans hOff) hOrders hRoot
  have hRaw : ProtocolTargetActualCallbacks V prior Pprep readContext bank state seed hStepModel step
      hadamard ccz terminal capacity := by
    intro lam C tape tr x view start complete beginZ advance instructions current wires v hPassed hCap
    obtain ⟨hNext,hOut⟩ := (hRuntime lam C tape tr).2.2 hCap
    refine ⟨?_,?_⟩
    · intro r hLen
      rw [hNext r hLen,hPassed,if_pos rfl]
      rfl
    · intro roster π live place key hLive hRounds hCurrent hBank hRows
      rw [hOut.2 roster π live place key hLive hRounds hCurrent hBank hRows,hPassed,if_pos rfl]
  have hAbsent : ProtocolTargetRejectsAbsent V prior readContext state seed hStepModel step capacity := by
    intro lam C tape tr x view n advance instructions hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).2.1
  have hRuntimeSpec : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank state readContext seed split tracks :=
    ⟨roots,prepare,feedback,bounds,hStepModel,step,hadamardFeedback,command,send,context,hadamard,ccz,terminal,capacity,
      hHadamardFeedback,hHadamardStep,hRootsAt,hPrepareOnOffset,hFeedbackAt,hStepAt,hCommandAt,hContextAt,hSendAt,
      (fun view table i stage => hCCZAt i stage.val view table),hHadamardAt,hTerminalAt,hBoundsAt,hPublicCap,hRaw,hAbsent⟩
  have hHonestTarget : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank state seed split tracks := by
    apply protocolTargetHonestContinuation_of_callbacks V beforeCCZ prior Pprep hReadContext hSeedAt hHadamardFeedback
      hHadamardStep hRootsAt hPrepareOnOffset split tracks hFeedbackAt hStepAt hCommandAt hContextAt hSendAt
      (fun view table i stage => hCCZAt i stage.val view table) hHadamardAt hTerminalAt M hFitsV
      (fun lam C => by rw [Prover.appendDisclosure_rounds]; exact hClock lam C) hBoundsAt hPublicCap hRaw hDecode
  refine ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,state,family,
    readContext,seed,hStepModel,step,capacity,decode,M,alphabet,hFront,hPrior,hV,hPrep,hP,hVMsg.trans hMsg,hVCoin.trans hCoin,hFitsV,
    hFrontSpec,hAuth,hContinuations,hOutputWidth,hDecode,hComplete,?_,?_,?_,?_,hReadContext,hSeedAt,hPublicCap,?_⟩
  · intro lam C x
    obtain ⟨hRound,hLength,hP⟩ := hVSize lam C
    have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    refine ⟨hPriorRound,?_,hLength,hP⟩
    rw [hRound,hPriorRound,protocolThroughTargetRounds]
    omega
  · intro lam C tape tr x hi
    exact (hRuntime lam C tape tr).1 hi
  · intro lam C tape tr x hi
    have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    have hi' : tr.length < prior.rounds x := by omega
    exact ((hRuntime lam C tape tr).1 hi').trans (hBefore lam C tape tr hi)
  · intro lam C tape tr x view start accepted advance instructions current
    refine ⟨(hRuntime lam C tape tr).2.1,?_⟩
    intro hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).2
  refine ⟨hadamard,ccz,terminal,bounds,hBoundsAt,hHadamardAt,hTerminalAt,?_,
    ⟨hadamardFeedback,hHadamardFeedback,hHadamardStep⟩,?_,hVMsg,hPreparationLayout,hPriorAccepted,hImpl,?_,hFourQuotient,hCCZQuotient,
    hFourActive,hCCZActive,hTargetCompact,hCompactAll,hTargetQuotient,hNativeSourceQuotient,hPostBell false,hPostBell true,
    hOriginalFour,hHonestTarget,hRuntimeSpec⟩
  · exact ⟨roots,offsetOf,prepare,feedback,command,send,context,hContextAt,hOffsetAt,hRootsAt,hPrepareAt,
      hFeedbackAt,hCommandAt,hStepAt,hSendAt,hCCZAt⟩
  · intro lam C tape tr x view start accepted advance instructions current hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).1
  intro lam C
  let x := commonInput lam C
  have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
  have hVAfter : prior.rounds x ≤ V.rounds x := by rw [(hVSize lam C).1]; exact Nat.le_add_right ..
  refine hContinuations.appendTargetCommands hFitsV lam C hPriorRound hVAfter hVMsg
    (fun tape tr h => (hRuntime lam C tape tr).1 h) (hPriorAccepted lam C) ?_
  intro tape tr cut hLen hStart hCut hAccept
  obtain ⟨cmd,hRead,hExact,_⟩ := hTargetCompact lam C tape tr cut hLen hStart hCut hAccept
  exact ⟨cmd,hRead,hExact⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetFromCompletedCCZ


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation RealCompilerLayout

attribute [local irreducible] protocolScale Fintype.equivFin

/-- The authenticated bank and literal final CCZ replay uniquely fix
the target's initialized key state. A physical product law on those
same resources gives the input of the original target verifier and
preserves the accompanying physical branch property. -/
theorem originalTargetCoreInput_fromCompletedCCZ {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCont : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (lam : ℕ) (C : TargetCircuit) (tape referenceTape : Str) (past full : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let jobs := protocolPreparationJobs lam C
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C → full.length = prior.rounds x →
    (prior.output (prior.view x tape full)).isSome = true → past <+: full → front.rounds x ≤ past.length →
    protocolRosterPlansFromTape lam C boundary tape = plans →
    ∀ (F : FourRosterReplay v depth bits base ambient start gates reports (protocolPrivatePermutation lam C boundary tape) jobs
      (protocolPreparationRunTapes lam C boundary tape) (protocolCCZRecordedKeys S V lam C boundary tape past p))
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = jobs) (state : NativeCCZKeyState v),
    R.orders = protocolDistillationOrderTable lam C boundary tape →
    bank (V.view x tape full) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
    R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) full = some state →
    ∀ (φ : QState ambient) (property : Prop),
    let order (i : Fin (compiledTargetWord lam C).length) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C boundary tape)
    (∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hDepth : 0 < depth) (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      B = F.targetAcceptedLayout → B.perm = flatTrapPermutation R.π → B.roster = R.roster →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds
          (preparationRosterPlans v depth B.bits B.perm jobs B.tapes),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) →
      TargetResourceWithin B.place support →
      (∀ i (a d : Qubits ambient), (∀ w ∈ support i, a w = d w) → resource i a = resource i d) →
      TargetInitializedJoint B.place resource support R.π pads φ ∧ property) →
    OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape full φ ∧ property := by
  intro x μ v depth bits boundary plans p start base ambient gates reports jobs hClock hLen hAccept hPrefix hPast hPlans
    F R hJobs state hOrders hBank hState φ property order hPhysical
  obtain ⟨A,T,hTJobs,hDepth,final,pads,resource,support,hPerm,hRoster,hOffset,_,_,hView,hZero,hFrozen,hWithin,hSupport,hOrder,hData⟩ :=
    targetInitializedBank_fromAccepted_original hFront hAuth hLayout hCont hMsg hFrontMsg hContext hSeed
      lam C tape full hClock hLen hAccept
  have hThis : full <+: full := ⟨[],List.append_nil _⟩
  have hAt := hView full hThis
  have hRun : T = R := T.eq_of_serialized_bank R (hTJobs.trans hJobs.symm) (hOrder.trans hOrders.symm) (hAt.2.2.2.1.symm.trans hBank)
  subst T
  have hFinal : final = state := Option.some.inj (hAt.2.1.symm.trans hState)
  subst final
  have hOriginal := TargetAcceptedLayout.matchesFourData_disclosure (V := V) (physicalBase := physicalBase)
    hFront lam C tape referenceTape past full A hPrefix hPast hPlans hData
  have hLayoutEq : A = F.targetAcceptedLayout := A.eq_of_matchesFourData F hOriginal
  have hJoint : TargetInitializedJoint A.place resource support R.π pads φ ∧ property := by
    refine hPhysical A hDepth pads resource support hLayoutEq hPerm hRoster ?_ hFrozen hWithin hSupport
    intro q
    obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  exact ⟨⟨A,R,state,hJobs,hDepth,pads,resource,support,hPerm,hRoster,hOffset,hView,hFrozen,hWithin,hSupport,hJoint.1⟩,hJoint.2⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeTargetPhysicalPair


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval _root_.QSampVerif.NativeEvalProgram NativeRoundSerializer NativeFixedTranscript
open NativeProgramEncoding
open scoped Matrix

/-- The complete target actor admits the physical event formula on the same
honest prover that runs the original preparation. Its actual source,
retained state, and terminal width are available together with that formula. -/
theorem protocolNativeTargetPhysicalPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (front beforeCCZ prior V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource) (decode : Str → Str)
      (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧ ProtocolSharedEvalFits V Pprep ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks ∧
      ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank ∧
      ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained ∧
      ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
      ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
      (∀ lam C, let x := commonInput lam C
        let prep := Pprep lam C
        let gates := protocolFourGateSlots lam C
        let reports := protocolFourReportSlots lam C
        let rounds := protocolThroughTargetRounds lam C
        let base := (physicalBase x).length
        let width (tape : Str) := mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape)
        let bounds := sharedEvalBounds M prep.n gates reports
        let honest := appendSharedPipeline M.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
        prep.steps.length = front.rounds x ∧
        V.rounds x = front.rounds x+1+rounds ∧
        P lam C = honest ∧
        ∃ fit : ∀ tape, base+width tape ≤ prep.n, ∀ event : Finset Str,
          SharedEvalEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event ∧
          SharedEvalReducedEventPathLaw M prep.appendDisclosure gates reports rounds V lam C event width
            (fun tape => wireOffset base (fit tape)) ∧
          ∀ (tape : Str) (history : Transcript), history.length = prep.appendDisclosure.steps.length →
            let place := wireOffset base (fit tape)
            let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
            let accept := fun tr => acceptedEvent (V.output (V.view x tape tr)) event
            ∃ E : Matrix (Qubits (width tape)) (Qubits (width tape)) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
              ∀ ψ : QState prep.n,
                runFrom (party next accept) honest (some [true]) prep.appendDisclosure.steps.length rounds history
                  (appendZeroState ψ (rounds*(bounds.width M.toTM2ComputableAux-prep.n))) =
                  (E * referenceMarginal place (Matrix.vecMulVec ψ (star ψ))).trace.re) ∧
      ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained ∧
      ProtocolNativeSourceSuffixCallbacks S b V suffix offset family ∧
      ProtocolNativeSourceProjectedCallbacks S b V suffix offset family ∧
      ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family ∧
      ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep M ∧
      ProtocolPostBellSuffixCallbacks S b V suffix offset family ∧
      ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true ∧
      ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank ∧
      (∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) ∧
      (∀ lam C, let x := commonInput lam C
        prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C) ∧
      ∃ context seed : Str → Str, TargetFrontContextSpec prior.rounds bank context ∧
        TargetInitialFromViewSpec context seed ∧
        ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks ∧
        V.msgBound = prior.msgBound ∧
        (∀ lam C tape tr, let x := commonInput lam C
          tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) ∧
        ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks ∧
        ProtocolNativeSourceDecodedCallbacks S b V suffix offset family := by
  obtain ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,retained,family,
    context,seed,_,_,_,decode,M,alphabet,hFront,_,hV,hPrep,hP,hMsg,hCoin,hFits,hFrontSpec,hAuth,hTransitions,hWidth,hDecoder,
    hComplete,hActors,hNextPrior,hNext,_,hContext,hSeed,_,hTargets⟩ := protocolNativeTargetPair hS b split tracks
  let _ := alphabet
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hPriorMsg,hLayout,hAcceptPrior,hImpl,hCommands,hFourQuotient,hCCZQuotient,_,_,_,hCompact,
    hTargetQuotient,hSourceQuotient,hPostBell,hReplyOnlyPostBell,hOriginalFour,hHonestTarget,hRuntimeSpec⟩ := hTargets
  have hLabels : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family :=
    protocolPreparedLabelSuffixCallbacks_of_pair hFrontSpec hAuth hLayout hTransitions hFourQuotient hCCZQuotient
      hTargetQuotient hPriorMsg hMsg (fun lam C => ⟨(hActors lam C).1,(hActors lam C).2.1⟩) hNextPrior hAcceptPrior
  have hProjected : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family :=
    protocolNativeSource_projected_callbacks hFrontSpec hAuth hLayout hTransitions hFourQuotient hCCZQuotient
      hTargetQuotient hPriorMsg hMsg (fun lam C => ⟨(hActors lam C).1,(hActors lam C).2.1⟩)
      hNextPrior hNext hAcceptPrior
  have hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family :=
    protocolNativeSource_decoded_callbacks hFrontSpec hAuth hLayout hTransitions hFourQuotient hCCZQuotient
      hTargetQuotient hPriorMsg hMsg (fun lam C => ⟨(hActors lam C).1,(hActors lam C).2.1⟩)
      hNextPrior hNext hAcceptPrior
  have hPrepLength (lam : ℕ) (C : TargetCircuit) : (Pprep lam C).steps.length = front.rounds (commonInput lam C) := by
    obtain ⟨_,hClock,hLen,hActor⟩ := hActors lam C
    rw [hActor,appendSharedPipeline_rounds,Prover.appendDisclosure_rounds] at hLen
    omega
  have hFinish := protocolNativePreparedFinishSpec_of_compact hFrontSpec hLabels M hPrepLength
    (fun lam C => (hActors lam C).2.1) hCompact hDecoder
  have hAcceptFront (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true := by
    intro x hPass
    have hLive := hAcceptPrior lam C tape tr hPass
    cases hFrontOut : front.output (front.view x tape (tr.take (front.rounds x))) with
    | some a => rfl
    | none =>
      have hOrder : front.rounds x ≤ prior.rounds x := by
        have hClock : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hActors lam C).1
        omega
      have hFail := hTransitions.1 lam C tape (tr.take (prior.rounds x)) (by
        rw [List.take_take,Nat.min_eq_left hOrder]
        exact hFrontOut)
      change (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true at hLive
      rw [hFail] at hLive
      contradiction
  refine ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,retained,family,
    decode,M,alphabet,hFront,hV,hPrep,hP,hMsg,hCoin,hFits,hFrontSpec,hAuth,hTransitions,hFourQuotient,hCCZQuotient,
    hLayout,hImpl,hWidth,hNext,hComplete,?_,hTargetQuotient,hSourceQuotient,hProjected,hLabels,hFinish,hPostBell,hReplyOnlyPostBell,
    hOriginalFour,hDecoder,hAcceptFront,hAcceptPrior,(fun lam C => (hActors lam C).1),context,seed,
    hContext,hSeed,hHonestTarget,hPriorMsg,hNextPrior,hRuntimeSpec,hDecoded⟩
  intro lam C x prep gates reports rounds base width bounds honest
  obtain ⟨_,hClock,_,hActor⟩ := hActors lam C
  change V.rounds x = front.rounds x+1+rounds at hClock
  have hPrepLen : prep.steps.length = front.rounds x := hPrepLength lam C
  have hStart : prep.appendDisclosure.steps.length = front.rounds x+1 := by
    rw [Prover.appendDisclosure_rounds,hPrepLen]
  have hRounds : V.rounds x = prep.appendDisclosure.steps.length+rounds := by rw [hStart,hClock]
  have hSpec : ProtocolEvalCommandSpec V lam C prep.appendDisclosure.steps.length prep.n gates reports := by
    rw [hStart]
    exact hCommands lam C
  have hFit (tape : Str) : base+width tape ≤ prep.n := (hLayout lam C).2.2 tape
  let place (tape : Str) := wireOffset base (hFit tape)
  have hCompactSpec : ProtocolEvalCommandSpecWith V lam C prep.appendDisclosure.steps.length prep.n gates reports
      (fun tape _ _ cmd => cmd.PlacedOn (place tape)) := by
    intro tape tr k _ hLen hFirst hEnd hPass
    rw [hStart] at hFirst
    obtain ⟨cmd,hRead,hSend,_,hPlaced⟩ := hCompact lam C tape tr k hLen hFirst hEnd hPass
    exact ⟨cmd,hRead,hSend,hPlaced⟩
  refine ⟨hPrepLen,hClock,hActor,hFit,?_⟩
  intro event
  refine ⟨outDist_event_eq_sharedEvalCoreReplyWords M prep.appendDisclosure gates reports rounds V lam C event hRounds hSpec hDecoder,?_,?_⟩
  · exact outDist_event_eq_sharedEvalReducedPaths M prep.appendDisclosure gates reports rounds V lam C event width place
      (outDist_event_eq_sharedEvalCoreReplyWords_with M prep.appendDisclosure gates reports rounds V lam C event hRounds _ hCompactSpec hDecoder)
  · intro tape history hHistory
    apply sharedEvalVerifier_continuationEffect M prep.appendDisclosure gates reports rounds (place tape) V lam C tape event history
      hHistory hRounds _ hDecoder
    intro other tr k _ hLen hFirst hEnd hPass
    obtain ⟨cmd,hRead,hSend,hPlaced⟩ := hCompactSpec other tr k hLen hFirst hEnd hPass
    exact ⟨cmd,hRead,hSend,fun h => h ▸ hPlaced⟩

end QSampVerif.HNTest.NativeMeasurement

end


