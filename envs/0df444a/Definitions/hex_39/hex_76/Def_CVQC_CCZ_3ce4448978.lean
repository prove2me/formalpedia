-- Prove2me | Definitions.hex_39.hex_76.Def_CVQC_CCZ_3ce4448978
-- name    : CVQC_CCZ_3ce4448978
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T08:24:57.938512+00:00
-- url     : https://prove2.me/theorems/397625af-15e7-5357-9555-a88b1f0c6088
-- title:
--   CCZ Original Forest Pure Target
-- statement:
--   - **CCZ Original Forest Pure Target.** At the last original forest boundary, the same live clean roots and untouched target supplies form the exact target input. The product of all retired physical amplitudes remains in the reference.
--   - **CCZ Original Forest Target Row.** The fully executed original clean forest supplies the chronological target's padded column and exact normalized reference under the same arbitrary rectangular ciphertext operator.
--   - **CCZ Original Forest Start Ket.** The combined original pad table before any Section 10 packet has been opened.
--   - **CCZ Original Forest Start Graph.** The job index of the same original unopened leaf in the authenticated graph roster.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalForestPureTarget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureTarget.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestTargetRow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestTargetRow.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartKet](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartKet.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartGraph](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartGraph.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartDensity.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartPadRecorded](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartPadRecorded.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestPureStart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureStart.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartPadWitness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartPadWitness.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestAllStartPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestAllStartPads.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureTarget.lean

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

import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83
import Definitions.hex_10.hex_73.Def_CVQC_TargetCircuit_2064dd24f1
import Definitions.hex_ac.hex_0e.Def_CVQC_TargetCircuit_740e3ff6f5
import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8
import Definitions.hex_4f.hex_84.Def_CVQC_CCZ_44046a5aa7
import Definitions.hex_29.hex_b6.Def_CVQC_TargetCircuit_bec30cd157


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureTarget


set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 15200
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open HNTest.NativeMeasurement RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate1_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate1_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate1_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate1_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate1_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate1_Jobs lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate1_D lam C) (s : NativeCCZKeyState (cvqcPrivate1_V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate1_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate1_V lam C) ≤ reports)

private abbrev cvqcPrivate1_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate1_Clear := R.cvqcPrivate1_Roots → MagicSource (cvqcPrivate1_D lam C) → RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ

private theorem cvqcPrivate1_originalCCZForestPureTarget_root
    (member : R.cvqcPrivate1_Roots → CCZPublicMembers (cvqcPrivate1_D lam C)) (clear : R.cvqcPrivate1_Clear)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions (cvqcPrivate1_V lam C)))
    (j : R.cvqcPrivate1_Roots) (x : Qubits ambient)
    (hMember : member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate1_D lam C)) s.verifierState (cczTreeRoot hDepth))
    (hClear : clear j (.inr (cczTreeRoot hDepth)) =
      authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hPad : ∀ r : Fin 3, pad (.inl (j,(cczTreeRoot hDepth).retainedPacket (member j) r)) =
      (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s ((cczTreeRoot hDepth).retainedPacket (member j) r)) :
    R.originalCCZForestTreeKet B hJobs R.nodes member gates reports hSlots clear pad j x =
      targetOriginalLiveForestRootColumn B R hJobs hDepth s j x := by
  let P := R.originalCCZReplayBlock B hJobs j
  let root := cczTreeRoot hDepth
  let actual := cczStateMembers (depth := cvqcPrivate1_D lam C) (j.val*cczDistillationNodes (cvqcPrivate1_D lam C)) s.verifierState
  let column := R.originalCCZForestPaddedColumns member clear pad j
  have hPrefix := R.originalCCZTreePrefix_complete j
  have hRest : R.originalCCZTreeRest R.nodes j = [] := by
    unfold originalCCZTreeRest
    rw [hPrefix,List.drop_length]
  unfold originalCCZForestTreeKet
  rw [hPrefix,hRest,P.originalArbitraryFrontier_root (member j) gates reports B.keyDigits hSlots column hDepth 1 1 x]
  simp only [Pi.one_apply,mul_one]
  have hPacket (i : Fin 3) : root.retainedPacket (member j) i = root.retainedPacket actual i := by
    unfold CCZTreeNode.retainedPacket
    rw [hMember]
  have hKey : (fun i => pad (.inl (j,root.retainedPacket (member j) i))) =
      (fun i => P.liveTreePad B.keyDigits s (root.retainedPacket actual i)) :=
    funext fun i => (hPad i).trans (congrArg (P.liveTreePad B.keyDigits s) (hPacket i))
  have hRead : (fun i => P.decoderPacketReport x (root.retainedPacket (member j) i)) =
      (P.originalNodeDecoderActiveRead root actual x).1 := by
    have he := P.originalNodeDecoderTerminalBasis_active root actual x
    refine Eq.trans ?_ he.symm
    funext i u
    rw [ambientPacketBasis_used,P.originalNodeDecoderActivePlace_at,hPacket]
    rfl
  change originalPaddedChildColumn R.π (fun i => pad (.inl (j,root.retainedPacket (member j) i)))
    (clear j (.inr root)) (fun i => P.decoderPacketReport x (root.retainedPacket (member j) i)) =
      authenticatedMagicColumn R.π (fun i => P.liveTreePad B.keyDigits s (root.retainedPacket actual i))
        (P.originalNodeDecoderActiveRead root actual x).1 * 1
  rw [hKey,hRead,hClear,mul_one,originalPaddedChildColumn_magic]

/-- At the last original forest boundary, the same live clean roots
and untouched target supplies form the exact target input. The
product of all retired physical amplitudes remains in the reference. -/
theorem originalCCZForestPureKet_eq_target
    (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.cvqcPrivate1_Roots → CCZPublicMembers (cvqcPrivate1_D lam C))
    (keys : R.cvqcPrivate1_Roots → MagicSource (cvqcPrivate1_D lam C) → RegisterKeys (cvqcPrivate1_V lam C) 3)
    (hFront : R.OriginalCCZForestFrontier B hJobs member keys R.nodes s)
    (fault : R.cvqcPrivate1_Roots → Fin (14^cvqcPrivate1_D lam C) → Bool) (clear : R.cvqcPrivate1_Clear)
    (hFault : ∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^cvqcPrivate1_D lam C)
    (hClear : R.OriginalCCZForestClearInvariant fault R.nodes clear)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions (cvqcPrivate1_V lam C)))
    (hPadRoot : ∀ (j : R.cvqcPrivate1_Roots) i, pad (.inl (j,(cczTreeRoot hDepth).retainedPacket (member j) i)) =
      keys j (.inr (cczTreeRoot hDepth)) i)
    (initial : RegisterKeys (cvqcPrivate1_V lam C) (cvqcPrivate1_Width lam C))
    (retired : R.cvqcPrivate1_Roots → QState ambient) (blank : QState ambient) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) B.bits B.perm (cvqcPrivate1_Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) lam C F.originalRosterKeyTape.1).1
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let orderFull (u : Fin (cvqcPrivate1_Last lam C)) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
    (∀ t, pad (.inr t) = targetOriginalFreshPacketPadEquiv (cvqcPrivate1_V lam C) lam C bank t) →
    (∀ q : Fin (cvqcPrivate1_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate1_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate1_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate1_D lam C) ⟨0,by decide⟩) →
    ∀ (η : TargetInitialOutside chart → ℂ),
      (∀ x : Qubits ambient, (∏ j, retired j x) * blank x = η (fun w => x w.val)) →
      R.originalCCZForestPureKet B hJobs R.nodes member gates reports hSlots clear pad B.originalTargetCCZOrder fresh retired blank =
        targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots orderFull η := by
  intro F plans bank chart fresh orderFull hFresh hInitial η hOutside
  funext x
  let root := cczTreeRoot hDepth
  have hMember (j : R.cvqcPrivate1_Roots) : member j root =
      cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate1_D lam C)) s.verifierState root :=
    (hFront.usedMembers j root (R.literalForestNodeEquiv (j,root)).isLt).symm
  have hLive (j : R.cvqcPrivate1_Roots) : Sum.inr root ∈ cczLiveSources (R.originalCCZTreePrefix R.nodes j) := by
    rw [R.originalCCZTreePrefix_complete j,cczLiveSources_root hDepth]
    exact Finset.mem_singleton_self _
  have hPad (j : R.cvqcPrivate1_Roots) (i : Fin 3) :
      pad (.inl (j,root.retainedPacket (member j) i)) =
        (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s (root.retainedPacket (member j) i) :=
    (hPadRoot j i).trans ((hFront.livePads j (.inr root) (hLive j) i).symm)
  have hTree (j : R.cvqcPrivate1_Roots) : R.originalCCZForestTreeKet B hJobs R.nodes member gates reports hSlots clear pad j x =
      targetOriginalLiveForestRootColumn B R hJobs hDepth s j x :=
    R.cvqcPrivate1_originalCCZForestPureTarget_root B hJobs hDepth s hSlots member clear pad j x (hMember j)
      (R.originalCCZForestClearInvariant_root fault clear hDepth hFault hClear j) (hPad j)
  have hOne (a : OriginalTargetFreshGroup lam C) :
      originalTargetFreshCipher R.π B.originalTargetCCZOrder a
        (fun i => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,i⟩)))
        (fun i u => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,i⟩,finProdFinEquiv u)))) =
      originalTargetFreshCipher R.π B.originalTargetCCZOrder a
        (fun i => targetOriginalFreshPacketPadEquiv (cvqcPrivate1_V lam C) lam C bank (originalTargetFreshGroupEquiv lam C ⟨a,i⟩))
        (fun i u => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,i⟩,finProdFinEquiv u)))) := by
    exact congrArg (fun k => originalTargetFreshCipher R.π B.originalTargetCCZOrder a k _) (funext fun _ => hFresh _)
  have hFour := originalCCZForestStart_targetFresh_four B R hJobs hRoster hDepth s hSlots hPerm initial x hInitial
  let key := B.selectedPadInput R hJobs hDepth s initial
  have hPads : bank.targetInput (fun i => (key.ccz i).1) = key :=
    B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth s initial hInitial
  have hCCZ (i : TargetCCZIndex lam C) :
      originalTargetFreshCipher R.π B.originalTargetCCZOrder (.inr i)
        (fun p => targetOriginalFreshPacketPadEquiv (cvqcPrivate1_V lam C) lam C bank
          (originalTargetFreshGroupEquiv lam C ⟨.inr i,p⟩))
        (fun p w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨.inr i,p⟩,finProdFinEquiv w)))) =
      targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial orderFull i x := by
    have hAux : (fun p => padComponents (Positions (cvqcPrivate1_V lam C)) (bank.2 (i,p))) =
        padComponents (Positions (cvqcPrivate1_V lam C)) ∘ (key.ccz i).2 :=
      congrArg (fun k : TargetPhysicalPadInput (cvqcPrivate1_V lam C) lam C => padComponents (Positions (cvqcPrivate1_V lam C)) ∘ (k.ccz i).2) hPads
    change targetCCZFreshResource R.π (orderFull i.val) (fun p => padComponents (Positions (cvqcPrivate1_V lam C)) (bank.2 (i,p)))
      (chart.auxiliary i) x = targetCCZFreshResource R.π (orderFull i.val)
      (padComponents (Positions (cvqcPrivate1_V lam C)) ∘ (key.ccz i).2) (chart.auxiliary i) x
    rw [hAux]
  have hSupply : R.originalCCZForestFreshKet B.originalTargetCCZOrder fresh pad x =
      forestSelectedProduct F.originalWirePlacement
        (fun a => a ∈ Set.range (targetOriginalFourRoots (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) lam C)) F.preparedLeaf x *
        ∏ i, targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial orderFull i x := by
    unfold originalCCZForestFreshKet
    rw [Fintype.prod_sum_type,hFour]
    apply congrArg₂ (· * ·)
    · exact Finset.prod_congr rfl fun a _ => hOne (.inl a)
    · exact Finset.prod_congr rfl fun a _ => (hOne (.inr a)).trans (hCCZ a)
  unfold originalCCZForestPureKet targetOriginalLiveForestColumn
  rw [hSupply,← hOutside]
  simp only [hTree,Finset.prod_mul_distrib]
  let zeroH := forestSelectedProduct F.originalWirePlacement
    (fun a => a ∈ Set.range (targetOriginalFourRoots (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) lam C)) F.preparedLeaf x
  let cczFresh := ∏ i, targetOriginalLiveForestFreshColumn B R hJobs hDepth s initial orderFull i x
  let roots := ∏ j, targetOriginalLiveForestRootColumn B R hJobs hDepth s j x
  let spent := ∏ j, retired j x
  change (roots * spent) * (zeroH * cczFresh * blank x) = zeroH * (roots * cczFresh) * (spent * blank x)
  ac_rfl

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTargetRow


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12800
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open HNTest.NativeMeasurement RealCompilerLayout NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate2_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate2_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate2_Jobs lam C) (hRoster : B.roster = R.roster)
    (hDepth : 0 < cvqcPrivate2_D lam C) (s : NativeCCZKeyState (cvqcPrivate2_V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports)

private abbrev cvqcPrivate2_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate2_Clear := R.cvqcPrivate2_Roots → MagicSource (cvqcPrivate2_D lam C) → RegisterBasis (cvqcPrivate2_V lam C) 3 → ℂ

/-- The fully executed original clean forest supplies the chronological
target's padded column and exact normalized reference under the same
arbitrary rectangular ciphertext operator. -/
theorem originalCCZForestPureKet_targetRow {n : ℕ}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.cvqcPrivate2_Roots → CCZPublicMembers (cvqcPrivate2_D lam C))
    (keys : R.cvqcPrivate2_Roots → MagicSource (cvqcPrivate2_D lam C) → RegisterKeys (cvqcPrivate2_V lam C) 3)
    (hFront : R.OriginalCCZForestFrontier B hJobs member keys R.nodes s)
    (fault : R.cvqcPrivate2_Roots → Fin (14^cvqcPrivate2_D lam C) → Bool) (clear : R.cvqcPrivate2_Clear)
    (hFault : ∀ j, (Finset.univ.filter (fun l => fault j l = true)).card < 2^cvqcPrivate2_D lam C)
    (hClear : R.OriginalCCZForestClearInvariant fault R.nodes clear)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions (cvqcPrivate2_V lam C)))
    (hPadRoot : ∀ (j : R.cvqcPrivate2_Roots) i, pad (.inl (j,(cczTreeRoot hDepth).retainedPacket (member j) i)) =
      keys j (.inr (cczTreeRoot hDepth)) i)
    (initial : RegisterKeys (cvqcPrivate2_V lam C) (cvqcPrivate2_Width lam C))
    (retired : R.cvqcPrivate2_Roots → QState ambient) (blank : QState ambient)
    (hRetired : ∀ j, (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (member j)
      (R.originalCCZTreePrefix R.nodes j) (retired j))
    (record : TargetStrictDecodedTape lam C) (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) B.bits B.perm (cvqcPrivate2_Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) lam C F.originalRosterKeyTape.1).1
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    (∀ t, pad (.inr t) = targetOriginalFreshPacketPadEquiv (cvqcPrivate2_V lam C) lam C bank t) →
    (∀ q : Fin (cvqcPrivate2_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate2_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate2_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate2_D lam C) ⟨0,by decide⟩) →
    SupportedAwayFrom (Set.range final) blank →
    ∀ (hMem : ∀ j, member j (cczTreeRoot hDepth) =
        cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate2_D lam C)) s.verifierState (cczTreeRoot hDepth)),
      let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMem
      let ξ := R.originalCCZForestExterior final retired blank
      let η := targetPlacedFrontierOutside chart final hRange ξ
      let b := record.padRefinement (fun p => B.originalTargetCCZOrder p.1 p.2)
      let key := B.selectedPadInput R hJobs hDepth s initial
      let G := K * targetOriginalInitialPlacement chart hOut split tracks η
      let φ := R.originalCCZForestPureKet B hJobs R.nodes member gates reports hSlots clear pad
        B.originalTargetCCZOrder fresh retired blank
      let Ω := nativePacketUniformReference (targetChronologicalBasis (cvqcPrivate2_V lam C) lam C Unit hOut split tracks 0)
      let A := ambientPacketBasis final
      amplitudeDensity (K *ᵥ φ) =
        amplitudeDensity (G *ᵥ key.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1)) ∧
      refMass Ω G = refMass ((liveReference _ (amplitudeDensity ξ)).submatrix A A) K := by
  intro F plans bank chart fresh geom final hFresh hInitial hBlank hMem hRange ξ η b key G φ Ω A
  have hOutside := R.originalCCZForestExterior_target_at B hJobs hRoster hDepth s member retired blank hRetired hMem hBlank
  let orderFull (u : Fin (cvqcPrivate2_Last lam C)) :=
    targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
  have hPure : φ = targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots orderFull η :=
    R.originalCCZForestPureKet_eq_target B hJobs hRoster hDepth s hSlots hPerm member keys hFront fault clear
      hFault hClear pad hPadRoot initial retired blank hFresh hInitial η hOutside
  have hOrder (i : TargetCCZIndex lam C) : orderFull i.val = b.order i.val := by
    funext g
    exact (TargetStrictDecodedTape.padRefinement_order record (fun p => B.originalTargetCCZOrder p.1 p.2) i g).symm
  have hPhysical : targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots orderFull η =
      targetOriginalLiveForestColumn B R hJobs hDepth s initial hSlots b.order η := by
    funext x
    unfold targetOriginalLiveForestColumn targetOriginalLiveForestFreshColumn
    simp only [hOrder]
  have hPlacement := (targetOriginalLiveForestColumn_placed B R hJobs hDepth s initial hOut split tracks b
    hPerm hRoster hSlots η hInitial).2 n K
  refine ⟨?_,R.targetOriginalCCZForestTerminal_mass B hJobs hRoster hDepth s member hOut split tracks hMem K ξ⟩
  have hKet := (congrArg (fun a : QState ambient => K *ᵥ a) (hPure.trans hPhysical)).trans hPlacement
  exact congrArg (fun a : QState n => amplitudeDensity a) hKet

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartKet


set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 15700
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection
open CCZGlobalPreparationLayout TargetAcceptedLayout HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate3_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate3_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate3_Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate3_Jobs lam C)

private abbrev cvqcPrivate3_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate3_LeafColumns := R.cvqcPrivate3_Roots → Fin (14^cvqcPrivate3_D lam C) → RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ

variable (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate3_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate3_V lam C) ≤ reports)

/-- The combined original pad table before any Section 10 packet has been opened. -/
def originalCCZForestStartPads : R.OriginalCCZForestSlot lam C → Pad (Positions (cvqcPrivate3_V lam C)) :=
  let F := B.fourReplay gates reports hSlots
  let bank := (targetOriginalFourPadBanksEquiv (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) lam C F.originalRosterKeyTape.1).1
  targetOriginalForestPhysicalPadEquiv R (R.originalCCZForestLeaf B hJobs,bank,R.originalCCZForestAux B hJobs)

variable (member : R.cvqcPrivate3_Roots → CCZPublicMembers (cvqcPrivate3_D lam C))
    (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate3_D lam C) (s : NativeCCZKeyState (cvqcPrivate3_V lam C))

/-- The normalized original initial forest state in its actual physical chart. -/
def originalCCZForestStartKet (leaf : R.cvqcPrivate3_LeafColumns) : QState ambient :=
  let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
  let start := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
  let E := R.originalCCZForestStartIndex (lam := lam) (C := C) member
  let k r := R.originalCCZForestStartPads B hJobs hSlots (R.originalCCZForestStartGroupEquiv (E.symm r))
  let φ := R.originalCCZForestStartClearProduct member
    (R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf B.originalTargetCCZOrder)
  fun x => (packetBankPadMatrix R.π k *ᵥ φ) (ambientPacketBasis start x).1 *
    (if (ambientPacketBasis start x).2 = (fun _ => false) then 1 else 0)

/-- How a prescribed unnormalized original graph leaf is represented at the
entry to the joint Section 10 forest. -/
def OriginalCCZForestStartLeafFactors (columns : cvqcPrivate3_Columns (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C))
    (c : R.cvqcPrivate3_Roots → Fin (14^cvqcPrivate3_D lam C) → ℂ) (leaf : R.cvqcPrivate3_LeafColumns) : Prop :=
  let F := B.fourReplay gates reports hSlots
  ∀ (j : R.cvqcPrivate3_Roots) (l : Fin (14^cvqcPrivate3_D lam C)) (a : RegisterBasis (cvqcPrivate3_V lam C) 3),
    let hChart := hJobs.symm.trans (R.rootAt j).jobsEq
    originalCCZLeafPacketColumn (originalCCZBlockColumns hChart (F.originalRosterAfterFourColumns columns)) l a =
      c j l * originalPaddedChildColumn R.π (R.originalCCZForestLeaf B hJobs j l) (leaf j l) a

private theorem cvqcPrivate3_startKet_prod_reorder {J L N A Q H I : Type*}
    [Fintype J] [Fintype L] [Fintype N] [Fintype A] [Fintype Q] [Fintype H] [Fintype I]
    (e : I ≃ J) (c x : J → L → ℂ) (y : J → N → A → ℂ) (k : Q ⊕ H → ℂ) (a : I → ℂ) :
    ((∏ i, k i) *
      ∏ i : I, ((∏ l, c (e i) l * x (e i) l) * (∏ n, ∏ u, y (e i) n u)) * a i) =
    (∏ j, ∏ l, c j l) *
      ∏ g : ((J × L) ⊕ (J × N × A)) ⊕ ((Q ⊕ H) ⊕ I),
        Sum.elim (Sum.elim (fun p : J × L => x p.1 p.2) (fun p : J × N × A => y p.1 p.2.1 p.2.2))
          (Sum.elim k a) g := by
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  rw [e.prod_comp (fun j => ∏ l, c j l),e.prod_comp (fun j => ∏ l, x j l),
    e.prod_comp (fun j => ∏ n, ∏ u, y j n u)]
  ac_rfl

/-- The actual post-Four decorated state feeds the entire original
joint forest with one product of incoming graph leaf scales. No
packet order or original pad is replaced. -/
theorem originalCCZForestStartKet_eq
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (cvqcPrivate3_V lam C) (cvqcPrivate3_Width lam C))
    (columns : cvqcPrivate3_Columns (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C))
    (c : R.cvqcPrivate3_Roots → Fin (14^cvqcPrivate3_D lam C) → ℂ) (leaf : R.cvqcPrivate3_LeafColumns)
    (hFactors : R.OriginalCCZForestStartLeafFactors B hJobs hSlots columns c leaf) :
    let plans := preparationRosterPlans (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) B.bits B.perm (cvqcPrivate3_Jobs lam C) B.tapes
    (∀ q : Fin (cvqcPrivate3_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate3_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate3_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate3_D lam C) ⟨0,by decide⟩) →
    (B.fourReplay gates reports hSlots).originalRosterAfterFourCCZDecoratedCipher columns =
      (∏ j, ∏ l, c j l) • R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf := by
  intro plans hInitial
  funext x
  let v := cvqcPrivate3_V lam C
  let depth := cvqcPrivate3_D lam C
  let F := B.fourReplay gates reports hSlots
  let after := F.originalRosterAfterFourColumns columns
  let e := targetOriginalCCZRootEquiv R hJobs
  let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
  let pad := R.originalCCZForestStartPads B hJobs hSlots
  let group := R.originalCCZForestStartCipherGroup B hJobs gates reports hSlots leaf B.originalTargetCCZOrder fresh pad x
  let blank := F.originalRosterAfterFourCCZBlank x
  let a (i : TargetCCZIndex lam C) := group (.inr (.inr i))
  let k (i : Fin (cvqcPrivate3_Width lam C) ⊕ TargetHadamardIndex lam C) := group (.inr (.inl i))
  let l (j : R.cvqcPrivate3_Roots) (b : Fin (14^depth)) := group (.inl (.inl (j,b)))
  let node (j : R.cvqcPrivate3_Roots) (n : CCZTreeNode depth) (w : CCZPreparedAuxJob) := group (.inl (.inr (j,n,w)))
  have hAux (j : R.cvqcPrivate3_Roots) n (p : CCZNodeAuxPacket) : pad (.inl (j,.inr (n,p))) =
      (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inr (n,p)) B.keyDigits := rfl
  have hProduct := R.originalCCZForestStartPreparedProduct_cipher B hJobs hRoster hPerm member
    gates reports hSlots leaf B.originalTargetCCZOrder fresh
    (targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s) pad hAux x
  have hBlank := R.targetOriginalCCZForestStart_blank hJobs member B hRoster hDepth s hSlots x
  have hKet : (R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf) x =
      (∏ p, group p) * blank := by
    unfold originalCCZForestStartKet
    rw [← hBlank]
    exact congrArg (· * blank) hProduct
  have hGroupFour :
      forestSelectedProduct F.originalWirePlacement (fun z => z ∈ Set.range (targetOriginalFourRoots v depth lam C))
        F.preparedLeaf x = ∏ i, k i :=
    originalCCZForestStart_targetFresh_four B R hJobs hRoster hDepth s hSlots hPerm initial x hInitial
  have hRoot (i : TargetCCZIndex lam C) :
      targetOriginalCCZBlockColumn B.place (decorateRoster after) i x =
        ((∏ b, c (e i) b * l (e i) b) * (∏ n, ∏ w, node (e i) n w)) * a i := by
    let j := e i
    let hChart := hJobs.symm.trans (R.rootAt j).jobsEq
    let P := R.originalCCZReplayBlock B hJobs j
    obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i R hJobs
    have hBlock := B.originalCCZBlock_arbitraryInput hChart gates reports hSlots i hStart hEnd after
      (F.originalRosterAfterFourColumns_root columns) x
    have hFresh : P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x = a i :=
      originalCCZForestStart_targetFresh_bank_ccz B R hJobs hRoster hDepth s hSlots hPerm initial i x hInitial
    have hLeaves :
        (∏ b : Fin (14^depth), originalCCZLeafPacketColumn (originalCCZBlockColumns hChart after) b
          (fun r => P.decoderPacketReport x (.inl (b,r)))) =
          ∏ b, c j b * l j b := by
      apply Finset.prod_congr rfl
      intro b _
      exact hFactors j b _
    change targetOriginalCCZBlockColumn B.place (decorateRoster after) i x =
      ((∏ b, c j b * l j b) * (∏ n, ∏ w, node j n w)) * a i
    exact hBlock.trans (congrArg₂ (· * ·) (congrArg (· * (∏ n, ∏ w, node j n w)) hLeaves) hFresh)
  have hWhole := targetOriginalForest_partition B.place (decorateRoster after) x
  change forestSelectedProduct F.originalWirePlacement isPreparedLeaf (decorateRoster after) x =
    forestSelectedProduct F.originalWirePlacement (fun z => z ∈ Set.range (targetOriginalFourRoots v depth lam C))
      (decorateRoster after) x * ∏ i : TargetCCZIndex lam C, targetOriginalCCZBlockColumn B.place (decorateRoster after) i x at hWhole
  rw [targetOriginalFourDecorated_roots_eq B hSlots after (F.originalRosterAfterFourColumns_root columns) x,hGroupFour] at hWhole
  have hS := F.originalRosterAfterFourCCZDecoratedCipher_forest columns x
  change F.originalRosterAfterFourCCZDecoratedCipher columns x =
    (∏ j, ∏ b, c j b) * R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf x
  rw [hS,hWhole,hKet]
  rw [Finset.prod_congr rfl (fun i _ => hRoot i),cvqcPrivate3_startKet_prod_reorder e c l node k a]
  refine (mul_assoc _ _ _).trans ?_
  apply congrArg (fun z : ℂ => (∏ j, ∏ b, c j b) * (z * blank))
  apply Finset.prod_congr rfl
  rintro ((⟨j,b⟩|⟨j,n,w⟩)|(i|i)) _ <;> rfl

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGraph


set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16300
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection
open CCZGlobalPreparationLayout TargetAcceptedLayout HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate4_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate4_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate4_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate4_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate4_Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev cvqcPrivate4_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate4_Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate4_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate4_V lam C) ≤ reports)

private abbrev cvqcPrivate4_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate4_LeafColumns := R.cvqcPrivate4_Roots → Fin (14^cvqcPrivate4_D lam C) → RegisterBasis (cvqcPrivate4_V lam C) 3 → ℂ

/-- The job index of the same original unopened leaf in the authenticated graph roster. -/
def originalCCZForestStartJobIndex (j : R.cvqcPrivate4_Roots) : Fin (cczRootJobIndices (cvqcPrivate4_Jobs lam C)).length :=
  Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs) j

private theorem cvqcPrivate4_originalCCZForestStartJobIndex_offset (j : R.cvqcPrivate4_Roots) :
    (originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) (R.originalCCZForestStartJobIndex hJobs j)).val =
      (R.rootAt j).before.length := by
  have h : ∀ (S T : List PreparationTreeKind) (h : S = T) (i : Fin (cczRootJobIndices S).length),
      (cczRootJobIndices T)[Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) h) i] =
        (cczRootJobIndices S)[i] := by
    rintro S _ rfl i
    rfl
  exact (h R.jobs (cvqcPrivate4_Jobs lam C) hJobs j).trans (R.rootAt j).prefixLength.symm

/-- All original unopened leaves in the actual ranked graph record have
a normalized factorization with their exact own physical pads. The unit
factors are ideal off the original graph fault set. -/
theorem originalCCZForestStartGraph_leafFactors
    (hPerm : B.perm = flatTrapPermutation R.π)
    (p : cvqcPrivate4_Rows (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C) → ZMod 2 × ZMod 2)
    (clear : cvqcPrivate4_Columns (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C))
    (fault : R.cvqcPrivate4_Roots → Fin (14^cvqcPrivate4_D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let split := originalRosterSelectedGraphPadSplit (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C)
    let column (j : R.cvqcPrivate4_Roots) (l : Fin (14^cvqcPrivate4_D lam C)) :=
      let i := R.originalCCZForestStartJobIndex hJobs j
      clear (originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate4_D lam C) i l)
    (split p).2 = (split F.originalRosterSelectedGraphPadTable).2 →
    (∀ (j : R.cvqcPrivate4_Roots) l, fault j l = false →
      let i := originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) (R.originalCCZForestStartJobIndex hJobs j)
      ∃ c : ℂ, column j l = c • (cvqcPrivate4_Jobs lam C)[i].plainResourceColumn (cvqcPrivate4_V lam C) (F.originalJobSecret i) B.perm) →
    ∃ (c : R.cvqcPrivate4_Roots → Fin (14^cvqcPrivate4_D lam C) → ℂ) (leaf : R.cvqcPrivate4_LeafColumns),
      R.OriginalCCZForestStartLeafFactors B hJobs hSlots (originalRosterGraphPaddedColumns p clear) c leaf ∧
      ∀ j l, bornWeight (leaf j l) = 1 ∧ ‖c j l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) := by
  intro F split column hSame hClean
  let v := cvqcPrivate4_V lam C
  let d := cvqcPrivate4_D lam C
  let before (j : R.cvqcPrivate4_Roots) := (R.rootAt j).before
  let after (j : R.cvqcPrivate4_Roots) := (R.rootAt j).after
  let hChart (j : R.cvqcPrivate4_Roots) : cvqcPrivate4_Jobs lam C = cczGlobalJobs d (before j) (after j) :=
    hJobs.symm.trans (R.rootAt j).jobsEq
  let P (j : R.cvqcPrivate4_Roots) := R.originalCCZReplayBlock B hJobs j
  let pad := R.originalCCZForestLeaf B hJobs
  let cc (j : R.cvqcPrivate4_Roots) := originalCCZBlockColumns (hChart j)
    (F.originalRosterAfterFourColumns (originalRosterGraphPaddedColumns p clear))
  have hCode (j : R.cvqcPrivate4_Roots) : PreparationTreeKind.reportPerm v (P j).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro b
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have hOne (j : R.cvqcPrivate4_Roots) :
      ∃ (c : Fin (14^d) → ℂ) (φ : Fin (14^d) → RegisterBasis v 3 → ℂ), ∀ l,
        bornWeight (φ l) = 1 ∧ ‖c l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → φ l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) ∧
        ∀ a, originalCCZLeafPacketColumn (cc j) l a = c l * originalPaddedChildColumn R.π (pad j l) (φ l) a := by
    let i := R.originalCCZForestStartJobIndex hJobs j
    obtain ⟨c,φ,hφ⟩ := B.originalAfterFour_graphBlockLeafNormalized (hChart j) gates reports hSlots
      i (R.cvqcPrivate4_originalCCZForestStartJobIndex_offset hJobs j) p clear (fault j) hSame (hClean j)
    refine ⟨c,φ,fun l => ⟨(hφ l).1,(hφ l).2.1,(hφ l).2.2.1,?_⟩⟩
    intro a
    have h := (hφ l).2.2.2 a
    change originalCCZLeafPacketColumn (cc j) l a =
      c l * originalPaddedChildColumn (PreparationTreeKind.reportPerm v (P j).π) (pad j l) (φ l) a at h
    rw [hCode j] at h
    exact h
  choose c φ hφ using hOne
  exact ⟨c,φ,fun j l => (hφ j l).2.2.2,
    fun j l => ⟨(hφ j l).1,(hφ j l).2.1,(hφ j l).2.2.1⟩⟩

/-- The same unopened graph column gives the same normalized clear
leaf throughout the uniform original physical pad fiber. -/
def originalCCZForestStartGraphLeaf (clear : cvqcPrivate4_Columns (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C))
    (fault : R.cvqcPrivate4_Roots → Fin (14^cvqcPrivate4_D lam C) → Bool) (j : R.cvqcPrivate4_Roots) (leaf : Fin (14^cvqcPrivate4_D lam C)) :
    RegisterBasis (cvqcPrivate4_V lam C) 3 → ℂ :=
  let i := R.originalCCZForestStartJobIndex hJobs j
  let a := originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) i
  originalGraphCCZColumn_unit
    (originalCCZClearPacketColumn _ (originalCCZRosterJobIndex_kind i) (cvqcPrivate4_V lam C) R.π
      (clear a (originalCCZRosterLeafIndex (cvqcPrivate4_D lam C) i leaf))) (fault j leaf)

/-- The original graph-to-CCZ ciphertext identity uses a canonical
clear input on the same unopened physical key addresses. -/
theorem originalCCZForestStartGraph_leafFactors_unit
    (hPerm : B.perm = flatTrapPermutation R.π)
    (p : cvqcPrivate4_Rows (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C) → ZMod 2 × ZMod 2)
    (clear : cvqcPrivate4_Columns (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C))
    (fault : R.cvqcPrivate4_Roots → Fin (14^cvqcPrivate4_D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let split := originalRosterSelectedGraphPadSplit (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C)
    let column (j : R.cvqcPrivate4_Roots) (l : Fin (14^cvqcPrivate4_D lam C)) :=
      let i := R.originalCCZForestStartJobIndex hJobs j
      clear (originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate4_D lam C) i l)
    let leaf := R.originalCCZForestStartGraphLeaf hJobs clear fault
    (split p).2 = (split F.originalRosterSelectedGraphPadTable).2 →
    (∀ (j : R.cvqcPrivate4_Roots) l, fault j l = false →
      let i := originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) (R.originalCCZForestStartJobIndex hJobs j)
      ∃ c : ℂ, column j l = c • (cvqcPrivate4_Jobs lam C)[i].plainResourceColumn (cvqcPrivate4_V lam C) (F.originalJobSecret i) B.perm) →
    ∃ c : R.cvqcPrivate4_Roots → Fin (14^cvqcPrivate4_D lam C) → ℂ,
      R.OriginalCCZForestStartLeafFactors B hJobs hSlots (originalRosterGraphPaddedColumns p clear) c leaf ∧
      ∀ j l, bornWeight (leaf j l) = 1 ∧ ‖c j l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) := by
  intro F split column leaf hSame hClean
  let v := cvqcPrivate4_V lam C
  let d := cvqcPrivate4_D lam C
  let before (j : R.cvqcPrivate4_Roots) := (R.rootAt j).before
  let after (j : R.cvqcPrivate4_Roots) := (R.rootAt j).after
  let hChart (j : R.cvqcPrivate4_Roots) : cvqcPrivate4_Jobs lam C = cczGlobalJobs d (before j) (after j) :=
    hJobs.symm.trans (R.rootAt j).jobsEq
  let P (j : R.cvqcPrivate4_Roots) := R.originalCCZReplayBlock B hJobs j
  let pad := R.originalCCZForestLeaf B hJobs
  let cc (j : R.cvqcPrivate4_Roots) := originalCCZBlockColumns (hChart j)
    (F.originalRosterAfterFourColumns (originalRosterGraphPaddedColumns p clear))
  have hCode (j : R.cvqcPrivate4_Roots) : PreparationTreeKind.reportPerm v (P j).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro b
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have hOne (j : R.cvqcPrivate4_Roots) : ∃ c : Fin (14^d) → ℂ, ∀ l,
        bornWeight (leaf j l) = 1 ∧ ‖c l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) ∧
        ∀ a, originalCCZLeafPacketColumn (cc j) l a = c l * originalPaddedChildColumn R.π (pad j l) (leaf j l) a := by
    let i := R.originalCCZForestStartJobIndex hJobs j
    have h := B.originalAfterFour_graphBlockLeafNormalized_unit (hChart j) gates reports hSlots
      i (R.cvqcPrivate4_originalCCZForestStartJobIndex_offset hJobs j) p clear (fault j) hSame (hClean j)
    dsimp only at h
    have hReport : PreparationTreeKind.reportPerm v (B.originalCCZBlock (hChart j)).π = R.π := hCode j
    rw [hReport] at h
    exact h
  choose c hφ using hOne
  exact ⟨c,fun j l => (hφ j l).2.2.2,fun j l => ⟨(hφ j l).1,(hφ j l).2.1,(hφ j l).2.2.1⟩⟩

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartDensity


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14700
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection
open CCZGlobalPreparationLayout TargetAcceptedLayout HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate5_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate5_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate5_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate5_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate5_Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate5_Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate5_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate5_V lam C) ≤ reports)

private abbrev cvqcPrivate5_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate5_LeafColumns := R.cvqcPrivate5_Roots → Fin (14^cvqcPrivate5_D lam C) → RegisterBasis (cvqcPrivate5_V lam C) 3 → ℂ

/-- The Born weight removed when normalizing all original unopened CCZ leaves. -/
def originalCCZForestStartGraphWeight (clear : cvqcPrivate5_Columns (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (cvqcPrivate5_Jobs lam C)) : ℝ :=
  ∏ j : R.cvqcPrivate5_Roots, ∏ l : Fin (14^cvqcPrivate5_D lam C),
    let i := R.originalCCZForestStartJobIndex hJobs j
    bornWeight (clear (originalCCZRosterJobIndex (cvqcPrivate5_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate5_D lam C) i l))

/-- The normalized unopened leaves initialize the original clear forest invariant. -/
theorem originalCCZForestClearInvariant_zero
    (fault : R.cvqcPrivate5_Roots → Fin (14^cvqcPrivate5_D lam C) → Bool) (leaf : R.cvqcPrivate5_LeafColumns)
    (hLeaf : ∀ j l, bornWeight (leaf j l) = 1 ∧
      (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) :
    R.OriginalCCZForestClearInvariant fault 0
      (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) := by
  intro j a ha
  have hPrefix : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
  rw [hPrefix,cczLiveSources_nil] at ha
  obtain ⟨l,_,hl⟩ := Finset.mem_map.mp ha
  cases hl
  exact hLeaf j l

private theorem cvqcPrivate5_originalForestStart_amplitudeScale {A : Type*} (c : ℂ) (x : A → ℂ) :
    amplitudeDensity (c • x) = (‖c‖^2 : ℝ) • amplitudeDensity x := by
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,star_mul,Complex.real_smul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

/-- The normalized clear part entering the original forest depends on
the graph column and its original fault flag. The retained physical
pads apply only in the subsequent padded density. -/
theorem originalCCZForestStartGraph_density_unit
    (hPerm : B.perm = flatTrapPermutation R.π)
    (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate5_D lam C)
    (initial : RegisterKeys (cvqcPrivate5_V lam C) (cvqcPrivate5_Width lam C))
    (clear : cvqcPrivate5_Columns (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (cvqcPrivate5_Jobs lam C)) (fault : R.cvqcPrivate5_Roots → Fin (14^cvqcPrivate5_D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) B.bits B.perm (cvqcPrivate5_Jobs lam C) B.tapes
    let p := F.originalRosterSelectedGraphPadTable
    let cols := originalRosterGraphPaddedColumns p clear
    let seed := NativeCCZKeyState.initial ambient R.nodes
    let keys (j : R.cvqcPrivate5_Roots) := Sum.elim (R.originalCCZForestLeaf B hJobs j) (fun _ => fun _ => ⟨0,0⟩)
    let leaf := R.originalCCZForestStartGraphLeaf hJobs clear fault
    (∀ q : Fin (cvqcPrivate5_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate5_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate5_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate5_D lam C) ⟨0,by decide⟩) →
    (∀ (j : R.cvqcPrivate5_Roots) (l : Fin (14^cvqcPrivate5_D lam C)), fault j l = false →
      let i := R.originalCCZForestStartJobIndex hJobs j
      let a := originalCCZRosterJobIndex (cvqcPrivate5_Jobs lam C) i
      ∃ c : ℂ, clear a (originalCCZRosterLeafIndex (cvqcPrivate5_D lam C) i l) =
        c • (cvqcPrivate5_Jobs lam C)[a].plainResourceColumn (cvqcPrivate5_V lam C) (F.originalJobSecret a) B.perm) →
    R.OriginalCCZForestClearInvariant fault 0
        (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      0 ≤ R.originalCCZForestStartGraphWeight hJobs clear ∧
      ∀ (member : R.cvqcPrivate5_Roots → CCZPublicMembers (cvqcPrivate5_D lam C)),
        R.OriginalCCZForestFrontier B hJobs member keys 0 seed ∧
        ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
          amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher cols) =
            (R.originalCCZForestStartGraphWeight hJobs clear) •
              amplitudeDensity (G *ᵥ R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth seed leaf) := by
  intro F plans p cols seed keys leaf hInitial hClean
  obtain ⟨c,hFactors,hUnit⟩ :=
    R.originalCCZForestStartGraph_leafFactors_unit B hJobs hSlots hPerm p clear fault rfl hClean
  have hInvariant := R.originalCCZForestClearInvariant_zero fault leaf
    (fun j l => ⟨(hUnit j l).1,(hUnit j l).2.2⟩)
  have hWeight : ‖∏ j, ∏ l, c j l‖^2 = R.originalCCZForestStartGraphWeight hJobs clear := by
    simp only [originalCCZForestStartGraphWeight,norm_prod,← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun l _ => (hUnit j l).2.1))
  refine ⟨hInvariant,by rw [← hWeight]; exact sq_nonneg _,?_⟩
  intro member
  refine ⟨R.originalCCZForestFrontier_initial B hJobs member keys (fun _ _ _ => rfl),?_⟩
  intro n G
  have hStart := R.originalCCZForestStartKet_eq B hJobs hSlots member hRoster hDepth seed
    hPerm initial cols c leaf hFactors hInitial
  rw [hStart,Matrix.mulVec_smul,cvqcPrivate5_originalForestStart_amplitudeScale,hWeight]

/-- Every admitted post-Four pure row enters the original CCZ forest
with its exact original live key state, original normalized clear
factors, and the literal graph leaf weight. This equality holds for
the same arbitrary ciphertext operator and any public member schedule. -/
theorem originalCCZForestStartGraph_density
    (hPerm : B.perm = flatTrapPermutation R.π)
    (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate5_D lam C)
    (initial : RegisterKeys (cvqcPrivate5_V lam C) (cvqcPrivate5_Width lam C))
    (clear : cvqcPrivate5_Columns (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (cvqcPrivate5_Jobs lam C)) (fault : R.cvqcPrivate5_Roots → Fin (14^cvqcPrivate5_D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) B.bits B.perm (cvqcPrivate5_Jobs lam C) B.tapes
    let p := F.originalRosterSelectedGraphPadTable
    let cols := originalRosterGraphPaddedColumns p clear
    let seed := NativeCCZKeyState.initial ambient R.nodes
    let keys (j : R.cvqcPrivate5_Roots) := Sum.elim (R.originalCCZForestLeaf B hJobs j) (fun _ => fun _ => ⟨0,0⟩)
    (∀ q : Fin (cvqcPrivate5_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate5_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate5_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate5_D lam C) ⟨0,by decide⟩) →
    (∀ (j : R.cvqcPrivate5_Roots) (l : Fin (14^cvqcPrivate5_D lam C)), fault j l = false →
      let i := R.originalCCZForestStartJobIndex hJobs j
      let a := originalCCZRosterJobIndex (cvqcPrivate5_Jobs lam C) i
      ∃ c : ℂ, clear a (originalCCZRosterLeafIndex (cvqcPrivate5_D lam C) i l) =
        c • (cvqcPrivate5_Jobs lam C)[a].plainResourceColumn (cvqcPrivate5_V lam C) (F.originalJobSecret a) B.perm) →
    ∃ leaf : R.cvqcPrivate5_LeafColumns,
      R.OriginalCCZForestClearInvariant fault 0
        (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      0 ≤ R.originalCCZForestStartGraphWeight hJobs clear ∧
      ∀ (member : R.cvqcPrivate5_Roots → CCZPublicMembers (cvqcPrivate5_D lam C)),
        R.OriginalCCZForestFrontier B hJobs member keys 0 seed ∧
        ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
          amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher cols) =
            (R.originalCCZForestStartGraphWeight hJobs clear) •
              amplitudeDensity (G *ᵥ R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth seed leaf) := by
  intro F plans p cols seed keys hInitial hClean
  exact ⟨R.originalCCZForestStartGraphLeaf hJobs clear fault,
    R.originalCCZForestStartGraph_density_unit B hJobs hSlots hPerm hRoster hDepth initial clear fault hInitial hClean⟩

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartPadRecorded


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10700
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection CCZGlobalPreparationLayout
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate6_Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate6_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate6_V lam C) ≤ reports)

/-- The initial whole-forest pad table is exactly the equivalence on
the original retained graph CCZ leaves and surviving Four root keys. -/
theorem originalCCZForestStartPads_recorded :
    let F := B.fourReplay gates reports hSlots
    let p := ((originalRosterSelectedGraphPadSplit (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (cvqcPrivate6_Jobs lam C) F.originalRosterSelectedGraphPadTable).2,
      F.originalRosterKeyTape.1)
    R.originalCCZForestStartPads B hJobs hSlots =
      targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R hJobs p) := by
  intro F p
  obtain ⟨hLeaf,hAux⟩ := B.targetOriginalForestPadBanks_recorded R hJobs hSlots
  let w := targetOriginalForestPadBanks R hJobs p
  let fresh := (targetOriginalFourPadBanksEquiv (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) lam C F.originalRosterKeyTape.1).1
  have he : w = (R.originalCCZForestLeaf B hJobs,fresh,R.originalCCZForestAux B hJobs) :=
    Prod.ext hLeaf (Prod.ext rfl hAux)
  exact congrArg (targetOriginalForestPhysicalPadEquiv R) he.symm

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureStart


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
attribute [local irreducible] protocolScale protocolPreparationJobs

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient)
variable (B : TargetAcceptedLayout (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows (cvqcPrivate7_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate7_V lam C) ≤ reports)
variable (hDepth : 0 < cvqcPrivate7_D lam C) (s : NativeCCZKeyState (cvqcPrivate7_V lam C))

private abbrev cvqcPrivate7_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate7_Leaves := R.cvqcPrivate7_Roots → Fin (14^cvqcPrivate7_D lam C) → RegisterBasis (cvqcPrivate7_V lam C) 3 → ℂ

/-- The start image of the actual admitted post-Four density is the
same pure forest state that advances through the original node cuts.
There are no retired reports at this boundary. -/
theorem originalCCZForestStartKet_eq_pure
    (hPerm : B.perm = flatTrapPermutation R.π) (member : R.cvqcPrivate7_Roots → CCZPublicMembers (cvqcPrivate7_D lam C))
    (leaf : R.cvqcPrivate7_Leaves) (idle : R.cvqcPrivate7_Roots → CCZTreeNode (cvqcPrivate7_D lam C) → RegisterBasis (cvqcPrivate7_V lam C) 3 → ℂ) :
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let p := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
    let blank : QState ambient := fun x => if (ambientPacketBasis p x).2 = (fun _ => false) then 1 else 0
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let pad := R.originalCCZForestStartPads B hJobs hSlots
    R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf =
      R.originalCCZForestPureKet B hJobs 0 member gates reports hSlots (fun j => Sum.elim (leaf j) (idle j))
        pad B.originalTargetCCZOrder fresh (fun _ _ => 1) blank := by
  intro geom p blank fresh pad
  funext x
  let hFresh := targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s
  have hProduct := R.originalCCZForestStartPreparedProduct_cipher B hJobs hRoster hPerm member gates reports hSlots
    leaf B.originalTargetCCZOrder fresh hFresh pad (fun _ _ _ => rfl) x
  let group := R.originalCCZForestStartCipherGroup B hJobs gates reports hSlots leaf B.originalTargetCCZOrder fresh pad x
  let all (j : R.cvqcPrivate7_Roots) := (∏ l : Fin (14^cvqcPrivate7_D lam C), group (.inl (.inl (j,l)))) *
    (∏ n : CCZTreeNode (cvqcPrivate7_D lam C), ∏ u : CCZPreparedAuxJob, group (.inl (.inr (j,n,u))))
  refine (congrArg (fun z : ℂ => z * blank x) hProduct).trans ?_
  have hTree (j : R.cvqcPrivate7_Roots) :
      R.originalCCZForestTreeKet B hJobs 0 member gates reports hSlots (fun j => Sum.elim (leaf j) (idle j)) pad j x = all j := by
    have hz : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
    have hr : R.originalCCZTreeRest 0 j = cczTreeNodeOrder (cvqcPrivate7_D lam C) := by
      rw [originalCCZTreeRest,hz,List.length_nil,List.drop_zero]
    have hNodes : (cczTreeNodeOrder (cvqcPrivate7_D lam C)).toFinset = Finset.univ := by
      ext n
      simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
      exact cczTreeNodeOrder_mem n
    unfold originalCCZForestTreeKet originalArbitraryFrontier
    rw [hz,hr,cczLiveSources_nil,Finset.prod_map,← List.prod_toFinset _ (cczTreeNodeOrder_nodup _),hNodes]
    simp only [Pi.one_apply,mul_one]
    rfl
  unfold originalCCZForestPureKet originalCCZForestFreshKet
  simp only [hTree,mul_one,all,Fintype.prod_sum_type,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  ac_rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartPadWitness


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10700
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate8_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate8_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

private theorem cvqcPrivate8_physicalPad_initial_packet
    {v d ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (w : OriginalCCZBoundaryRealization v d ambient lam C Vfy x start gates reports 0 split tracks)
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v))
    (hSeed : w.seed = NativeCCZKeyState.initial ambient w.run.nodes)
    (j : Fin (cczRootJobIndices w.run.jobs).length) (p : CCZTreePacket d) :
    w.physicalPad fresh (.inl (j,p)) =
      (w.run.originalCCZReplayBlock w.layout w.jobs j).originalPacketPad p w.layout.keyDigits := by
  let P := w.run.originalCCZReplayBlock w.layout w.jobs j
  let f (s : NativeCCZKeyState v) := P.liveTreePad w.layout.keyDigits s p
  change f w.seed = P.originalPacketPad p w.layout.keyDigits
  exact (congrArg f hSeed).trans (P.originalTree_initialLivePad w.layout.keyDigits w.run.nodes p)

/-- The effective key state of an admitted zero-boundary realization
reads the same original physical pad table as the entering forest ket. -/
theorem physicalPad_start
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (w : OriginalCCZBoundaryRealization (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
    (hSeed : w.seed = NativeCCZKeyState.initial ambient w.run.nodes)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate8_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate8_V lam C) ≤ reports) :
    let F := w.layout.fourReplay gates reports hSlots
    let fresh := targetOriginalFreshPacketPadEquiv (cvqcPrivate8_V lam C) lam C
      (targetOriginalFourPadBanksEquiv (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) lam C F.originalRosterKeyTape.1).1
    w.physicalPad fresh = w.run.originalCCZForestStartPads w.layout w.jobs hSlots := by
  intro F fresh
  let bank : TargetOriginalFourPadBanks (cvqcPrivate8_V lam C) lam C :=
    (targetOriginalFourPadBanksEquiv (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) lam C F.originalRosterKeyTape.1).1
  let K := targetOriginalForestPhysicalPadEquiv w.run
    (w.run.originalCCZForestLeaf w.layout w.jobs,bank,w.run.originalCCZForestAux w.layout w.jobs)
  change w.physicalPad fresh = K
  have hSplit := targetOriginalForestPhysicalPadEquiv_apply (lam := lam) (C := C) w.run
    (w.run.originalCCZForestLeaf w.layout w.jobs) bank (w.run.originalCCZForestAux w.layout w.jobs)
  funext a
  rcases a with ⟨j,⟨l,r⟩|⟨n,b⟩⟩|t
  · let P := w.run.originalCCZReplayBlock w.layout w.jobs j
    have hw : w.physicalPad fresh (.inl (j,.inl (l,r))) = P.originalPacketPad (.inl (l,r)) w.layout.keyDigits :=
      cvqcPrivate8_physicalPad_initial_packet w fresh hSeed j (.inl (l,r))
    have hk : K (.inl (j,.inl (l,r))) = P.originalPacketPad (.inl (l,r)) w.layout.keyDigits :=
      hSplit.1 j l r
    exact hw.trans hk.symm
  · let P := w.run.originalCCZReplayBlock w.layout w.jobs j
    have hw : w.physicalPad fresh (.inl (j,.inr (n,b))) = P.originalPacketPad (.inr (n,b)) w.layout.keyDigits :=
      cvqcPrivate8_physicalPad_initial_packet w fresh hSeed j (.inr (n,b))
    have hk : K (.inl (j,.inr (n,b))) = P.originalPacketPad (.inr (n,b)) w.layout.keyDigits :=
      hSplit.2.1 j n b
    exact hw.trans hk.symm
  · change fresh t = K (.inr t)
    exact (hSplit.2.2 t).symm

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestAllStartPads


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate9_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate9_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate9_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate9_Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) (cvqcPrivate9_Jobs lam C) → ZMod 2 × ZMod 2

/-- The source graph word and retained Four root word represented by
an original occupied physical pad table at the initial CCZ boundary. -/
def originalGraphFourStartPadWord {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate9_Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate9_D lam C))
    (p : R.originalCCZForestSlots lam C 0 member → Pad (Positions (cvqcPrivate9_V lam C))) :
    cvqcPrivate9_Graph lam C × TargetOriginalFourRootPads (cvqcPrivate9_V lam C) lam C :=
  ((targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)).symm
    (fun a => p ⟨a,by
      change a ∈ R.originalCCZForestSlots lam C 0 member
      rw [R.originalCCZForestSlots_zero]
      trivial⟩)

/-- Realizations at every original retained graph/Four pad pair give
the unrestricted uniform physical input family at the zero boundary.
Both independent unopened target and Section 10 pads are retained. -/
theorem originalCCZPhysicalBoundaryFamily_zero_of_startPads_with
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate9_Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate9_D lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate9_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate9_V lam C) ≤ reports)
    (keep : cvqcPrivate9_Graph lam C → TargetOriginalFourRootPads (cvqcPrivate9_V lam C) lam C →
      OriginalCCZBoundaryRealization (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient lam C Vfy x start gates reports 0 split tracks → Prop)
    (hStart : ∀ (graph : cvqcPrivate9_Graph lam C) (root : TargetOriginalFourRootPads (cvqcPrivate9_V lam C) lam C),
      ∃ w : OriginalCCZBoundaryRealization (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient lam C Vfy x start gates reports 0 split tracks,
        w.seed = NativeCCZKeyState.initial ambient w.run.nodes ∧
        w.run.originalCCZForestStartPads w.layout w.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv w.run (targetOriginalForestPadBanks w.run w.jobs (graph,root)) ∧ keep graph root w) :
    let Occupied := R.originalCCZForestSlots lam C 0 member
    let word (p : Occupied → Pad (Positions (cvqcPrivate9_V lam C))) := originalGraphFourStartPadWord R hJobs member p
    ∃ L : OriginalCCZPhysicalBoundaryFamily R member 0 Vfy x start gates reports split tracks lam C,
      (∀ p, keep (word p).1 (word p).2 (L.witness p)) ∧
      ∀ p, L.fresh p = targetOriginalFreshPacketPadEquiv (cvqcPrivate9_V lam C) lam C
        (targetOriginalFourPadBanksEquiv (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) lam C
          ((L.witness p).layout.fourReplay gates reports hSlots).originalRosterKeyTape.1).1 := by
  intro Occupied word
  let pad (p : Occupied → Pad (Positions (cvqcPrivate9_V lam C))) (a : R.OriginalCCZForestSlot lam C) :=
    p ⟨a,by
      change a ∈ R.originalCCZForestSlots lam C 0 member
      rw [R.originalCCZForestSlots_zero]
      trivial⟩
  let E := (targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)
  have hW (p : Occupied → Pad (Positions (cvqcPrivate9_V lam C))) := hStart (word p).1 (word p).2
  let witness (p : Occupied → Pad (Positions (cvqcPrivate9_V lam C))) := (hW p).choose
  let fresh (p : Occupied → Pad (Positions (cvqcPrivate9_V lam C))) :=
    let F := (witness p).layout.fourReplay gates reports hSlots
    targetOriginalFreshPacketPadEquiv (cvqcPrivate9_V lam C) lam C
      (targetOriginalFourPadBanksEquiv (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) lam C F.originalRosterKeyTape.1).1
  refine ⟨⟨hJobs,witness,fresh,fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩,?_,fun _ => rfl⟩
  · intro p a
    let W := witness p
    let slot := R.originalCCZForestSlotTransport W.run (hJobs.trans W.jobs.symm) a.val
    have hSeed : W.seed = NativeCCZKeyState.initial ambient W.run.nodes := (hW p).choose_spec.1
    have hActual : W.physicalPad (fresh p) = W.run.originalCCZForestStartPads W.layout W.jobs hSlots := W.physicalPad_start hSeed hSlots
    have hWitness : W.run.originalCCZForestStartPads W.layout W.jobs hSlots =
        targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs (word p)) :=
      (hW p).choose_spec.2.1
    change W.physicalPad (fresh p) slot = p a
    calc
      _ = W.run.originalCCZForestStartPads W.layout W.jobs hSlots slot := congrFun hActual slot
      _ = targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs (word p)) slot :=
        congrFun hWitness slot
      _ = E (word p) a.val := targetOriginalForestPhysicalPadEquiv_of_jobs R W.run hJobs W.jobs (word p).1 (word p).2 a.val
      _ = p a := congrFun (E.apply_symm_apply (pad p)) a.val
  · intro p
    exact (hW p).choose_spec.2.2

/-- Starting boundary witnesses for all retained graph and Four
key pairs give the original uniform physical input family. -/
theorem originalCCZPhysicalBoundaryFamily_zero_of_startPads
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate9_Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate9_D lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate9_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate9_V lam C) ≤ reports)
    (hStart : ∀ (graph : cvqcPrivate9_Graph lam C) (root : TargetOriginalFourRootPads (cvqcPrivate9_V lam C) lam C),
      ∃ w : OriginalCCZBoundaryRealization (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient lam C Vfy x start gates reports 0 split tracks,
        w.seed = NativeCCZKeyState.initial ambient w.run.nodes ∧
        w.run.originalCCZForestStartPads w.layout w.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv w.run (targetOriginalForestPadBanks w.run w.jobs (graph,root))) :
    Nonempty (OriginalCCZPhysicalBoundaryFamily R member 0 Vfy x start gates reports split tracks lam C) := by
  have hActual (graph : cvqcPrivate9_Graph lam C) (root : TargetOriginalFourRootPads (cvqcPrivate9_V lam C) lam C) :
      ∃ w : OriginalCCZBoundaryRealization (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient lam C Vfy x start gates reports 0 split tracks,
        w.seed = NativeCCZKeyState.initial ambient w.run.nodes ∧
        w.run.originalCCZForestStartPads w.layout w.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv w.run (targetOriginalForestPadBanks w.run w.jobs (graph,root)) ∧ True := by
    obtain ⟨w,hSeed,hPad⟩ := hStart graph root
    exact ⟨w,hSeed,hPad,True.intro⟩
  obtain ⟨L,_⟩ := originalCCZPhysicalBoundaryFamily_zero_of_startPads_with R hJobs member hSlots
    (fun _ _ _ => True) hActual
  exact ⟨L⟩

end

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartAverage


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate10_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate10_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate10_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate10_Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) (cvqcPrivate10_Jobs lam C) → ZMod 2 × ZMod 2

/-- The source graph word and retained Four root word represented by
an original occupied physical pad table at the initial CCZ boundary. -/
def originalGraphFourStartPadEquiv {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate10_Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate10_D lam C)) :
    (R.originalCCZForestSlots lam C 0 member → Pad (Positions (cvqcPrivate10_V lam C))) ≃
      cvqcPrivate10_Graph lam C × TargetOriginalFourRootPads (cvqcPrivate10_V lam C) lam C :=
  let slot : R.OriginalCCZForestSlot lam C ≃ R.originalCCZForestSlots lam C 0 member :=
    ⟨fun a => ⟨a,by rw [R.originalCCZForestSlots_zero]; trivial⟩,Subtype.val,fun _ => rfl,fun a => Subtype.ext rfl⟩
  (Equiv.arrowCongr slot.symm (Equiv.refl _)).trans
    ((targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)).symm

private theorem cvqcPrivate10_average_product_equiv {P U W Y : Type*} [Fintype P] [Fintype U] [Fintype W]
    [AddCommMonoid Y] [Module ℂ Y] (E : P ≃ U × W) (read : U → W → Y) :
    (Fintype.card P : ℂ)⁻¹ • ∑ p : P, read (E p).1 (E p).2 =
      (Fintype.card U : ℂ)⁻¹ • ∑ u : U, (Fintype.card W : ℂ)⁻¹ • ∑ w : W, read u w := by
  let f (p : U × W) := read p.1 p.2
  have h := E.sum_comp f
  have hC := Fintype.card_congr E
  rw [h,hC,Fintype.card_prod,Fintype.sum_prod_type,← Finset.smul_sum,smul_smul]
  rw [Nat.cast_mul,mul_inv_rev,mul_comm ((Fintype.card W : ℂ)⁻¹)]

/-- The uniform original graph and Four-root average becomes exactly
the uniform occupied physical pad average entering Section 10. -/
theorem originalGraphFourStartPadWord_average {ambient lam : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate10_Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate10_D lam C))
    (read : cvqcPrivate10_Graph lam C → TargetOriginalFourRootPads (cvqcPrivate10_V lam C) lam C → Y) :
    let S := R.originalCCZForestSlots lam C 0 member
    let P := S → Pad (Positions (cvqcPrivate10_V lam C))
    let W := TargetOriginalFourRootPads (cvqcPrivate10_V lam C) lam C
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P, let w := originalGraphFourStartPadWord R hJobs member p; read w.1 w.2) =
      (Fintype.card (cvqcPrivate10_Graph lam C) : ℂ)⁻¹ • ∑ c : cvqcPrivate10_Graph lam C, (Fintype.card W : ℂ)⁻¹ • ∑ root : W, read c root := by
  intro S P W
  exact cvqcPrivate10_average_product_equiv (originalGraphFourStartPadEquiv R hJobs member) read

/-- The original raw decoration record can be summed outside the
uniform selected graph and Four root pads even when the physical
realization used to start the CCZ fold is chosen for that record. -/
theorem originalGraphFourStartPadWord_average_sum {ambient lam : ℕ} {C : TargetCircuit}
    {Q Y : Type*} [Fintype Q] [AddCommMonoid Y] [Module ℂ Y]
    (R : Q → NativeCCZRun (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) ambient) (hJobs : ∀ q, (R q).jobs = cvqcPrivate10_Jobs lam C)
    (member : ∀ q, Fin (cczRootJobIndices (R q).jobs).length → CCZPublicMembers (cvqcPrivate10_D lam C))
    (read : Q → cvqcPrivate10_Graph lam C → TargetOriginalFourRootPads (cvqcPrivate10_V lam C) lam C → Y) :
    let W := TargetOriginalFourRootPads (cvqcPrivate10_V lam C) lam C
    let Pads (q : Q) := (R q).originalCCZForestSlots lam C 0 (member q) → Pad (Positions (cvqcPrivate10_V lam C))
    (Fintype.card (cvqcPrivate10_Graph lam C) : ℂ)⁻¹ • ∑ c : cvqcPrivate10_Graph lam C, (Fintype.card W : ℂ)⁻¹ • ∑ root : W, ∑ q, read q c root =
      ∑ q : Q, (Fintype.card (Pads q) : ℂ)⁻¹ • ∑ p : Pads q,
        let w := originalGraphFourStartPadWord (R q) (hJobs q) (member q) p
        read q w.1 w.2 := by
  intro W Pads
  let a := (Fintype.card (cvqcPrivate10_Graph lam C) : ℂ)⁻¹
  let b := (Fintype.card W : ℂ)⁻¹
  calc
    _ = a • ∑ c : cvqcPrivate10_Graph lam C, ∑ q : Q, b • ∑ root : W, read q c root := by
      refine congrArg (a • ·) (Finset.sum_congr rfl fun c _ => ?_)
      rw [Finset.sum_comm,Finset.smul_sum]
    _ = ∑ q : Q, a • ∑ c : cvqcPrivate10_Graph lam C, b • ∑ root : W, read q c root := by
      simp only [Finset.smul_sum,smul_smul]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun q _ =>
      (originalGraphFourStartPadWord_average (R q) (hJobs q) (member q) (read q)).symm

end

end QSampVerif.TriorthogonalCCZ

end


