-- Prove2me | Definitions.hex_39.hex_59.Def_CVQC_CCZ_67a31798a3
-- name    : CVQC_CCZ_67a31798a3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:38:02.056551+00:00
-- url     : https://prove2.me/theorems/3959bdb1-22f4-5b53-9e88-589de438683d
-- title:
--   CCZ Native Original Adaptive Placed Reference
-- statement:
--   - **CCZ Native Original Adaptive Placed Reference.** The actual clipped syndrome/check and Bell packet words used to retire a complete original node on the larger physical frontier.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptivePlacedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptivePlacedReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptivePlacedReference.lean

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

import Definitions.hex_7a.hex_a1.Def_CVQC_CCZ_96fc2d184f
import Definitions.hex_e8.hex_a2.Def_CVQC_CCZ_3084a8f7bb
import Definitions.hex_c4.hex_a5.Def_CVQC_CCZ_0c5bc0e2ad
import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80



set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Cuts := 14*10
private abbrev Wire (v : ℕ) := Fin (3*7^v)
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Wire v ↪ Fin ambient
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
    (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev BellHistory (v : ℕ) {n : ℕ} (step : ℕ → RoundStep n) :=
  NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11

/-- The actual clipped syndrome/check and Bell packet words used to
retire a complete original node on the larger physical frontier. -/
def originalPlacedTailReports (v : ℕ) {n : ℕ} (cap : ℕ) (F : NativePacketPathFields n) : Tail v :=
  let record := originalNodeClippedRecord v (fun j => (List.ofFn (F.raw j.val)).take cap)
  ((record.2.1.2,record.2.1.1),fun j : OriginalDecoderRemaining 0 => record.2.2 j.1)

/-- The reference of a single complete original reported history,
after reinstalling the retained parent and the untouched exterior on
the actual next frontier. -/
noncomputable def originalNodePlacedFrontierBellCharge {n roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : Placed v roles ambient) (advance : Placed v later ambient) (ξ : AmbientPacketReference all → ℂ)
    (records : Use v) (tail : Tail v)
    (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ) (i : Inactive v) (l : SyndromeRetiredBank v) : ℝ :=
  let raw := (records,tail,i,l)
  let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
  let M := P.originalNodeRetiredParentAmbient node member split tr raw K
  let D (a : Alt v) := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier a)
  let Z := amplitudeDensity (P.originalCCZPlacedNextOutsideColumn node member split tr all advance raw ξ)
  let Ω := (liveReference (RegisterBasis v later) Z).submatrix (ambientPacketBasis advance) (ambientPacketBasis advance)
  ∑ a : Alt v, refMass Ω (M*D a)

/-- Complete outgoing reference budget of the original syndrome, inverse
and Bell replies from a fixed physical injection history. -/
noncomputable def originalNodeAdaptivePlacedTailCharge {n roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (records : Use v) (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr Cuts (P.Load node member)) ℂ)
    (all : Placed v roles ambient) (advance : Placed v later ambient) (ξ : AmbientPacketReference all → ℂ) : ℝ :=
  let bell (j : ℕ) := step (143+j)
  letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
  let G' := P.originalNodeUseTerminalOuter node member split tr records G
  ∑ a : Qubits (step 141).outW.length, ∑ s : NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v)),
    ∑ r : Qubits (step 142).outW.length, ∑ h : BellHistory v step,
      let F := originalNodeAdaptiveTailFields v cap step next prior a r h
      let d := originalDecoderAdaptivePauliTape v bell h
      let Q := P.originalNodeCiphertextTail node member cap F s d G'
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        P.originalNodePlacedFrontierBellCharge node member split tr all advance ξ records
          (originalPlacedTailReports v cap F) Q i l

/-- The original adaptive thirteen-round tail budget transfers exactly
to the physically placed next forest reference. -/
theorem originalNodeAdaptiveTailBudget_placed {n roles outside later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (records : Use v) (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr Cuts (P.Load node member)) ℂ)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (P.originalNodeDecoderActivePlace node member) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range advance)
    (ξ : AmbientPacketReference all → ℂ) :
    let X := originalCCZPlacedOutsideReference (P.fullBankPlace node member) outsideWires all ξ
    let Ω := liveReference (Alt v) X
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let E := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Use v) (Use v) ℂ := Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    P.originalNodeAdaptiveTailBudget node member cap step next prior G'
      (liveReference (RegisterBasis v 3) ((δ ⊗ₖ Ω).submatrix E E)) =
      P.originalNodeAdaptivePlacedTailCharge node member split tr cap step next prior records G all advance ξ := by
  intro X Ω G' E δ
  let bell (j : ℕ) := step (143+j)
  letI : Fintype (BellHistory v step) := nativePacketPauliHistoryFintype (fun _ => BellWidth v) bell 11
  have h := P.originalNodeAdaptiveTailBudget_frontier node member split tr cap step next prior records G Ω
  dsimp only at h
  rw [h]
  unfold originalNodeAdaptivePlacedTailCharge
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  let F := originalNodeAdaptiveTailFields v cap step next prior a r h
  let d := originalDecoderAdaptivePauliTape v bell h
  let Q := P.originalNodeCiphertextTail node member cap F s d G'
  exact (P.originalCCZPlacedNextReference_charge node member split tr all outsideWires advance hApart hAll hNext hRetired
    (records,originalPlacedTailReports v cap F,i,l) ξ (P.originalNodeFrontierBellOuter node member split tr records Q i l)).symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


