-- Prove2me | Definitions.hex_1a.hex_37.Def_CVQC_CCZ_9771fe3311
-- name    : CVQC_CCZ_9771fe3311
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:34:19.331516+00:00
-- url     : https://prove2.me/theorems/1a3702a4-3455-5116-ba9e-32dd75125fe2
-- title:
--   CCZ Native Original Decoder Output Basis
-- statement:
--   - **CCZ Native Original Decoder Output Basis.** The retained state and both consumed original report banks form a complete basis of the physical wires after the native decoder.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderOutputBasis](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderOutputBasis.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderOutputBasis.lean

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

import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0



set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev SynRaw (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev BellRaw (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev External := P.OriginalDecoderExternalReference node member
private abbrev Output := OriginalDecoderPadReference v (P.External node member)

/-- The retained state and both consumed original report banks form a
complete basis of the physical wires after the native decoder. -/
noncomputable def originalNodeDecoderTerminalBasis :
    Qubits ambient ≃ P.Output node member × (SynRaw v × BellRaw v) := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let A := RegisterBasis v 42
  let R := AmbientPacketReference (P.syndromePlace node member)
  let x : (A × SynRaw v) × R ≃ (A × R) × SynRaw v :=
    ⟨fun a => ((a.1.1,a.2),a.1.2),fun a => ((a.1.1,a.2),a.1.2),fun _ => rfl,fun _ => rfl⟩
  let y : ((BellRaw v × P.Output node member) × SynRaw v) ≃ P.Output node member × (SynRaw v × BellRaw v) :=
    ⟨fun a => (a.1.2,a.2,a.1.1),fun a => ((a.2.2,a.1),a.2.1),fun _ => rfl,fun _ => rfl⟩
  exact S.trans (((syndromeRegisterBasis (Report v)).prodCongr (Equiv.refl R)).trans
    (x.trans (((P.originalDecoderFullInputBasis node member).prodCongr (Equiv.refl (SynRaw v))).trans y)))

/-- The actual three wires of the retained output, which a parent uses
without copying or reading them in a separate step. -/
noncomputable def originalNodeDecoderActivePlace : Fin 3 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets
    (firstCandidateAddress.trans (node.decoderWorkingPackets member 11)) P.place

theorem originalNodeDecoderActivePlace_at (j : Fin 3) (w : Fin (3*7^v)) :
    P.originalNodeDecoderActivePlace node member (j,w) = P.place (node.retainedPacket member j,w) := by
  change P.place (node.decoderWorkingPackets member 11 (firstCandidateAddress j),w) = _
  rw [node.decoderWorkingPackets_terminal]

/-- The active three packet labels of the original terminal chart are
exactly the physical labels at the retained original node wires. -/
theorem originalNodeDecoderTerminalBasis_active (z : Qubits ambient) :
    let E := P.originalNodeDecoderTerminalBasis node member
    let C := originalDecoderActiveBasis v (P.External node member)
    (C (E z).1).2.1 = (ambientPacketBasis (P.originalNodeDecoderActivePlace node member) z).1 := by
  intro E C
  unfold C
  rw [originalDecoderActiveBasis_report]
  let S := ambientPacketBasis (P.syndromePlace node member)
  let x (j : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 j)
  have hData : (syndromeRegisterBasis (Report v) (S z).1).1 = x :=
    P.syndromeData_eq_decoderWorking node member z
  have hE : (E z).1 = (P.originalDecoderFullInputBasis node member (x,(S z).2)).2 := by
    change (P.originalDecoderFullInputBasis node member ((syndromeRegisterBasis (Report v) (S z).1).1,(S z).2)).2 = _
    rw [hData]
  rw [hE]
  funext j w
  have h := congrFun (P.originalDecoderWorkingOutput_retained node member z j) w
  rw [Function.comp_apply,ambientPacketBasis_used,P.originalNodeDecoderActivePlace_at]
  exact h

theorem originalNodeDecoderTerminalBasis_syndrome (z : Qubits ambient) :
    (P.originalNodeDecoderTerminalBasis node member z).2.1 =
      (syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) z).1).2 := rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ


