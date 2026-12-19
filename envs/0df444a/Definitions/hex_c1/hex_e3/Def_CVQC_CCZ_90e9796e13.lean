-- Prove2me | Definitions.hex_c1.hex_e3.Def_CVQC_CCZ_90e9796e13
-- name    : CVQC_CCZ_90e9796e13
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:20:20.305473+00:00
-- url     : https://prove2.me/theorems/c1e30d69-b11e-52ac-a0f0-7a0e7b3f27b1
-- title:
--   CCZ Native Tree Target Support
-- statement:
--   - **CCZ Native Tree Target Support.** All original packet wires of a Section 10 tree lie in its own instruction's original roster interval.
--   - **CCZ Native Tree Target Handoff.** The original Section 10 retained-root chart and the target's frozen magic reference occupy the same literal physical wires.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeTreeTargetSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeTargetSupport.lean), [Lem_QSampVerif_CCZNativeTreeTargetHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeTargetHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeTargetSupport.lean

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

import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreeTargetSupport


set_option autoImplicit false
set_option maxRecDepth 8300
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- All original packet wires of a Section 10 tree lie in its own
instruction's original roster interval. -/
theorem treePreparedAddress_between (p : CCZTreePacket depth) (q : Fin (3*7^v)) :
    let a := cczTreePreparedAddress v depth before after (p,q)
    before.length ≤ a.1.val ∧
      a.1.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length := by
  intro a
  rcases p with ⟨leaf,r⟩ | ⟨node,p⟩
  · change before.length ≤ before.length+0 ∧ before.length+0 < _
    have hl : 0 < cczEvaluationJobs.length := by decide
    have h := Nat.le_add_right cczEvaluationJobs.length (List.replicate (cczDistillationNodes depth) cczDistillationNodeJobs).flatten.length
    refine ⟨by omega,?_⟩
    rw [gatePreparationJobs,List.length_append]
    omega
  · let packet := cczPreparedAuxPacketEquiv p
    have hb := (cczTreeAuxGateJob node packet).isLt
    change cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal node).val+packet.job.val < _ at hb
    change before.length ≤ (cczGlobalAuxJob before after node packet).val ∧ (cczGlobalAuxJob before after node packet).val < _
    rw [cczGlobalAuxJob_val]
    unfold cczNodeRosterBase at *
    omega

/-- Every target injection auxiliary packet belongs to the evaluation
disclosure of its gate, outside the entire Section 10 tree bank. -/
theorem targetUseFresh_not_tree (p : TargetCCZAuxPacket) (q : Fin (3*7^v)) :
    P.targetUseFreshPlacement (p,q) ∉ Set.range P.place := by
  rintro ⟨⟨a,b⟩,he⟩
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  change global (cczTreePreparedAddress v depth before after (a,b)) =
    global (targetCCZFreshPreparedAddress v depth before after p q) at he
  have h := congrArg (fun z : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => z.1.val) (global.injective he)
  rcases a with ⟨leaf,r⟩ | ⟨node,s⟩
  · change before.length+0 = before.length+p.jobOffset at h
    have hp : 0 < p.jobOffset := by cases p <;> simp [TargetCCZAuxPacket.jobOffset]
    omega
  · change (cczGlobalAuxJob before after node (cczPreparedAuxPacketEquiv s)).val = before.length+p.jobOffset at h
    rw [cczGlobalAuxJob_val] at h
    unfold cczNodeRosterBase at h
    have hp : p.jobOffset < cczEvaluationJobs.length := (List.getElem?_eq_some_iff.mp p.rosterKind).choose
    omega

def treeTargetWires (member : CCZPublicMembers depth) (hDepth : 0 < depth) : Set (Fin ambient) :=
  Set.range (P.retainedCCZTreeWires (cczTreeRoot hDepth) member) ∪ Set.range P.targetUseFreshPlacement

/-- The complete native tree history can depend only on its retired
original rows. It ignores both its surviving magic output and all
future target auxiliary packets, including unchosen controlled members. -/
theorem residue_ignores_targetWires (member : CCZPublicMembers depth) (hDepth : 0 < depth)
    (ρ : QState ambient) (hρ : P.TreeResidueSupported member (cczTreeNodeOrder depth) ρ) :
    SupportedAwayFrom (P.treeTargetWires member hDepth) ρ := by
  intro x y h
  apply hρ
  intro node _ a q ha
  apply h
  intro he
  rcases he with he | he
  · obtain ⟨b,hb⟩ := he
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective b
    rw [P.retainedCCZTreeWires_at (cczTreeRoot hDepth) member r p] at hb
    have hh := congrArg Prod.fst (P.place.injective hb)
    change (cczTreeRoot hDepth).retainedPacket member r = a at hh
    exact (root_packet_not_retired member hDepth r node) (hh.symm ▸ ha)
  · obtain ⟨⟨p,b⟩,hEq⟩ := he
    exact P.targetUseFresh_not_tree p b ⟨(a,q),hEq.symm⟩

/-- Wires on which different original roster intervals are placed are
disjoint, regardless of their quantum state or report choices. -/
theorem treeResidue_preserves_outsideRoster (member : CCZPublicMembers depth)
    (ρ : QState ambient) (hρ : P.TreeResidueSupported member (cczTreeNodeOrder depth) ρ) (x y : Qubits ambient) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    (∀ a : PreparedRosterAddress v depth (cczGlobalJobs depth before after),
      before.length ≤ a.1.val → a.1.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length →
      x (global a) = y (global a)) →
    ρ x = ρ y := by
  intro global agree
  apply hρ
  intro node _ p q _
  exact agree (cczTreePreparedAddress v depth before after (p,q))
    (treePreparedAddress_between (before := before) (after := after) p q).1
    (treePreparedAddress_between (before := before) (after := after) p q).2

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreeTargetHandoff


set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The original Section 10 retained-root chart and the target's frozen
magic reference occupy the same literal physical wires. -/
theorem treeTargetWires_eq_frozen (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v) :
    P.treeTargetWires (cczStateMembers first state.verifierState) hDepth = targetFrozenCCZWires P hDepth first state := by
  unfold treeTargetWires targetFrozenCCZWires
  apply congrArg (· ∪ Set.range P.targetUseFreshPlacement)
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective q
    exact ⟨(r,finProdFinEquiv p),(P.retainedCCZTreeWires_at (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) r p).symm⟩
  · rintro ⟨⟨r,q⟩,rfl⟩
    obtain ⟨p,rfl⟩ := (finProdFinEquiv : Positions v ≃ Fin (3*7^v)).surjective q
    exact ⟨PreparationTreeKind.ccz.flattenedResource v (r,p),
      P.retainedCCZTreeWires_at (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) r p⟩

theorem residue_ignores_frozen (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (ρ : QState ambient)
    (hρ : P.TreeResidueSupported (cczStateMembers first state.verifierState) (cczTreeNodeOrder depth) ρ) :
    SupportedAwayFrom (targetFrozenCCZWires P hDepth first state) ρ := by
  rw [← P.treeTargetWires_eq_frozen hDepth first state]
  exact P.residue_ignores_targetWires (cczStateMembers first state.verifierState) hDepth ρ hρ

/-- If the literal decoder replay's final pads are the actual verifier
state at the root addresses, its authenticated physical survivor is the
magic factor expected by Section 11, without any physical state change. -/
theorem keptColumn_eq_targetMagic (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (R : HonestPlacedNodeReplay (v := v) (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) split tracks π)
    (hKeys : R.final ∘ firstCandidateAddress = state.live (targetCCZRootPlacement P hDepth first state)
      (targetCCZRootOrigin P hDepth first state hDigits)) (x : Qubits ambient) :
    P.honestNodeKeptColumn (cczTreeRoot hDepth) (cczStateMembers first state.verifierState) split tracks π R x =
      authenticatedMagicColumn π (state.live (targetCCZRootPlacement P hDepth first state)
        (targetCCZRootOrigin P hDepth first state hDigits)) (ambientPacketBasis (targetCCZRootPlacement P hDepth first state) x).1 := by
  unfold honestNodeKeptColumn
  rw [hKeys]
  apply congrArg (authenticatedMagicColumn π _)
  funext r p
  rw [ambientPacketBasis_used]
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


