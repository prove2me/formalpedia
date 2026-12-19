-- Prove2me | Definitions.hex_9d.hex_08.Def_CVQC_CCZ_f2bdc1e53f
-- name    : CVQC_CCZ_f2bdc1e53f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:04:56.465881+00:00
-- url     : https://prove2.me/theorems/9d08b5f1-3820-5d46-b131-2a3c0d853d34
-- title:
--   CCZ Prepared Node Clock
-- statement:
--   - **CCZ Prepared Node Clock.** A CCZ node uses the layout reconstructed from the original Four columns. Its local command and state update are the literal verifier operations at the node's global padded report index.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZPreparedNodeClock](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPreparedNodeClock.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPreparedNodeClock.lean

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

import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_a5.hex_7e.Def_CVQC_TargetCircuit_2b92a64753



set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding

/-- A CCZ node uses the layout reconstructed from the original Four
columns. Its local command and state update are the literal verifier
operations at the node's global padded report index. -/
theorem literalPreparedNodeRound {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds)
    (raw : Str) (s : NativeCCZKeyState v) :
    let p := R.rootAt j
    let P := B.originalCCZBlock (hJobs.symm.trans p.jobsEq)
    let i : Fin R.nodes := finProdFinEquiv (j,cczTreeNodeOrdinal node)
    let r : Fin R.horizon := finProdFinEquiv (i,k)
    ∀ (digits : ∀ d ∈ P.keys, d.length ≤ 2),
      R.advance split tracks r.val raw s = P.roundAdvance split tracks node (j.val*cczDistillationNodes depth)
        R.π R.orders digits k raw s ∧
      ∀ gates reports, let member : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
        R.command split tracks r.val gates reports r.isLt s = evalProgram ambient gates reports
          (P.roundEval split tracks node member k) (P.roundEval_wires split tracks node member k).le := by
  intro p P i r digits
  let clock := (j.val*cczDistillationNodes depth+(cczTreeNodeOrdinal node).val)*cczDistillationNodeRounds+k.val
  have hClock : r.val = clock := by
    change k.val+cczDistillationNodeRounds*((cczTreeNodeOrdinal node).val+cczDistillationNodes depth*j.val) = _
    unfold clock
    ac_rfl
  obtain ⟨h,ha,hn,hk⟩ := R.literalNodeSlot j node k
  have hAddress : cczDistillationRoundAddress depth r.val = (j.val,(cczTreeNodeOrdinal node).val,k.val) := hClock.symm ▸ ha
  have hNode : R.nodeAt r.val r.isLt = node := by simpa only [hClock] using hn
  have hRound : R.localRound r.val r.isLt = k := by simpa only [hClock] using hk
  have hPos : p.before.length = (cczRootJobIndices R.jobs)[(cczDistillationRoundAddress depth r.val).1]'(R.address_bounds r.val r.isLt).1 := by
    have h := congrArg (fun a : ℕ × ℕ × ℕ => a.1) hAddress
    have he : (cczRootJobIndices R.jobs)[(cczDistillationRoundAddress depth r.val).1]? = some p.before.length := by
      rw [h,List.getElem?_eq_getElem j.isLt,p.prefixLength]
      rfl
    exact (Option.some.inj ((List.getElem?_eq_getElem (R.address_bounds r.val r.isLt).1).symm.trans he)).symm
  have hBank : P.roster = R.roster := (B.originalCCZBlock_roster (hJobs.symm.trans p.jobsEq)).trans hRoster
  obtain ⟨hAdvance,hCommand⟩ := R.literalRootSlot split tracks r.val r.isLt raw s P p.jobsEq hBank digits hPos
  have hFirst : (cczDistillationRoundAddress depth r.val).1 = j.val := congrArg Prod.fst hAddress
  rw [hNode,hRound,hFirst] at hAdvance hCommand
  exact ⟨hAdvance,hCommand⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


