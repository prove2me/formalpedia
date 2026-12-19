-- Prove2me | Definitions.hex_5f.hex_24.Def_CVQC_CCZ_6a92a83097
-- name    : CVQC_CCZ_6a92a83097
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:38:00.39447+00:00
-- url     : https://prove2.me/theorems/5f247fbe-eaf7-50f3-bf1c-c4bb7535effc
-- title:
--   CCZ Original Control Projection Replay
-- statement:
--   - **CCZ Original Control Projection Replay.** Each original feedback round commutes with forgetting decoded controls of earlier nodes while preserving their entire physical placement.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalControlProjectionReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlProjectionReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlProjectionReplay.lean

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

import Definitions.hex_a9.hex_ec.Def_CVQC_CCZ_52b73d0701
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878



set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript

variable {v depth ambient : ℕ}

theorem NativeCCZKeyState.forgetPrivateBefore_members (cells : ℕ) (s : NativeCCZKeyState v) (first : ℕ) :
    cczStateMembers (depth := depth) first (s.forgetPrivateBefore cells).verifierState =
      cczStateMembers first s.verifierState :=
  funext fun n => funext fun i => funext fun g => s.forgetPrivateBefore_member cells (first+(cczTreeNodeOrdinal n).val) i g

namespace CCZGlobalPreparationLayout

/-- Each original feedback round commutes with forgetting decoded
controls of earlier nodes while preserving their entire physical placement. -/
theorem roundAdvance_forgetPrivateBefore {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first cells : ℕ) (π : Equiv.Perm (Positions v)) (order : List Bool)
    (digits : ∀ w ∈ P.keys,w.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v)
    (hCells : cells ≤ 42*(first+(cczTreeNodeOrdinal node).val)) :
    (P.roundAdvance split tracks node first π order digits k raw s).map (NativeCCZKeyState.forgetPrivateBefore cells) =
      P.roundAdvance split tracks node first π order digits k raw (s.forgetPrivateBefore cells) := by
  have hCell (i : Fin 14) (g : Fin 3) : cells ≤ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g :=
    hCells.trans (Nat.le_add_right ..)
  have hStatic {reads writes : ℕ} {roster : List Str} (A : NativeCCZPlacedUse v reads writes ambient roster)
      (key : Option (RegisterKeys v writes)) :
      (A.applyPatch s key).map (NativeCCZKeyState.forgetPrivateBefore cells) = A.applyPatch (s.forgetPrivateBefore cells) key := by
    cases key <;> rfl
  unfold roundAdvance
  dsimp only
  rw [s.forgetPrivateBefore_members cells first]
  cases he : cczDistillationRoundAt k with
  | use i stage =>
    dsimp only
    rw [s.forgetPrivateBefore_private cells _ i (cczUseControlGroup stage) (hCell i _)]
    exact nativeCCZUseAdvance_forgetPrivateBefore split tracks π s raw _ _ _ cells (hCell i _) stage _
  | outerEncoder | syndrome | outerDecoder | decoderH => exact hStatic _ _

end CCZGlobalPreparationLayout

namespace NativeCCZRun

private abbrev Rounds := cczDistillationNodeRounds

theorem originalClock_nodeRank (R : NativeCCZRun v depth ambient) (k : ℕ) (hk : k < R.horizon) :
    (cczDistillationRoundAddress depth k).1 * cczDistillationNodes depth + (cczTreeNodeOrdinal (R.nodeAt k hk)).val = k/Rounds := by
  rw [R.nodeAt_ordinal]
  unfold cczDistillationRoundAddress
  rw [Nat.mul_comm _ (cczDistillationNodes depth),Nat.add_comm]
  exact Nat.mod_add_div ..

theorem advance_forgetPrivateBefore (R : NativeCCZRun v depth ambient) (past k : ℕ)
    (hPast : past*Rounds ≤ k) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Str) (s : NativeCCZKeyState v) :
    (R.advance split tracks k raw s).map (NativeCCZKeyState.forgetPrivateBefore (42*past)) =
      R.advance split tracks k raw (s.forgetPrivateBefore (42*past)) := by
  unfold advance
  split
  · rename_i hk
    apply CCZGlobalPreparationLayout.roundAdvance_forgetPrivateBefore
    rw [R.originalClock_nodeRank k hk]
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by decide : 0 < Rounds)).2 hPast)
  · rfl

theorem command_forgetPrivateBefore (R : NativeCCZRun v depth ambient) (cells : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k gates reports : ℕ)
    (h : k < R.horizon) (s : NativeCCZKeyState v) :
    R.command split tracks k gates reports h (s.forgetPrivateBefore cells) = R.command split tracks k gates reports h s := by
  let addr := cczDistillationRoundAddress depth k
  let root := R.rootAt ⟨addr.1,(R.address_bounds k h).1⟩
  let node := R.nodeAt k h
  let localRound := R.localRound k h
  let first := addr.1 * cczDistillationNodes depth
  let send (member : CCZPublicMembers depth) :=
    NativeProgramEncoding.evalProgram ambient gates reports (root.layout.roundEval split tracks node member localRound)
      (root.layout.roundEval_wires split tracks node member localRound).le
  exact congrArg send (s.forgetPrivateBefore_members cells first)

end NativeCCZRun
end QSampVerif.TriorthogonalCCZ


