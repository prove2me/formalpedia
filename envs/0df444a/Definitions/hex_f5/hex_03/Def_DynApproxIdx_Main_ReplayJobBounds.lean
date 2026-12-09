-- Prove2me | Definitions.hex_f5.hex_03.Def_DynApproxIdx_Main_ReplayJobBounds
-- name    : DynApproxIdx_Main_ReplayJobBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T12:48:26.317468+00:00
-- url     : https://prove2.me/theorems/f5032bb2-605e-5c69-ad82-66e65f8a0acd
-- title:
--   Initialization, edit-step and live-memory budgets for a simulated index
-- statement:
--   For a fixed instance, word width and coin tape, let $I,U,S$ be bounds on its initialization steps, steps for each insertion or deletion, and nonzero memory cells throughout each operation. Query work can be supplied separately for the live instance and the current operation. These budgets express the costs seen by a word-RAM interpreter of the FIFO schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Time and success probability, lines 2286–2303, and the stepwise space bound in §3.2.

import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

namespace DynApproxIdx.Main

/-- Per-instance resource bounds for a physical simulator. Initialization and edits
have different budgets. External queries have a separate, operation-dependent charge. -/
def ReplayJobBounds (R : DynBrooks.Program) {w : ℕ} (η : ℕ → BitVec w) (k s : ℕ) (τ : List Op)
    (initial edit cells : ℝ) : Prop :=
  LeReal (opTime R η [k,s] (τ.map Op.words) 0) initial ∧
  (∀ i o, τ[i]? = some o → keepsOp false o = true →
    LeReal (opTime R η [k,s] (τ.map Op.words) (i+1)) edit) ∧
  ∀ i ≤ τ.length, ∀ c, opStart R η [k,s] (τ.map Op.words) i = some c →
    ∀ a : ℕ, (a : ℕ∞) ≤ DynBrooks.time R η c →
      LeReal (usedCells (DynBrooks.run R η c a)) cells

end DynApproxIdx.Main


