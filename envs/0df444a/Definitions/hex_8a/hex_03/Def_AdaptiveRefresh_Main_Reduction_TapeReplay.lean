-- Prove2me | Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay
-- name    : AdaptiveRefresh_Main_Reduction_TapeReplay
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:15:30.849821+00:00
-- url     : https://prove2.me/theorems/8a03030b-8d7f-5100-84ff-4d1bd534af17
-- title:
--   Replay tapes and recorded update prefixes for online sparsification
-- statement:
--   A replay tape extends the draws recorded in an execution history. The definitions also count completed yields and encode yield and update pairs in that history.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

def replayTape (hist : History) : ℕ → ℝ := fun i => hist.2.2[i]?.getD 0

private def replayHit (isMatch : History → ℕ → Prop) (h : History) (k : ℕ) : Prop :=
  isMatch h k ∨ k = 0 ∧ ¬ ∃ j, isMatch h j

private theorem replayHit_exists (isMatch : History → ℕ → Prop) (h : History) :
    ∃ k, replayHit isMatch h k := by
  by_cases hit : ∃ j, isMatch h j
  · obtain ⟨j, hj⟩ := hit
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr ⟨rfl, hit⟩⟩

noncomputable def replayIndex (isMatch : History → ℕ → Prop) (h : History) : ℕ := by
  classical
  exact Nat.find (replayHit_exists isMatch h)

def countRecordedYields : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] | _+1, [_] => 0
  | fuel+1, _ :: len :: fields =>
    match fields.drop (3*len) with
    | 0 :: _ :: _ :: _ :: rest => 1 + countRecordedYields fuel rest
    | 1 :: _ :: rest => 1 + countRecordedYields fuel rest
    | _ => 1

def childYieldCount (h : History) : ℕ := countRecordedYields h.1.length h.1

private def frameFields (work : ℕ) (G : Graph) : List ℕ :=
  work :: G.length :: G.flatMap (fun e => [e.id, e.u, e.v])

inductive RecordedUpdatePrefix : ℕ → List ℕ → Prop
  | empty : RecordedUpdatePrefix 0 []
  | insert (work : ℕ) (G : Graph) (id u v : ℕ) {k : ℕ} {tail : List ℕ} :
      RecordedUpdatePrefix k tail →
      RecordedUpdatePrefix (k+1) (frameFields work G ++ [0,id,u,v] ++ tail)
  | delete (work : ℕ) (G : Graph) (id : ℕ) {k : ℕ} {tail : List ℕ} :
      RecordedUpdatePrefix k tail →
      RecordedUpdatePrefix (k+1) (frameFields work G ++ [1,id] ++ tail)

def preYieldHistory (s : InteractionState) : History :=
  let out := readOutput s.machine
  (s.history.1 ++ [s.work+1,out.length] ++ out.flatMap (fun e => [e.id,e.u,e.v]),
    s.history.2.1 ++ out.map Edge.weight, s.history.2.2)

end AdaptiveRefresh.Main.Reduction


