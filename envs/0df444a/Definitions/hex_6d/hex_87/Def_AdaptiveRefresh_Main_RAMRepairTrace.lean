-- Prove2me | Definitions.hex_6d.hex_87.Def_AdaptiveRefresh_Main_RAMRepairTrace
-- name    : AdaptiveRefresh_Main_RAMRepairTrace
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T22:18:47.124675+00:00
-- url     : https://prove2.me/theorems/6d879b3f-6ae7-54f0-a9df-5559847c57af
-- title:
--   Draw traces and rank-tree updates during a repair
-- statement:
--   These predicates specify the geometric collector's registers and memory, the clocks of random draws, and the affected rank-tree ancestors.

import Definitions.hex_76.hex_ec.Def_AdaptiveRefresh_Main_RAMRunInvariants

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Values preserved by all three loops. -/
structure GapInputs (s : ArithmeticState) (length base : ℕ) (q u : ℝ) : Prop where
  length_reg : s.nr 40 = length
  base_reg : s.nr 41 = base
  q_reg : s.rr 40 = q
  u_reg : s.rr 41 = u
  zero_reg : s.nr 43 = 0
  one_reg : s.nr 44 = 1
  running : s.halted = false

/-- The caller's registers and the memory below the sampler's table base. -/
structure GapFrame (base : ℕ) (after before : ArithmeticState) : Prop where
  natural_reg : ∀ r ≥ 48, after.nr r = before.nr r
  real_reg : ∀ r ≥ 45, after.rr r = before.rr r
  natural_mem : ∀ a < base, after.nm a = before.nm a
  real_mem : ∀ a < base, after.rm a = before.rm a

/-- Reference memory update for the consecutive selected indices. -/
def writeSelectedPositions (mem : ℕ → ℕ) (position : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | i :: rest => writeSelectedPositions (Function.update mem position i) (position+1) rest

structure GapCollectorInput (s : InteractionState) (q : ℝ) (base position offset length : ℕ) : Prop where
  pc : s.machine.pc = 32
  length_reg : s.machine.nr 40 = length
  base_reg : s.machine.nr 41 = base
  position_reg : s.machine.nr 51 = position
  offset_reg : s.machine.nr 52 = offset
  q_reg : s.machine.rr 40 = q
  running : s.machine.halted = false
  pending : s.done = false

/-- The guarded collector draws once for each positive remaining block. -/
inductive GapDrawAt (q : ℝ) (ω : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | first {draw len} (h : 0 < len) : GapDrawAt q ω draw len draw len
  | later {draw len j rem} (hit : geometricGap q (ω draw) len < len)
      (tail : GapDrawAt q ω (draw+1) (len-geometricGap q (ω draw) len-1) j rem) :
      GapDrawAt q ω draw len j rem

def GapDrawTrace (step : InteractionState → InteractionState) (s : InteractionState)
    (steps : ℕ) (q : ℝ) (ω : ℕ → ℝ) (draw len : ℕ) : Prop :=
  ∀ j rem, GapDrawAt q ω draw len j rem → ∃ t < steps,
    let v := step^[t] s
    v.machine.pc = 33 ∧ v.machine.nr 40 = rem ∧ v.history.2.2.length = j ∧
    v.done = false ∧ v.machine.halted = false

def DrawTick (step : InteractionState → InteractionState) (s : InteractionState) (k draw pc : ℕ)
    (test : InteractionState → Prop) : Prop :=
  ∃ i < k, let z := step^[i] s
           z.done = false ∧ z.machine.halted = false ∧ z.machine.pc = pc ∧
             z.history.2.2.length = draw ∧ test z

structure RepairDrawTrace (step : InteractionState → InteractionState) (s : InteractionState)
    (k draw : ℕ) (q : ℝ) (ω : ℕ → ℝ) (len : ℕ) : Prop where
  counter : DrawTick step s k draw 582 (fun _ => True)
  gaps : ∀ j rem, GapDrawAt q ω (draw+1) len j rem →
    DrawTick step s k j 717 (fun z => z.machine.nr 40 = rem)

noncomputable def addAlongRankPath (mem : ℕ → ℝ) (base : ℕ) (delta : ℝ) :
    List ℕ → ℕ → ℝ
  | [] => mem
  | node :: rest => addAlongRankPath (Function.update mem (base + node) (mem (base + node) + delta))
      base delta rest

/-- The finite chain from the selected leaf through its root, using zero only
as the terminating parent pointer. -/
def RankParentChain (parents : ℕ → ℕ) (base : ℕ) : ℕ → List ℕ → Prop
  | node, [] => node = 0
  | node, x :: rest => node = x ∧ 0 < x ∧ RankParentChain parents base (parents (base+x)) rest

/-- The addresses visited by a deletion are exactly the subtrees containing
the deleted leaf. This predicate is local to the incident-edge tree. -/
def MarksActiveAncestors (alive : ℕ → Bool) (leaf : ℕ) (path : List ℕ) :
    ℕ → ℕ → Prop
  | 0,node => (node ∈ path ↔ leaf ∈ activeTreeLeaves alive 0 node)
  | d+1,node => (node ∈ path ↔ leaf ∈ activeTreeLeaves alive (d+1) node) ∧
      MarksActiveAncestors alive leaf path d (2*node) ∧
      MarksActiveAncestors alive leaf path d (2*node+1)

end AdaptiveRefresh.Main.RAMImplementation


