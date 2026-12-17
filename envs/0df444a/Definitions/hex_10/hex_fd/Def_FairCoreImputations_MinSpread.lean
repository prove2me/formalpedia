-- Prove2me | Definitions.hex_10.hex_fd.Def_FairCoreImputations_MinSpread
-- name    : FairCoreImputations_MinSpread
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:47:21.531687+00:00
-- url     : https://prove2.me/theorems/10fdd33a-7998-52bd-9361-62addfb30349
-- title:
--   The two-phase min-spread algorithm of Section 10 as a transition system
-- statement:
--   States carry a phase: `one`, `two α` or `done`.
--
--   * **Phase 1**: steps of Algorithm 1 from an initial state; the step that ends the first epoch (Definition 22) hands the current imputation $(u,v)$ and the clock value $\alpha$ to Phase 2. If Algorithm 1 halts without ending an epoch (no fundamental component; the core is then a single point) Phase 1 ends there.
--   * **Phase 2**: Algorithm 2 initialized from $(u,v)$ (clock = maximum essential profit), with the clock stopping whenever an Active component is about to push an essential profit below $\alpha$.
--     * **Case 1**: with no event pending, an Active essential vertex whose profit decreases has profit $\le\alpha$ — halt with the current imputation.
--     * **Case 2**: the step ending the first epoch of Algorithm 2 — halt with the resulting imputation.
--     * If Algorithm 2 halts before either case, halt.
--   * The output is the payoff vector of a `done` state.
--
--   **Formalization Note** The two boundary conventions (Phase 1 without an epoch; Algorithm 2 halting first) are not discussed in the paper and are chosen so that every run has an output.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Section 10 and Definition 24, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm

namespace FairCoreImputations

/-!
# The min-spread algorithm (Section 10)

Vazirani, *Fair Core Imputations for the Assignment Game*, arXiv:2402.11437v6, Section 10,
p. 32, PDF 33.

**Formalization Note.**
* Phase 1 runs Algorithm 1 (`LeximinStep`) until the end of its first epoch (Definition 22: the
  first step moving a component to `Frozen ∪ Fully-Repaired`); the clock then reads `α` and the
  current imputation `(u, v)` is handed to Phase 2 together with that clock value. If Algorithm 1
  halts without ending an epoch (no fundamental component, so the core is a single point) Phase 1
  ends there (boundary convention; the paper does not treat this case).
* Phase 2 runs Algorithm 2 initialized (Step 1, with `Ω` = the maximum essential profit) from
  `(u, v)`, with the clock stopping when an `Active` component is about to push the profit of an
  essential vertex below `α` (`FloorHit`). It halts in Case 1 when, with no event pending (the
  moment the clock would move), an `Active` vertex whose profit is decreasing has profit `≤ α`;
  in Case 2 with the step that ends the first epoch of Algorithm 2; and if Algorithm 2 halts
  before either (boundary convention).
* The output is the payoff vector of the `done` state.
-/

open Finset AssignmentGame.CoreLP

/-- The phase of the min-spread algorithm; `two α` carries the clock value `α` that ended
Phase 1. -/
inductive MSPhase
  | one
  | two (α : ℝ)
  | done

/-- A state of the min-spread algorithm. -/
structure MSState (U V : Type*) where
  phase : MSPhase
  state : AlgState U V

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Case 1 of Phase 2: an essential vertex of an `Active` component whose profit is decreasing
has profit at most `α`. -/
def FloorHit (a : U → V → ℝ) (α : ℝ) (s : AlgState U V) : Prop :=
  ∃ x, s.status x = .active ∧ IsEssential a x ∧ rate .down a s x < 0 ∧ profit s.pay x ≤ α

/-- One step of the min-spread algorithm. -/
inductive MinSpreadStep (a : U → V → ℝ) : MSState U V → MSState U V → Prop
  | phase1 (s s' : AlgState U V) (h : LeximinStep a s s') (hne : ¬ EndsEpoch s s') :
      MinSpreadStep a ⟨.one, s⟩ ⟨.one, s'⟩
  | phase1End (s s' t : AlgState U V) (h : LeximinStep a s s') (he : EndsEpoch s s')
      (ht : IsInitial .down a t) (hp : t.pay = s'.pay) :
      MinSpreadStep a ⟨.one, s⟩ ⟨.two s'.clock, t⟩
  | phase1Halt (s t : AlgState U V) (hs : Halted s) (ht : IsInitial .down a t)
      (hp : t.pay = s.pay) :
      MinSpreadStep a ⟨.one, s⟩ ⟨.two s.clock, t⟩
  | phase2 (α : ℝ) (s s' : AlgState U V) (h : Step .down a (FloorHit a α) s s')
      (hne : ¬ EndsEpoch s s') :
      MinSpreadStep a ⟨.two α, s⟩ ⟨.two α, s'⟩
  | case2 (α : ℝ) (s s' : AlgState U V) (h : Step .down a (FloorHit a α) s s')
      (he : EndsEpoch s s') :
      MinSpreadStep a ⟨.two α, s⟩ ⟨.done, s'⟩
  | case1 (α : ℝ) (s : AlgState U V) (hno : ¬ AnyEvent .down a s) (hf : FloorHit a α s) :
      MinSpreadStep a ⟨.two α, s⟩ ⟨.done, s⟩
  | halt2 (α : ℝ) (s : AlgState U V) (hs : Halted s) :
      MinSpreadStep a ⟨.two α, s⟩ ⟨.done, s⟩

/-- The initial states of the min-spread algorithm: Phase 1 at an initial state of Algorithm 1. -/
def IsMSInitial (a : U → V → ℝ) (σ : MSState U V) : Prop :=
  σ.phase = .one ∧ IsInitial .up a σ.state

/-- The state has halted with an output. -/
def MSState.IsDone (σ : MSState U V) : Prop :=
  match σ.phase with
  | .done => True
  | _ => False

end FairCoreImputations


