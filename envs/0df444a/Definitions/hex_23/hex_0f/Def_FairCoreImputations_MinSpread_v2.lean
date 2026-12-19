-- Prove2me | Definitions.hex_23.hex_0f.Def_FairCoreImputations_MinSpread_v2
-- name    : FairCoreImputations_MinSpread_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:23:10.496952+00:00
-- url     : https://prove2.me/theorems/230f217f-a15d-5015-97c3-b991490aff66
-- title:
--   The two-phase min-spread algorithm of Section 10, second version: the threshold α is the max-min profit of Definition 24
-- statement:
--   A second version of the transition system for the min-spread algorithm. Phases, states, the floor condition (`FloorHit`), initial and final states are those of `FairCoreImputations_MinSpread`.
--
--   * **Definition 24** (`IsMaxMinProfit`): $\alpha$ is the max-min profit, $\alpha=\max_{p\in\mathrm{core}}\ \min_{q\in U_e\cup V_e}p(q)$, the minimum taken over the essential agents (the agents over which the spread of Definition 12 is defined).
--   * **Phase 1**: steps of Algorithm 1 (`LeximinStep_v2`) from an initial state; the step that ends the first epoch (Definition 22) hands the current imputation $(u,v)$ to Phase 2, together with $\alpha$. If Algorithm 1 has halted without an epoch end (no fundamental component) Phase 1 ends there.
--   * **Phase 2**: Algorithm 2 (`Step_v2` with the clock lowered) initialized from $(u,v)$, the clock stopping whenever an Active component is about to push an essential profit below $\alpha$. **Case 1**: with no event pending, an Active essential vertex whose profit is decreasing has profit at most $\alpha$: halt. **Case 2**: the step that ends the first epoch of Algorithm 2: halt. The run also ends if Algorithm 2 halts.
--
--   **Formalization Note.** The first version (`MinSpreadStep`) took the threshold of Case 1 to be the clock value at the end of Phase 1, following the remark "At this stage, the clock $\Omega=\alpha$" of Section 10. That value is larger than the $\alpha$ of Definition 24 when a unique imputation component, which is Frozen from the start and never meets the clock, contains an essential agent whose fixed profit is below the clock value at which the first epoch ends; Case 1 then halted too early. Example: $w(u_0v_0)=w(u_0v_1)=1$, $w(u_1v_2)=10$, $w(u_1v_3)=8$, $w(u_2v_2)=6$, $w(u_2v_3)=4$; every core imputation pays $u_0$ exactly $1$, so $\alpha=1$, while from the core imputation with $u_1=6$ the first epoch ends at $\Omega=2$. Here $\alpha$ is Definition 24's value, and Algorithms 1 and 2 are the second versions of `FairCoreImputations_Algorithm_v2`.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Definition 24 and Section 10, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2
import Definitions.hex_10.hex_fd.Def_FairCoreImputations_MinSpread

namespace FairCoreImputations

/-!
# The min-spread algorithm (Section 10), second version: `α` as in Definition 24

Vazirani, *Fair Core Imputations for the Assignment Game*, arXiv:2402.11437v6, Definition 24 and
Section 10, p. 32 (PDF 33).

**Formalization Note.** This file replaces `MinSpreadStep` of `Def_FairCoreImputations_MinSpread`;
the phases `MSPhase`, the states `MSState`, `FloorHit`, `IsMSInitial` and `MSState.IsDone` are
reused unchanged. There are two changes.

* **The threshold `α`.** Definition 24 defines `α` as the max-min profit of a vertex in a core
  imputation, and Case 1 of Phase 2 halts when an `Active` component attempts to decrease the
  profit of a vertex below `α`. `IsMaxMinProfit a α` is that definition, with the minimum taken
  over the essential agents, the agents over which the spread is defined (Definition 12). The
  first version handed over the clock value at the end of Phase 1 instead, following the remark
  "At this stage, the clock `Ω = α`". The two differ when a unique imputation component, which
  sits in `Frozen` and never meets the clock, contains an essential agent whose fixed profit is
  smaller than the clock value at which the first epoch ends; Case 1 then halted too early.
* **The underlying algorithms.** Phase 1 runs `LeximinStep_v2` and Phase 2 runs
  `Step_v2 .down`, i.e. Algorithms 1 and 2 with the legitimate-edge condition and the event order
  of `Def_FairCoreImputations_Algorithm_v2`.

Everything else is as in the first version: Phase 1 ends with the step that ends the first epoch
of Algorithm 1 (or at once if Algorithm 1 has halted: no fundamental component); Phase 2 starts
Algorithm 2 from the Phase 1 imputation, the clock stops when an `Active` vertex with decreasing
profit reaches `α` (`FloorHit`), Case 1 halts there once no event is pending, Case 2 halts with
the step that ends the first epoch of Algorithm 2, and the run also ends if Algorithm 2 halts.
-/

open Finset AssignmentGame.CoreLP

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Definition 24: `α` is the max-min profit, the largest value of the minimum profit of an
essential agent over all core imputations. -/
def IsMaxMinProfit (a : U → V → ℝ) (α : ℝ) : Prop :=
  IsGreatest {m | ∃ p ∈ core a, IsExtremeValue .up a p Set.univ m} α

/-- One step of the min-spread algorithm. -/
inductive MinSpreadStep_v2 (a : U → V → ℝ) : MSState U V → MSState U V → Prop
  | phase1 (s s' : AlgState U V) (h : LeximinStep_v2 a s s') (hne : ¬ EndsEpoch s s') :
      MinSpreadStep_v2 a ⟨.one, s⟩ ⟨.one, s'⟩
  | phase1End (s s' t : AlgState U V) (α : ℝ) (h : LeximinStep_v2 a s s') (he : EndsEpoch s s')
      (hα : IsMaxMinProfit a α) (ht : IsInitial .down a t) (hp : t.pay = s'.pay) :
      MinSpreadStep_v2 a ⟨.one, s⟩ ⟨.two α, t⟩
  | phase1Halt (s t : AlgState U V) (α : ℝ) (hs : Halted s) (hα : IsMaxMinProfit a α)
      (ht : IsInitial .down a t) (hp : t.pay = s.pay) :
      MinSpreadStep_v2 a ⟨.one, s⟩ ⟨.two α, t⟩
  | phase2 (α : ℝ) (s s' : AlgState U V) (h : Step_v2 .down a (FloorHit a α) s s')
      (hne : ¬ EndsEpoch s s') :
      MinSpreadStep_v2 a ⟨.two α, s⟩ ⟨.two α, s'⟩
  | case2 (α : ℝ) (s s' : AlgState U V) (h : Step_v2 .down a (FloorHit a α) s s')
      (he : EndsEpoch s s') :
      MinSpreadStep_v2 a ⟨.two α, s⟩ ⟨.done, s'⟩
  | case1 (α : ℝ) (s : AlgState U V) (hno : ¬ AnyEvent_v2 .down a s) (hf : FloorHit a α s) :
      MinSpreadStep_v2 a ⟨.two α, s⟩ ⟨.done, s⟩
  | halt2 (α : ℝ) (s : AlgState U V) (hs : Halted s) :
      MinSpreadStep_v2 a ⟨.two α, s⟩ ⟨.done, s⟩

end FairCoreImputations


