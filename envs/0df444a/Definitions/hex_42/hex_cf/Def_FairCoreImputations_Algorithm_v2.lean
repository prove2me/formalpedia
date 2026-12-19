-- Prove2me | Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2
-- name    : FairCoreImputations_Algorithm_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:17:56.285278+00:00
-- url     : https://prove2.me/theorems/42cfdf5f-c639-5b78-9c94-dd11303e9518
-- title:
--   Algorithms 1 and 2 as transition systems, second version: legitimate edges are about to go under-tight; Step 2(a) before Steps 2(b), 2(c)
-- statement:
--   A second version of the transition system for Algorithm 1 ($d=$ `up`) and Algorithm 2 ($d=$ `down`). States, $\min(C)$/$\max(C)$ (Definitions 18, 23), the repair rates (Definition 19), the clock advance, the updates of Steps 2(a)–(d) with Min-Sub1/2/3, the initial states and epochs are those of `FairCoreImputations_Algorithm`; only the following change.
--
--   * **Legitimate edge** (`IsLegitimate_v2`). A tight subpar edge $(i,j)\notin T$ with $i$ in an Active component $C$ and $j$ in another component $C'$ is *legitimate* if $i$ lies on the side of $C$ whose profits decrease (Definition 20) and, **when $C'$ is Active, $j$ lies on the side of $C'$ whose profits decrease**, i.e. $C$ and $C'$ have min (max for Algorithm 2) on opposite sides. This is the edge that is "just about to go under-tight" (Section 7.2); for two Active components the paper states that "it must be the case that $C$ and $C'$ have min on opposite sides" (Section 7.3, item 1).
--   * **Order of events** (`Step_v2`). Step 2(a) is carried out first: Steps 2(b) and 2(c) fire only when no Bin component has $\min(C)=\Omega$ ($\max(C)=\Omega$ for Algorithm 2). Steps 2(b) and 2(c), and simultaneous legitimate edges (Remark 1), may fire in any order. The clock moves, by the gap to the next event, only when no event is enabled.
--   * `LeximinStep_v2` is a step of Algorithm 1.
--
--   **Formalization Note.** In the first version (`IsLegitimate`, `Step`, `LeximinStep`) only the condition at $i$ was required and all events could fire in any order. Both admitted runs that the paper's algorithm does not make. (1) A tight subpar edge between two Active components rotated the same way keeps constant slack, is never about to go under-tight, but counted as legitimate, and Step 2(c)(iv) stopped both components: for $w(u_0v_0)=w(u_0v_1)=w(u_1v_0)=4$ and the start $(u_0,u_1;v_0,v_1)=(4,4;0,0)$ the run "activate $\{u_0,v_1\}$, activate $\{u_1,v_0\}$, process $u_0v_0$" halted at $(4,4;0,0)$ instead of the leximin imputation $(2,2;2,2)$. (2) If Step 2(c)(iii) absorbs a Bin component $C'$ with $\min(C')=\Omega$ attained on the same side as the root's minimum, the clause "if $C_0$ has min on both sides, $S$ will include both types of descendents" of Min-Sub1 (Section 7.4) later declares $C'$ fully repaired although it can still be repaired; the proof of Lemma 9 moves such a component to Active first ("At each time $\Omega$, each fundamental component $C\in$ Bin satisfying $\min(C)=\Omega$ is moved from Bin to Active"). An Active component with min on both sides is waiting for Step 2(b); an edge into it becomes legitimate after Step 2(b) has moved its endpoint to Fully-Repaired or Bin. The statements of the mission that still refer to `Step`/`LeximinStep`/`LeximaxStep` use the first version.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Definition 20 (p. 18), Algorithm 1 Step 2 (p. 20), Section 7.2 (p. 21), Section 7.3 and Remark 1 (p. 22), Section 7.4 (p. 23), Remark 2 (pp. 24-25), proofs of Lemmas 9 and 10 (pp. 27-28)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm

namespace FairCoreImputations

/-!
# Algorithms 1 and 2 as transition systems, second version: legitimate edges and event order

Vazirani, *Fair Core Imputations for the Assignment Game*, arXiv:2402.11437v6: Definition 20
(p. 18, PDF 19), Section 7.2 (p. 21, PDF 22), Section 7.3 item 1 and Remark 1 (p. 22, PDF 23),
Step 2 of Algorithm 1 (p. 20, PDF 21), Remark 2 (pp. 24–25, PDF 25–26), the proofs of Lemmas 9
and 10 (pp. 27–28, PDF 28–29).

**Formalization Note.** This file replaces `IsLegitimate`, `AnyEvent`, `Step` and `LeximinStep`
of `Def_FairCoreImputations_Algorithm`; everything else (states, Definitions 18–19 and 23, the
repair rates, `advanceBy`, the updates `activateComp`, `finishRepaired`, `processEdge` with
Min-Sub1/2/3 and the Step 2(d) cleanup, `IsInitial`, `Halted`, epochs) is reused unchanged. Two
points of the first version admitted runs that the paper's algorithm does not make.

* **Legitimate edges** (`IsLegitimate_v2`). Definition 20 is the rule by which an edge "is
  declared legitimate when it is just about to go under-tight" (Section 7.2), and for an edge
  between two `Active` components the paper states that "it must be the case that `C` and `C'`
  have min on opposite sides" (Section 7.3 item 1; likewise the proof of Lemma 10: "it must be
  the case that `D'` is being rotated anti-clockwise"). The first version required only the
  condition of Definition 20 at the endpoint `z ∈ C`. It therefore also accepted a tight subpar
  edge between two `Active` components that are rotated the same way: there one endpoint loses
  what the other gains, the edge stays exactly tight and is never about to go under-tight, and
  Step 2(c)(iv) then stopped two components that still had to be repaired. `IsLegitimate_v2` adds
  the condition at the other endpoint: if `z'` lies in an `Active` component `C'`, then `z'` is on
  the side of `C'` whose profits decrease, i.e. `C` and `C'` have min (max for Algorithm 2) on
  opposite sides. For `C'` in `Bin`, `Frozen` or `Fully-Repaired` nothing changes. An `Active`
  component that has min on both sides is waiting for Step 2(b); an edge into it becomes
  legitimate once Step 2(b) has moved its endpoint to `Fully-Repaired` or `Bin`.
* **Order of simultaneous events** (`Step_v2`). Remark 1 allows an arbitrary order for edges
  that become legitimate simultaneously. The first version extended this freedom to all events
  of Step 2. Here Step 2(a) comes first, as in the pseudocode and in the proof of Lemma 9 ("At
  each time `Ω`, each fundamental component `C ∈ Bin` satisfying `min(C) = Ω` is moved from `Bin`
  to `Active`"; see also Remark 2): Steps 2(b) and 2(c) fire only when no `Bin` component has
  `min(C) = Ω`. Steps 2(b) and 2(c), and several legitimate edges, may still fire in any order.
  Without this, Step 2(c)(iii) could absorb a `Bin` component `C'` with `min(C') = Ω` on the same
  side as the root's minimum, and the "both types" clause of Min-Sub1 (Section 7.4) would later
  declare `C'` fully repaired although it can still be repaired.
* The clock may move (`advance`) only when no event of the new kind is enabled; a tight edge that
  is not legitimate does not block it.
-/

open Finset AssignmentGame.CoreLP

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Definition 20 as used by the algorithm (Sections 7.2 and 7.3): the edge `e` with endpoints
`z` (in an `Active` component `C`) and `z'` (in another component `C'`) is a legitimate tight
edge, i.e. it is tight and about to go under-tight. `z` is on the side of `C` whose profits
decrease, and if `C'` is `Active` then `z'` is on the side of `C'` whose profits decrease
(`C` and `C'` have min, resp. max, on opposite sides). -/
def IsLegitimate_v2 (d : Dir) (a : U → V → ℝ) (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) :
    Prop :=
  IsLegitimate d a s e z z' ∧
    (s.status z' = .active →
      ∃ σ, ExtremeOnlyOn d a s.pay (s.comp z') σ ∧ sideOf z' = decreasingSide d σ)

/-- Some event of Step 2(a)–(c) is enabled. -/
def AnyEvent_v2 (d : Dir) (a : U → V → ℝ) (s : AlgState U V) : Prop :=
  BinReady d a s ∨ SomeFullyRepaired d a s ∨ ∃ e z z', IsLegitimate_v2 d a s e z z'

/-- One step of Algorithm 1 (`d = up`) or 2 (`d = down`). Step 2(a) has priority: Steps 2(b)
and 2(c) fire only when no `Bin` component has its extreme value equal to the clock. `stop` is
an extra condition at which the clock must stop (used by the min-spread algorithm; `False` for
Algorithm 1). -/
inductive Step_v2 (d : Dir) (a : U → V → ℝ) (stop : AlgState U V → Prop) :
    AlgState U V → AlgState U V → Prop
  | activate (s : AlgState U V) (x : U ⊕ V) (hx : s.status x = .bin)
      (hm : IsExtremeValue d a s.pay (s.comp x) s.clock) :
      Step_v2 d a stop s (activateComp s x)
  | repaired (s : AlgState U V) (x : U ⊕ V) (hbin : ¬ BinReady d a s)
      (hx : s.status x = .active) (hf : IsFullyRepaired d a s.pay (s.comp x)) :
      Step_v2 d a stop s (finishRepaired d a s x)
  | legitimate (s : AlgState U V) (e : U × V) (z z' : U ⊕ V) (hbin : ¬ BinReady d a s)
      (h : IsLegitimate_v2 d a s e z z') :
      Step_v2 d a stop s (processEdge a s e z z')
  | advance (s : AlgState U V) (δ : ℝ) (hrun : Running s) (hno : ¬ AnyEvent_v2 d a s)
      (hstop : ¬ stop s) (hδ : 0 < δ)
      (hmid : ∀ δ' ∈ Set.Ioo 0 δ,
        ¬ AnyEvent_v2 d a (advanceBy d a s δ') ∧ ¬ stop (advanceBy d a s δ'))
      (hend : AnyEvent_v2 d a (advanceBy d a s δ) ∨ stop (advanceBy d a s δ)) :
      Step_v2 d a stop s (advanceBy d a s δ)

/-- A step of Algorithm 1. -/
def LeximinStep_v2 (a : U → V → ℝ) : AlgState U V → AlgState U V → Prop :=
  Step_v2 .up a (fun _ => False)

end FairCoreImputations


