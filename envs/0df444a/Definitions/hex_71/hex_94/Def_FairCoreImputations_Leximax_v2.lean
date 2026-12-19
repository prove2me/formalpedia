-- Prove2me | Definitions.hex_71.hex_94.Def_FairCoreImputations_Leximax_v2
-- name    : FairCoreImputations_Leximax_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:51:05.436889+00:00
-- url     : https://prove2.me/theorems/7194615b-519c-5f76-b05f-803c238543fc
-- title:
--   Algorithm 2 with a zero-profit rule: an Active vertex whose decreasing profit reaches 0 is frozen
-- statement:
--   The transition system `LeximaxStep_v2` for Algorithm 2 (leximax core imputation). Its steps are those of `Step_v2` with $d=$ `down` from `FairCoreImputations_Algorithm_v2`, together with one further rule.
--
--   * **Zero-profit rule** (`ZeroFloor`, `freezeAtFloor`). When an Active essential vertex $z$ whose profit is decreasing has profit $0$, the smallest sub-component containing the root component and the fundamental component of $z$ moves to Frozen, the remaining fundamental components of the component return to Bin, and Step 2(d) is applied. The clock stops at such a state. The rule fires only when no Bin component has $\max(C)=\Omega$.
--
--   Differences from the source:
--   - correction: Algorithm 2 (Section 9) has no step for a decreasing profit that reaches $0$ → the zero-profit rule above; reason: as printed, Algorithm 2 can output a vector with a negative entry. For $w(u_0v_0)=3$, $w(u_0v_1)=3$, $w(u_1v_1)=1$ and the start $(2,0;1,1)$ it halts at $(\tfrac32,-\tfrac12;\tfrac32,\tfrac32)$. The rule is the analogue of Step 2(c)(v), with the constraint $u_i\ge0$ in the role of the edge to a Frozen component. It is not in the paper.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Section 9, Algorithm 2, pp. 30-32 (PDF 31-33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2

namespace FairCoreImputations

/-!
# Algorithm 2 with a zero-profit rule

Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Section 9,
pp. 30–32 (PDF 31–33).

**Correction to the source.** Algorithm 2 is described as Algorithm 1 with the clock lowered and
the rotations reversed. Its events are Steps 2(a), 2(b) and 2(c); none of them reacts to a
decreasing profit that reaches `0`, and the dual constraints `u_i ≥ 0`, `v_j ≥ 0` are then
violated. Example: `w(u₀v₀) = 3`, `w(u₀v₁) = 3`, `w(u₁v₁) = 1`, started at the leximax core
imputation `(2, 0; 1, 1)`. Algorithm 2 as printed merges the two fundamental components through
the edge `u₀v₁`, lowers `u₀` and `u₁` together, and halts at `(3/2, -1/2; 3/2, 3/2)`.

This file adds one rule, which is not in the paper: when an `Active` essential vertex `z` whose
profit is decreasing has profit `0`, the smallest sub-component containing the root component
and the fundamental component of `z` moves to `Frozen`, and the remaining fundamental components
return to `Bin`. This is the analogue of Step 2(c)(v), with the constraint `profit z ≥ 0` in the
role of the edge to a `Frozen` component. The clock stops at such a state. Like Steps 2(b) and
2(c) in `Step_v2`, the rule fires only when no `Bin` component has its extreme value equal to the
clock. All other steps are those of `Step_v2 .down`.
-/

open Finset AssignmentGame.CoreLP

variable {U V : Type*} [Fintype U] [Fintype V]

/-- An `Active` essential vertex whose profit is decreasing has profit `≤ 0`. -/
def ZeroFloor (a : U → V → ℝ) (s : AlgState U V) (z : U ⊕ V) : Prop :=
  s.status z = .active ∧ IsEssential a z ∧ rate .down a s z < 0 ∧ profit s.pay z ≤ 0

/-- The zero-profit step for `z`, followed by Step 2(d). -/
noncomputable def freezeAtFloor (a : U → V → ℝ) (s : AlgState U V) (z : U ⊕ V) : AlgState U V :=
  let X := minSubtree a s.T (s.comp z) ((s.comp z ∩ s.root) ∪ h0Component a z)
  cleanup a (setStatus (setStatus s (s.comp z \ X) .bin) X .frozen)

/-- A step of Algorithm 2 with the zero-profit rule. -/
inductive LeximaxStep_v2 (a : U → V → ℝ) : AlgState U V → AlgState U V → Prop
  | alg (s s' : AlgState U V) (h : Step_v2 .down a (fun t => ∃ z, ZeroFloor a t z) s s') :
      LeximaxStep_v2 a s s'
  | floor (s : AlgState U V) (z : U ⊕ V) (hbin : ¬ BinReady .down a s) (hz : ZeroFloor a s z) :
      LeximaxStep_v2 a s (freezeAtFloor a s z)

end FairCoreImputations


