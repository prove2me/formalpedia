-- Prove2me | Definitions.hex_14.hex_d0.Def_DenserPlanarSC_Faithfulness_TimingModel
-- name    : DenserPlanarSC_Faithfulness_TimingModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:14:20.212694+00:00
-- url     : https://prove2.me/theorems/14d0250a-7627-56c9-b79d-91df4d0e50d0
-- title:
--   Timing model for the scheduling clause of Theorem 3 — load spacing, injection before the subtree's loads, update latency
-- statement:
--   Times are real numbers. For the skew tree over $n$ selection bits:
--
--   - **Loads** $L(q)$: in decreasing order, consecutive loads at least $d_{LS}$ apart: $L(q+1)+d_{LS}\le L(q)$ whenever $q+1<2^n$.
--   - **Injections** $I(p)$: the AND gate of $p<2^n$ precedes the load of every node of $\mathrm{sub}(p)$: $I(p)\le L(d)$ for $d\in\mathrm{sub}(p)$.
--   - **Update latency**: event $p$'s classical update starts when its outcomes are available, $d_{\rm reaction}$ after the injection, runs at $\tau$ time units per unit of controller work $W(p)$, and is not backlogged; it completes at a time $F(p)\le I(p)+d_{\rm reaction}+\tau\,W(p)$, for every event $p$.
--
--   The first two are the schedule hypotheses of clause 3 of the published Theorem 3; the third makes the controller's own time explicit.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Theorem 3 clause 3, p. 40; proof of Theorem 3 (Reaction depth), p. 76; Remark 1, p. 77

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM
import Definitions.hex_c3.hex_f3.Def_DenserPlanarSC_Faithfulness_CtrlRun

set_option autoImplicit false

noncomputable section

/-!
# Timing model for the scheduling clause of Theorem 3

arXiv:2605.30455v1, Theorem 3 clause 3 (p. 40: "Provided the lattice surgery duration satisfies
dLS ≥ dreaction, the classical computation is never on the critical path"), the reaction-depth part
of its proof (p. 76) and Remark 1 (p. 77).

Times are real numbers. For the skew tree over `n` selection bits:
* `L q` is the load time of entry `q`; loads are in decreasing order, consecutive loads at least
  `d_LS` apart: `L (q+1) + d_LS ≤ L q` whenever `q + 1 < 2^n` (`LoadsSpaced`);
* `I p` is the injection (AND gate) time of node `p`; it precedes the load of every node of
  `sub(p)`: `I p ≤ L d` for `p < 2^n`, `d ∈ sub(p)` (`InjectedBeforeSubtree`). These two are the
  hypotheses of clause 3 of the published `DenserPlanarSC.theorem_3`.
* `F p` is the completion time of event `p`'s classical update. The update starts when `p`'s outcomes
  are available, `d_reaction` after the injection, runs at `τ` time units per unit of controller
  work `W p`, and is never backlogged: `F p ≤ I p + d_reaction + τ · W p` for every event `p`
  (`UpdateLatency`).
-/

namespace DenserPlanarSC.Faithfulness

open DenserPlanarSC

/-- Loads in decreasing order, consecutive loads at least `dLS` apart. -/
def LoadsSpaced (n : ℕ) (dLS : ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ q, q + 1 < 2 ^ n → L (q + 1) + dLS ≤ L q

/-- The injection of every node `p < 2^n` precedes the load of every node of `sub(p)`. -/
def InjectedBeforeSubtree (n : ℕ) (I L : ℕ → ℝ) : Prop :=
  ∀ p < 2 ^ n, ∀ d ∈ subNodes n p, I p ≤ L d

/-- Event `p`'s update completes by `I p + dReact + τ · W p`: it starts when the outcomes arrive
(`dReact` after injection), runs at `τ` per unit of work, and is not backlogged. -/
def UpdateLatency (n : ℕ) (dReact τ : ℝ) (W : ℕ → ℕ) (I F : ℕ → ℝ) : Prop :=
  ∀ p ∈ events n, F p ≤ I p + dReact + τ * (W p : ℝ)

end DenserPlanarSC.Faithfulness


