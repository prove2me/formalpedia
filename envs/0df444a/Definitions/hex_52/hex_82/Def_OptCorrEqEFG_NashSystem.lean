-- Prove2me | Definitions.hex_52.hex_82.Def_OptCorrEqEFG_NashSystem
-- name    : OptCorrEqEFG_NashSystem
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:12.019258+00:00
-- url     : https://prove2.me/theorems/5282087d-0729-5644-a7df-f478cf0e7422
-- title:
--   Best-response inequalities for the Nash threshold problem
-- statement:
--   For each player $i$ and leaf $v$, let $p_i(v)$ be the product of the chance and opponent factors along the path to $v$. Given a behavioral profile, introduce a payoff variable for each player and continuation values for personal histories and information sets. A history value is the sum of terminal utilities weighted by $p_i(v)$ and the values at the next information sets. The value at an information set bounds the value for every action from it. The value at the empty personal history is bounded by the player's actual expected payoff. The system includes the behavioral simplex constraints and the lower bound on the weighted sum of payoffs.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Appendix H.1, p. 51, equations (34)–(40).

import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral

set_option autoImplicit false
namespace OptCorrEqEFG.EFG
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

/-- Chance and the other players' factors in the reach probability (Appendix H.1). -/
noncomputable def opponentsReach (τ : G.BProf) (i : Fin G.n) (v : V) : ℝ :=
  ((G.path v).map (fun e => match G.kind e.1,e.2 with
    | .player j _,.inr _ => if j=i then 1 else G.edgeWeight τ e
    | _,_ => G.edgeWeight τ e)).prod

/-- Equations (34)–(40) of Cheval et al., Appendix H.1, p. 51. History variables
are read only at prefixes of personal histories of leaves. -/
def NashSystem (ω : Fin G.n → ℚ) (lam : ℚ) : Prop :=
  ∃ (τ : G.BProf) (u : Fin G.n → ℝ)
    (d : Fin G.n → List (ℕ × ℕ) → ℝ) (b : (i : Fin G.n) → Fin (G.numInfo i) → ℝ),
    G.IsBehavioral τ ∧
    (∀ i, u i = G.bexpPay τ i) ∧
    (∀ i h, (∃ v ∈ G.leaves, h <+: G.hist i v) →
      d i h = (∑ v ∈ G.leaves, ind (G.hist i v = h) * (G.util v i * G.opponentsReach τ i v)) +
        ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) * b i J) ∧
    (∀ i (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)),
      d i (G.infoHist i J.val ++ [(J.val,a.val)]) ≤ b i J) ∧
    (∀ i, d i [] ≤ u i) ∧ (lam : ℝ) ≤ ∑ i, (ω i : ℝ) * u i
end OptCorrEqEFG.EFG


