-- Prove2me | Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL
-- name    : NetworkEquilibriumCLS_LinearNash_NetEOL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:30:21.16805+00:00
-- url     : https://prove2.me/theorems/a0b778b4-9323-5d14-81b2-5ae79139b15b
-- title:
--   Penalty and Lagrangian quadratics of a linear network congestion game
-- statement:
--   Objects for the PPAD-membership argument for exact equilibria of linear network congestion games.
--
--   1. **Approximate quadratic KKT search.** An instance is an explicit quadratic $p(z)=\tfrac12 z^\top Qz+c^\top z$ on $[0,1]^m$ together with a rational tolerance $\varepsilon>0$, encoded as `encQuadratic p ++ encRat ε`. An answer is an encoded rational $\varepsilon$-KKT point of $p$ (Definition 2.1 of the mission paper).
--   2. **Incidence data.** For a network $G$, $A_{v,e}=[\mathrm{tail}(e)=v]-[\mathrm{head}(e)=v]$ and $b_{i,v}=[s_i=v]-[t_i=v]$. A vector $x_i\in\mathbb R^{E}$ is a unit $s_i$–$t_i$ flow iff $Ax_i=b_i$.
--   3. **Rosenthal's potential** in flow variables $x_{ie}\in[0,1]$:
--   $$\Phi(x)=\sum_e\alpha_e\Big(\sum_i x_{ie}+\sum_{i<j}x_{ie}x_{je}\Big),\qquad \frac{\partial\Phi}{\partial x_{ie}}=\alpha_e\Big(1+\sum_{j\ne i}x_{je}\Big).$$
--   4. **Penalty quadratic** $p_M(x)=\Phi(x)+\tfrac M2\sum_i\|Ax_i-b_i\|^2$ on $[0,1]^{n\times E}$.
--   5. **Box Lagrangian** $q_B(x,\tilde\pi)=\Phi(x)+\sum_{i,v}\pi_{iv}(Ax_i-b_i)_v$ with $\pi=B(2\tilde\pi-1)$ and $\tilde\pi\in[0,1]^{n\times V}$ (constant term dropped).
--   6. **Constants.** $c_{\max}=n\sum_e\alpha_e$, $\pi_{\max}=V(c_{\max}+1)$, $B=4\pi_{\max}+4$, the tolerance $\varepsilon_q$ is the rounding threshold of FGHS25 Lemma A.1 for $q_B$, and $M=4B\pi_{\max}/\varepsilon_q+1$. The produced instance is $(p_M,\varepsilon_q/2)$.
--   7. **Lagrangian point and snapping.** From $z$, set $\tilde\pi_{iv}=\tfrac12+M(Az_i-b_i)_v/(2B)$ and keep the flows. Then round every coordinate to the nearest point of $\tfrac1S\mathbb Z$, where $S=\lceil 2R/\varepsilon_q\rceil+1$ and $R$ is one plus the sum of the absolute values of the entries of the matrix of $q_B$.
--
--   **Formalization Note** Coordinates are indexed through `finProdFinEquiv` (player-major) and `finSumFinEquiv` (flows first, then multipliers).
-- source:
--   Membership of linear network congestion games in PPAD, cited in §5 (Proof of Theorem 5.1: 'Membership in CLS is known from existing results [Daskalakis–Papadimitriou 2011; Filos-Ratsikas–Hansen–Høgh–Hollender 2024]') of the mission paper; exact rounding after Etessami–Yannakakis 2010 as in FGHS25 Lemma A.1

import Mathlib
import Definitions.hex_1f.hex_52.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

namespace NetworkEquilibriumCLS.LinearNash.NetEOL

open Finset

/-- Approximate box-KKT search for an explicit quadratic and an explicit rational tolerance
`ε > 0`: the instance is `encQuadratic p ++ encRat ε`, an answer is an encoded rational
`ε`-KKT point of `p` on `[0,1]^m`. -/
def approxQuadSearch : SearchProblem where
  valid x := ∃ m, ∃ p : Quadratic m, ∃ ε : ℚ, 0 < ε ∧ x = encQuadratic p ++ encRat ε
  answer x y := ∃ m, ∃ p : Quadratic m, ∃ ε : ℚ, 0 < ε ∧
    x = encQuadratic p ++ encRat ε ∧ approxAnswers p ε y

/-- Node-arc incidence: `+1` at the tail of `e`, `-1` at its head. -/
def inc (G : Network) (v : Fin G.vertices) (e : Fin G.edges) : ℚ :=
  (if G.tail e = v then 1 else 0) - (if G.head e = v then 1 else 0)

/-- Supply vector of player `i`: `+1` at its source, `-1` at its sink. -/
def dem (G : Network) (i : Fin G.players) (v : Fin G.vertices) : ℚ :=
  (if G.source i = v then 1 else 0) - (if G.sink i = v then 1 else 0)

/-- Flow coordinate of player `i` on edge `e`. -/
def xIdx (G : Network) (i : Fin G.players) (e : Fin G.edges) : Fin (G.players * G.edges) :=
  finProdFinEquiv (i, e)

/-- Multiplier coordinate of player `i` at vertex `v` (after the flow block). -/
def pIdx (G : Network) (i : Fin G.players) (v : Fin G.vertices) :
    Fin (G.players * G.edges + G.players * G.vertices) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (i, v)))

/-- Flow coordinate inside the Lagrangian vector. -/
def lxIdx (G : Network) (i : Fin G.players) (e : Fin G.edges) :
    Fin (G.players * G.edges + G.players * G.vertices) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (i, e)))

/-- Interaction part of Rosenthal's potential `Φ(x) = Σ_e α_e (Σ_i x_ie + Σ_{i<j} x_ie x_je)`. -/
def phiQ (G : Network) (a b : Fin G.players × Fin G.edges) : ℚ :=
  if a.2 = b.2 ∧ a.1 ≠ b.1 then G.alpha a.2 else 0

theorem phiQ_symm (G : Network) (a b : Fin G.players × Fin G.edges) : phiQ G a b = phiQ G b a := by
  unfold phiQ
  by_cases h1 : a.2 = b.2
  · by_cases h2 : a.1 = b.1
    · rw [if_neg (fun h => h.2 h2), if_neg (fun h => h.2 h2.symm)]
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1.symm, Ne.symm h2⟩, h1]
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1.symm)]

/-- Penalised potential `Φ(x) + (M/2) Σ_i ‖A x_i - b_i‖²` on `[0,1]^{players × edges}`. -/
def penaltyQuad (G : Network) (M : ℚ) : Quadratic (G.players * G.edges) where
  Q a b := phiQ G (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) +
    (if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
      M * ∑ v, inc G v (finProdFinEquiv.symm a).2 * inc G v (finProdFinEquiv.symm b).2 else 0)
  c a := G.alpha (finProdFinEquiv.symm a).2 -
    M * ∑ v, inc G v (finProdFinEquiv.symm a).2 * dem G (finProdFinEquiv.symm a).1 v
  symmetric := by
    intro a b
    congr 1
    · exact phiQ_symm G _ _
    · by_cases h2 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · rw [if_pos h2, if_pos h2.symm]
        congr 1
        exact Finset.sum_congr rfl (fun v _ => mul_comm _ _)
      · rw [if_neg h2, if_neg (Ne.symm h2)]

/-- Matrix of the Lagrangian on `Sum` coordinates (flows `inl`, multipliers `inr`). -/
def lagQS (G : Network) (B : ℚ) :
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) →
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) → ℚ
  | Sum.inl a, Sum.inl b => phiQ G a b
  | Sum.inl a, Sum.inr p => if a.1 = p.1 then 2 * B * inc G p.2 a.2 else 0
  | Sum.inr p, Sum.inl a => if a.1 = p.1 then 2 * B * inc G p.2 a.2 else 0
  | Sum.inr _, Sum.inr _ => 0

/-- Linear part of the Lagrangian on `Sum` coordinates. -/
def lagCS (G : Network) (B : ℚ) :
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) → ℚ
  | Sum.inl a => G.alpha a.2 - B * ∑ v, inc G v a.2
  | Sum.inr p => -(2 * B * dem G p.1 p.2)

/-- Coordinates of the Lagrangian vector as a `Sum`. -/
def lagCoord (G : Network) (k : Fin (G.players * G.edges + G.players * G.vertices)) :
    (Fin G.players × Fin G.edges) ⊕ (Fin G.players × Fin G.vertices) :=
  Sum.map finProdFinEquiv.symm finProdFinEquiv.symm (finSumFinEquiv.symm k)

/-- Box Lagrangian `Φ(x) + Σ_{i,v} π_{iv} (A x_i - b_i)_v` with `π = B (2 π̃ - 1)`, a quadratic
on `[0,1]^{players × edges} × [0,1]^{players × vertices}` (constant term dropped). -/
def lagQuad (G : Network) (B : ℚ) : Quadratic (G.players * G.edges + G.players * G.vertices) where
  Q a b := lagQS G B (lagCoord G a) (lagCoord G b)
  c a := lagCS G B (lagCoord G a)
  symmetric := by
    intro a b
    rcases lagCoord G a with x | p <;> rcases lagCoord G b with y | q
    · exact phiQ_symm G x y
    · rfl
    · rfl
    · rfl

/-- `Σ_e α_e` times the number of players: bounds every marginal edge cost `α_e (1 + Σ_{j≠i} x_je)`. -/
def cMax (G : Network) : ℚ := G.players * ∑ e, G.alpha e

/-- A priori bound on the multipliers `π = M (A x - b)` at approximate KKT points. -/
def piMax (G : Network) : ℚ := G.vertices * (cMax G + 1)

/-- Box half-width for the multipliers. -/
def bQ (G : Network) : ℚ := 4 * piMax G + 4

/-- Tolerance: the rounding threshold of the Lagrangian instance. -/
def epsQ (G : Network) : ℚ := KKTRound.roundEps (encQuadratic (lagQuad G (bQ G)))

/-- Penalty weight. -/
def mPen (G : Network) : ℚ := 4 * bQ G * piMax G / epsQ G + 1

/-- The approximate-quadratic instance produced from a network: the penalised potential with
tolerance `epsQ / 2`. -/
def penInst (G : Network) : List Bool :=
  encQuadratic (penaltyQuad G (mPen G)) ++ encRat (epsQ G / 2)

/-- From a penalty point `z`, the Lagrangian point: flows unchanged, multipliers
`π̃ = 1/2 + M (A z_i - b_i)_v / (2B)`. -/
def lagPoint (G : Network) (z : Fin (G.players * G.edges) → ℚ) :
    Fin (G.players * G.edges + G.players * G.vertices) → ℚ := fun k =>
  match lagCoord G k with
  | Sum.inl a => z (finProdFinEquiv a)
  | Sum.inr p => 1 / 2 + mPen G *
      (∑ e, inc G p.2 e * z (xIdx G p.1 e) - dem G p.1 p.2) / (2 * bQ G)

/-- Sum of the absolute values of all matrix entries of the Lagrangian, plus one. -/
def rSum (G : Network) : ℚ := ∑ a, ∑ b, |(lagQuad G (bQ G)).Q a b| + 1

/-- Grid denominator for snapping. -/
def snapS (G : Network) : ℕ := ⌈2 * rSum G / epsQ G⌉₊ + 1

/-- Round to the nearest point of the grid `(1/S) ℤ`. -/
def snap (S : ℕ) (r : ℚ) : ℚ := (⌊r * S + 1 / 2⌋ : ℚ) / S

/-- The snapped Lagrangian point. -/
def lagSnap (G : Network) (z : Fin (G.players * G.edges) → ℚ) :
    Fin (G.players * G.edges + G.players * G.vertices) → ℚ :=
  fun k => snap (snapS G) (lagPoint G z k)

end NetworkEquilibriumCLS.LinearNash.NetEOL


