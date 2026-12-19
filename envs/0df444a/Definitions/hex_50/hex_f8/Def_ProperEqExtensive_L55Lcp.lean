-- Prove2me | Definitions.hex_50.hex_f8.Def_ProperEqExtensive_L55Lcp
-- name    : ProperEqExtensive_L55Lcp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:25.033379+00:00
-- url     : https://prove2.me/theorems/50f8f9ea-c3fb-5aae-9bf2-52de5682b1d8
-- title:
--   LCP gate constraints (Lemma 5.5)
-- statement:
--   The LCP constraints of the gates of an arithmetic circuit, as in the proof of Lemma 5.5.
--
--   Let $C$ be an arithmetic circuit with gates $g_0,\dots,g_{L-1}$, let $\tilde x$ be the input assignment, and let $y$ assign a real value $y[i]$ to every gate $i$. The constraint of gate $i$ is:
--   1. $y[i]=\tilde x[k]$ for an input gate reading input $k$, and $y[i]=q$ for a constant gate with value $q$;
--   2. $y[i]=y[a]+y[b]$, $y[i]=y[a]-y[b]$, $y[i]=y[a]\,y[b]$ for the gates $+,-,\times$ with arguments $a,b$;
--   3. for a max gate $i=\max\{a,b\}$, the complementarity system
--   $$y[i]\ge y[a],\qquad y[i]\ge y[b],\qquad (y[i]-y[a])\,(y[i]-y[b])=0;$$
--   4. for a min gate, symmetrically $y[i]\le y[a]$, $y[i]\le y[b]$, $(y[a]-y[i])(y[b]-y[i])=0$.
--
--   $\mathrm{LcpClauses}(C,\tilde x,y)$ states that every gate constraint holds. For a piecewise linear circuit (multiplication only by constants), all constraints are linear equalities or complementarity conditions, which is how Lemma 5.5 turns fixed points of such a circuit into solutions of a linear complementarity problem.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.5, p. 14 (PDF p. 16): max gate a = max{b,c} iff a>=b, a>=c, (a-b)(a-c)=0.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

noncomputable section

namespace ProperEqExtensive

/-- Lemma 5.5 (proof), p. 14 (PDF 16): the LCP constraint of a single gate `i` for an assignment
`y` of real values to the gates, with input assignment `inp`. Inputs, constants, `+`, `−`, `×` are
equality constraints; a max gate `a = max{b, c}` is the complementarity system
`a ≥ b, a ≥ c, (a − b)(a − c) = 0` (and symmetrically for min). -/
def Gate.lcpClause (inp y : ℕ → ℝ) (i : ℕ) : Gate → Prop
  | .input k => y i = inp k
  | .const q => y i = q
  | .add a b => y i = y a + y b
  | .sub a b => y i = y a - y b
  | .mul a b => y i = y a * y b
  | .max a b => y a ≤ y i ∧ y b ≤ y i ∧ (y i - y a) * (y i - y b) = 0
  | .min a b => y i ≤ y a ∧ y i ≤ y b ∧ (y a - y i) * (y b - y i) = 0

/-- All LCP gate constraints of a circuit hold for the gate assignment `y`. -/
def Circuit.LcpClauses (C : Circuit) (inp y : ℕ → ℝ) : Prop :=
  ∀ i (h : i < C.gates.length), (C.gates[i]).lcpClause inp y i

end ProperEqExtensive


