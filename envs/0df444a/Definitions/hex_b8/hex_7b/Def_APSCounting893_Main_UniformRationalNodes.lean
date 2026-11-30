-- Prove2me | Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
-- name    : APSCounting893_Main_UniformRationalNodes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:02:06.716313+00:00
-- url     : https://prove2.me/theorems/b87b9e5d-b903-53c2-ab8c-e6b7e0ced348
-- title:
--   Uniform rational node data and parallel arithmetic layers
-- statement:
--   Nodes are addressed by finite binary words. A data family stores a signed numerator magnitude and a denominator for each node; its value is the corresponding rational quotient. The low sign bit is interpreted as a negative sign when it is one.
--
--   For node count $N(u)$, child addresses $\delta(u,i)$ and a node tag, one parallel layer updates a value family $V$ by negation, total reciprocal, an unbounded finite product or an unbounded finite sum:
--   $$-V(\delta(u,0)),\qquad V(\delta(u,0))^{-1},\qquad\prod_{i<N(u)}V(\delta(u,i)),\qquad\sum_{i<N(u)}V(\delta(u,i)).$$
--   Input and constant tags retain their value. Iterating the layer a fixed number $D$ of times defines a bounded-depth arithmetic evaluation. The layer number precedes all input words.
--
--   This interface supports the uniform simulation of constant-depth rational arithmetic by counting-hierarchy machines. Empty sums and products have their usual values, and the total rational inverse sends zero to zero.
--
--   **Formalization Note** The magnitude, sign and denominator have the fixed word prefixes 00, 010 and 011. Polynomial-time uniformity and exponential height bounds are hypotheses of the subsequent simulation theorems.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 and its proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Word-addressed rational arithmetic interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
set_option autoImplicit false
namespace APSCounting893.Main

/-- A node address followed by its magnitude, sign-parity or positive-denominator slot. -/
def rationalNodeMagnitude (u : Word) : Word := [false,false]++u
def rationalNodeSign (u : Word) : Word := [false,true,false]++u
def rationalNodeDenominator (u : Word) : Word := [false,true,true]++u

def rationalNodePayload (z : Word) : Word :=
  if z.tail.headD false then z.tail.tail.tail else z.tail.tail

/-- A possibly unreduced rational, with sign interpreted by its low bit. -/
noncomputable def rationalNodeValue (F : Word → ℕ) (u : Word) : ℚ :=
  (if (F (rationalNodeSign u)).testBit 0 then -(F (rationalNodeMagnitude u) : ℚ)
    else (F (rationalNodeMagnitude u) : ℚ))/(F (rationalNodeDenominator u) : ℚ)

def RationalNodeDenominatorsPositive (F : Word → ℕ) : Prop :=
  ∀ u,0<F (rationalNodeDenominator u)

/-- One parallel arithmetic layer: 1 negates, 2 inverts, 3 multiplies, 4 adds.
Other tags retain the previous value, including input and constant nodes. -/
noncomputable def rationalNodeLayer (V : Word → ℚ) (tag N : Word → ℕ)
    (child : Word × ℕ → Word) (u : Word) : ℚ :=
  if tag u=1 then -(V (child (u,0)))
  else if tag u=2 then (V (child (u,0)))⁻¹
  else if tag u=3 then ∏ i : Fin (N u),V (child (u,i.val))
  else if tag u=4 then ∑ i : Fin (N u),V (child (u,i.val))
  else V u

/-- A fixed number of parallel layers; the number of layers precedes all word inputs. -/
noncomputable def rationalNodeIterate (F : Word → ℕ) (tag N : Word → ℕ)
    (child : Word × ℕ → Word) : ℕ → Word → ℚ
  | 0 => rationalNodeValue F
  | d+1 => rationalNodeLayer (rationalNodeIterate F tag N child d) tag N child
end APSCounting893.Main


