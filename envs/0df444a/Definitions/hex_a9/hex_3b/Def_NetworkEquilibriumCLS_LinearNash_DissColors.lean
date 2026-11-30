-- Prove2me | Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
-- name    : NetworkEquilibriumCLS_LinearNash_DissColors
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:33:43.622883+00:00
-- url     : https://prove2.me/theorems/a93bf04f-a0a8-44c2-b7c0-c6d1c3a23e44
-- title:
--   Colour notation for the Local Max-Cut network $G_C$
-- statement:
--   Colour bookkeeping for the network $G_C$ (`dissNet D`) of the proof of Theorem 4.4.2 in Tscheuschner's dissertation. Let $D$ be a NOR circuit with $n$ inputs, $m$ output bits and $N$ gates, and let $c:\mathbb N\to\{\text{false},\text{true}\}$ be a colouring of the vertices of $G_C$, where vertex $0$ is the constant $T$ (colour $1$, black) and vertex $1$ the constant $F$. For a vertex $v$ write $\mathrm{col}(v)=1$ iff $c(v)=c(T)$ (`BNet.blk c v`).
--
--   1. `inX D c κ` is the input vector $x^\kappa=(\mathrm{col}(x^\kappa_1),\dots,\mathrm{col}(x^\kappa_n))$ of copy $\kappa\in\{0,1\}$.
--   2. `lamX D c κ` is the vector $\lambda^\kappa=(\mathrm{col}(\lambda^\kappa_1),\dots,\mathrm{col}(\lambda^\kappa_n))$ of the Type 7 nodes $\lambda^\kappa_k$.
--   3. `unnat9 D c κ` is the condition under which the component of Type 9 biases the nodes $y^\kappa_j,z^\kappa_j$ to their unnatural values ($y=0$, $z=1$):
--   $$\kappa=0:\ C(x^0)<C(x^1)\ \wedge\ w(x^1)=\lambda^0\ \wedge\ \lambda^0\ne x^0,\qquad \kappa=1:\ C(x^0)\ge C(x^1)\ \wedge\ w(x^0)=\lambda^1\ \wedge\ \lambda^1\ne x^1,$$
--   where $C(x)$ is the value computed by $D$ (`NorCkt.value`) and $w(x)$ its better-neighbour output (`NorCkt.nb1`).
--   4. `refBlk D c κ r` is the colour of the node representing wire $r$ of $D$ in copy $\kappa$: the gate node $g^\kappa_r$ if $r\le N$, the input node $x^\kappa_{r-N}$ otherwise.
--   5. `gateOK D c κ i` says that gate $g^\kappa_i$ is **correct**: $\mathrm{col}(g^\kappa_i)=\neg(\mathrm{col}(I_1(g^\kappa_i))\vee\mathrm{col}(I_2(g^\kappa_i)))$.
--   6. `rawCol c b` is the raw colour of black ($b=$ true, the colour $c(T)$) or white ($c(F)$).
--
--   These abbreviations state the lemmas 4.4.3–4.4.25 of the dissertation and the bias specifications of the components of Types 8–15 as statements about colours.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: notation col(·), correct gates (p.106), Type 9 bias condition (p.104)

import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet

namespace NetworkEquilibriumCLS.LinearNash.Diss

open NetworkEquilibriumCLS.LinearNash

def inX (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) : List Bool :=
  (List.range D.n).map fun t => BNet.blk c (vx D κ (t + 1))

def lamX (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) : List Bool :=
  (List.range D.n).map fun t => BNet.blk c (v7 D κ (t + 1) 4)

def unnat9 (D : NorCkt) (c : ℕ → Bool) (κ : ℕ) : Bool :=
  if κ = 0 then
    decide (D.value (inX D c 0) < D.value (inX D c 1)) && D.nb1 (inX D c 1) == lamX D c 0 &&
      lamX D c 0 != inX D c 0
  else
    decide (D.value (inX D c 1) ≤ D.value (inX D c 0)) && D.nb1 (inX D c 0) == lamX D c 1 &&
      lamX D c 1 != inX D c 1

def refBlk (D : NorCkt) (c : ℕ → Bool) (κ r : ℕ) : Bool := BNet.blk c (vref D κ r)

def gateOK (D : NorCkt) (c : ℕ → Bool) (κ i : ℕ) : Prop :=
  BNet.blk c (vg D κ i 0) = !(refBlk D c κ (D.inp i).1 || refBlk D c κ (D.inp i).2)

def rawCol (c : ℕ → Bool) (b : Bool) : Bool := if b then c 0 else c 1

end NetworkEquilibriumCLS.LinearNash.Diss


