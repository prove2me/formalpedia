-- Prove2me | Definitions.hex_bd.hex_e6.Def_ProperEqExtensive_FXGadget
-- name    : ProperEqExtensive_FXGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T02:03:43.856491+00:00
-- url     : https://prove2.me/theorems/bde6005a-de67-5caa-8ec1-3ae9ce990580
-- title:
--   Repeated-squaring tremble gadget for FIXP$_a$ circuits
-- statement:
--   This defines the repeated-squaring gadget used in the FIXP$_a$ reduction of Theorem 5.7(1), and the circuit obtained by appending it to a given circuit.
--
--   Let $F$ be an arithmetic circuit with $L$ gates, and let $m\in\mathbb N$.
--
--   1. The **squaring gadget** $\mathrm{sq}(L,m)$ is the list of $m+1$ gates
--   $$
--   g_L=\tfrac12,\qquad g_{L+j+1}=g_{L+j}\cdot g_{L+j}\quad(0\le j<m),
--   $$
--   placed at positions $L,\dots,L+m$. Gate $L+j$ therefore evaluates to $(1/2)^{2^j}$. The last gate evaluates to $(1/2)^{2^m}$: a doubly exponentially small number computed with only $m+1$ gates, as Section 2.2 of the source allows for FIXP$_a$ circuits.
--   2. The **augmented circuit** $\mathrm{fx}(F,m)$ has the same inputs as $F$ and gate list $F$'s gates followed by $\mathrm{sq}(L,m)$. Its outputs are gate $L+m$, followed by $F$'s outputs.
--
--   In the reduction, $F$ is the circuit of Lemma 5.4, whose input $0$ is the tremble parameter $\epsilon$. Every fixed point of $\mathrm{fx}(F,m)$ has coordinate $0$ equal to $(1/2)^{2^m}$, so $F$ is evaluated with that tremble.
-- source:
--   arXiv:2602.10096v1, Section 2.2 (repeated squaring in FIXP_a circuits, PDF p. 8) and proof of Theorem 5.7(1) (PDF p. 18)

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.FX

/-- Repeated-squaring gadget placed after `L` existing gates: a constant gate `1/2` (index `L`)
followed by `m` gates squaring the previous one (index `L + j + 1` computes `(1/2)^(2^(j+1))`). -/
def sqGadget (L m : ℕ) : List Gate :=
  Gate.const (1 / 2) :: (List.range m).map (fun j => Gate.mul (L + j) (L + j))

/-- The circuit `F` with the squaring gadget appended and its last gate (value `(1/2)^(2^m)`)
added as output `0`; the outputs of `F` become outputs `1, 2, …`. -/
def fxC (F : Circuit) (m : ℕ) : Circuit :=
  ⟨F.nIn, F.gates ++ sqGadget F.gates.length m, (F.gates.length + m) :: F.outs⟩

end ProperEqExtensive.FX


