-- Prove2me | Definitions.hex_18.hex_16.Def_ProperEqExtensive_MLPaper
-- name    : ProperEqExtensive_MLPaper
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T23:35:16.250239+00:00
-- url     : https://prove2.me/theorems/181604c6-a19e-5b42-a73c-364e046d71f6
-- title:
--   Multilinear arithmetic circuits (constants counted as leaves)
-- statement:
--   Multilinear arithmetic circuits in the sense of Section 2.2 of the source, with constants counted as leaves.
--
--   Let $C$ be an arithmetic circuit given as a straight-line list of gates $g_0,g_1,\dots$, where each gate is an input variable $x_k$, a rational constant, or a binary operation applied to earlier gates. The **leaf set** $L(g_i)$ of gate $g_i$ is defined recursively:
--
--   1. $L(g_i)=\{x_k\}$ if $g_i$ is the input variable $x_k$;
--   2. $L(g_i)=\{c_i\}$ if $g_i$ is a rational constant, where $c_i$ is a fresh symbol for this occurrence of a constant;
--   3. $L(g_i)=L(g_a)\cup L(g_b)$ if $g_i$ applies an operation to $g_a$ and $g_b$.
--
--   The circuit is **multilinear** if every gate is an input, a rational constant, an addition or a multiplication, and the two operands $g_a,g_b$ of every multiplication gate satisfy
--
--   $$
--   L(g_a)\cap L(g_b)=\emptyset .
--   $$
--
--   This is the source's definition: "different inputs to any given multiplication gate must involve disjoint sets of inputs and rational constants". Counting constant occurrences as leaves is what rules out repeated squaring of a constant. The definition `IsMultilinear` used elsewhere in this mission tracks only the players whose inputs occur, so it does not rule this out.
--
--   **Formalization Note** Leaves are encoded as `ℕ ⊕ ℕ`: `inl k` is the input variable `k` and `inr i` is the constant gate at position `i`. `leafSupports` computes all leaf sets in one pass over the gate list, like `Circuit.supports`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8), definition of multilinear arithmetic circuits.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

noncomputable section

namespace ProperEqExtensive

open Classical

/-- The leaves a gate depends on, in the sense of §2.2 of the source: input variables `inl k`
and occurrences of rational constants `inr i` (the constant gate at position `i`). The gate at
position `i` is evaluated given the leaf sets `prev` of the earlier gates. -/
def Gate.leafSupp (prev : List (Finset (ℕ ⊕ ℕ))) (i : ℕ) : Gate → Finset (ℕ ⊕ ℕ)
  | .input k => {Sum.inl k}
  | .const _ => {Sum.inr i}
  | g => (g.args.map (fun a => prev.getD a ∅)).foldr (· ∪ ·) ∅

namespace Circuit

/-- The leaf sets (input variables and constant occurrences) of all gates. -/
def leafSupports (C : Circuit) : List (Finset (ℕ ⊕ ℕ)) :=
  C.gates.foldl (fun acc g => acc ++ [g.leafSupp acc acc.length]) []

/-- §2.2, as printed: a circuit is multilinear if it only uses inputs, rational constants, `+`
and `×`, and the two operands of every multiplication gate involve disjoint sets of inputs and
rational constants. -/
def IsMultilinearPaper (C : Circuit) : Prop :=
  ∀ i (h : i < C.gates.length),
    (∃ k, C.gates[i] = .input k) ∨ (∃ q, C.gates[i] = .const q) ∨ (∃ a b, C.gates[i] = .add a b) ∨
    ∃ a b, C.gates[i] = .mul a b ∧
      Disjoint (C.leafSupports.getD a ∅) (C.leafSupports.getD b ∅)

end Circuit

end ProperEqExtensive


