-- Prove2me | Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
-- name    : BN_Basic_Graph
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:53:37.640204+00:00
-- url     : https://prove2.me/theorems/694af52b-81a8-5c8c-9dd1-a5ce995ee66d
-- title:
--   Graph
-- statement:
--   Definitions and structural lemmas for Graph, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
set_option autoImplicit true
namespace BN
variable {V : Type*}
noncomputable def turanFactor (G : SimpleGraph V) : ℝ :=
  1 - 1 / (G.cliqueNum : ℝ)
namespace SimpleGraph
variable [Finite V]
end SimpleGraph
end BN


