-- Prove2me | Definitions.hex_c3.hex_0d.Def_BN_Definition
-- name    : BN_Definition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:53:47.311316+00:00
-- url     : https://prove2.me/theorems/c30de70f-9510-5822-b822-201ba1d37698
-- title:
--   Definition
-- statement:
--   Definitions and structural lemmas for Definition, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Definition.lean

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
set_option autoImplicit true
namespace BN
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def adjacencyEigenvalues
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues
noncomputable def adjacencyEigenvalues₀
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀
noncomputable def lambda1
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] : ℝ :=
  adjacencyEigenvalues₀ G ⟨0, Fintype.card_pos⟩
noncomputable def lambda2
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V] : ℝ :=
  adjacencyEigenvalues₀ G ⟨1, Fintype.one_lt_card⟩
end BN


