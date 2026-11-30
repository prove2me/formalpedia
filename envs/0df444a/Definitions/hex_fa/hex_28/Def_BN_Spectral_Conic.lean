-- Prove2me | Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
-- name    : BN_Spectral_Conic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T12:35:20.390744+00:00
-- url     : https://prove2.me/theorems/fa2842a9-e3b8-5b16-b353-9dd2a9a813e9
-- title:
--   Conic
-- statement:
--   Definitions and structural lemmas for Conic, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
set_option autoImplicit true
namespace BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
def onesMatrix : Matrix V V ℝ :=
  of fun _ _ => 1
def offEdgeMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 + Gᶜ.adjMatrix ℝ
def ChiVec3Feasible (G : SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.rank ≤ 2 ∧
    inner (offEdgeMatrix G) (X ⊙ X) = 1 ∧
    ∀ i j, G.Adj i j → 0 ≤ X i j
noncomputable def chiVec3 (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup ((fun X : Matrix V V ℝ => inner X X) '' {X | ChiVec3Feasible G X})
def chiVec3Param (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set ((V → ℝ) × (V → ℝ)) :=
  {p | (∀ i, p.1 i ∈ Icc (-1 : ℝ) 1) ∧ (∀ i, p.2 i ∈ Icc (-1 : ℝ) 1) ∧
    inner (offEdgeMatrix G)
        ((vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ⊙
          (vecMulVec p.1 p.1 + vecMulVec p.2 p.2)) = 1 ∧
    ∀ i j, G.Adj i j → 0 ≤ (vecMulVec p.1 p.1 + vecMulVec p.2 p.2) i j}
def cliqueIndicator (s : Finset V) : V → ℝ :=
  fun i => if i ∈ s then 1 else 0
noncomputable def cliqueGram (s : Finset V) : Matrix V V ℝ :=
  (1 / Real.sqrt s.card) • vecMulVec (cliqueIndicator s) (cliqueIndicator s)
end BN


