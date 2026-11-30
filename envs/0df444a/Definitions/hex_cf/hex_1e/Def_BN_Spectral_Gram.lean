-- Prove2me | Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
-- name    : BN_Spectral_Gram
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T12:30:01.286443+00:00
-- url     : https://prove2.me/theorems/cf1ea9ef-4e60-551c-aaa4-17c1872998b6
-- title:
--   Gram
-- statement:
--   Definitions and structural lemmas for Gram, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
namespace GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
end
end GramAux
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
end BN


