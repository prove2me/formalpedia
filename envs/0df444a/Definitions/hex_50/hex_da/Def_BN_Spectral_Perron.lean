-- Prove2me | Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
-- name    : BN_Spectral_Perron
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:18:00.481231+00:00
-- url     : https://prove2.me/theorems/50da8d1a-d97b-51a1-8633-71561cb5889a
-- title:
--   Perron
-- statement:
--   Definitions and structural lemmas for Perron, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
set_option autoImplicit true
namespace BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
def l2Sphere : Set (n → ℝ) := {x | ∑ i, x i ^ 2 = 1}
end BN


