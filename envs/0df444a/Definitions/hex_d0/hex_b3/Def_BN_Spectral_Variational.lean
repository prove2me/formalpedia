-- Prove2me | Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
-- name    : BN_Spectral_Variational
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:13:00.772996+00:00
-- url     : https://prove2.me/theorems/d0b3d8a1-95e3-5b89-8485-e53f0afee81a
-- title:
--   Variational
-- statement:
--   Definitions and structural lemmas for Variational, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
set_option autoImplicit true
namespace BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
end
end BN


