-- Prove2me | Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
-- name    : BN_Kernel_Bilinear
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:12:44.793393+00:00
-- url     : https://prove2.me/theorems/13bc1f7d-711a-53ba-a91f-b280506d6115
-- title:
--   Bilinear
-- statement:
--   Definitions and structural lemmas for Bilinear, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
end
end BN


