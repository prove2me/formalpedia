-- Prove2me | Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
-- name    : SquareMaximality_Constants
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:53:39.315149+00:00
-- url     : https://prove2.me/theorems/77ca344b-2ccd-5dd9-80b2-7dc423ea41ee
-- title:
--   Constants
-- statement:
--   Definitions and structural lemmas for Constants, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Constants.lean

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
noncomputable def catalanConstant : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2
noncomputable def squareLatticeEntropy : ℝ :=
  4 * catalanConstant / Real.pi
end SquareMaximality


