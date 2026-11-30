-- Prove2me | Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
-- name    : Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:47.4348+00:00
-- url     : https://prove2.me/theorems/8f9c17c1-58aa-4861-bdea-836aa8da507b
-- title:
--   No Unif Of Zero Matrix
-- statement:
--   Definitions and structural lemmas for No Unif Of Zero Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.PTheta
namespace GlobalTheory.TorusAlg.Test
section General
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ}
  {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left}
end General
end GlobalTheory.TorusAlg.Test


