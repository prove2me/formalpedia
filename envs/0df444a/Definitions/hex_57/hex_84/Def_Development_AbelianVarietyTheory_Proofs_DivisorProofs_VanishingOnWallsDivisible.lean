-- Prove2me | Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:31:00.550128+00:00
-- url     : https://prove2.me/theorems/578481b2-6d8f-45a1-b25d-d4fe29350fe1
-- title:
--   Vanishing On Walls Divisible
-- statement:
--   Definitions and structural lemmas for Vanishing On Walls Divisible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingOnWallsDivisible.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
namespace GlobalTheory.FlagPoly.WallDiv
section General
variable {σ : Type} [DecidableEq σ]
end General
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
end GlobalTheory.FlagPoly.WallDiv


