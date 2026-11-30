-- Prove2me | Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRules
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRules
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:59:23.88016+00:00
-- url     : https://prove2.me/theorems/8a1baaac-c900-57d0-a625-7af4106234eb
-- title:
--   Uniformised One Form Evaluation Rules
-- statement:
--   Definitions and structural lemmas for Uniformised One Form Evaluation Rules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedOneFormEvaluationRules.lean

import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CechPer
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ} {L : LB A.left}
end GlobalTheory.CechPer


