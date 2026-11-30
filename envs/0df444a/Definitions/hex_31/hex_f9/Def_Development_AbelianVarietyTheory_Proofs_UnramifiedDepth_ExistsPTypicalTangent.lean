-- Prove2me | Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:41:32.415797+00:00
-- url     : https://prove2.me/theorems/31f9759e-98c0-48d5-b593-ac736d188f2e
-- title:
--   Exists PTypical Tangent
-- statement:
--   Definitions and structural lemmas for Exists PTypical Tangent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
end
end GlobalTheory.PTypicalTangent


