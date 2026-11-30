-- Prove2me | Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryWithDeterminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryWithDeterminant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:15:17.651025+00:00
-- url     : https://prove2.me/theorems/816a7eb6-3d87-5b7c-b3a3-92bb056e1e77
-- title:
--   Exists Unitary With Determinant
-- statement:
--   Definitions and structural lemmas for Exists Unitary With Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryWithDeterminant.lean

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
namespace GlobalTheory.UnitDet
end GlobalTheory.UnitDet


