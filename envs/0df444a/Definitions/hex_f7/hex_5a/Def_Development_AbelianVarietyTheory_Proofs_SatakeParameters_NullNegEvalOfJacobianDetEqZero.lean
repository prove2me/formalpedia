-- Prove2me | Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NullNegEvalOfJacobianDetEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NullNegEvalOfJacobianDetEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:34:10.65595+00:00
-- url     : https://prove2.me/theorems/f75aee3d-7426-5ef6-9ba5-ce7dec4aeddd
-- title:
--   Null Neg Eval Of Jacobian Det Eq Zero
-- statement:
--   Definitions and structural lemmas for Null Neg Eval Of Jacobian Det Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NullNegEvalOfJacobianDetEqZero.lean

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_ad.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCotangentBasis
import Definitions.hex_c8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomeomorphZeroSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open MeasureTheory Topology
namespace GlobalTheory.ChartSard
end GlobalTheory.ChartSard


