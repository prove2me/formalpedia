-- Prove2me | Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftOfRetractSquareZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftOfRetractSquareZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T10:08:37.608782+00:00
-- url     : https://prove2.me/theorems/3a0341f0-953f-5d27-b541-443c00ad4464
-- title:
--   Exists Smooth Lift Of Retract Square Zero
-- statement:
--   Definitions and structural lemmas for Exists Smooth Lift Of Retract Square Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothLiftOfRetractSquareZero.lean

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftFormallySmoothSquareZeroStatement
import Definitions.hex_dd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRangeOfIdempotentAlgHomStatement
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Obs
end GlobalTheory.Obs


