-- Prove2me | Definitions.hex_7e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfKillsKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfKillsKernel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:12:45.885354+00:00
-- url     : https://prove2.me/theorems/7e324916-fae6-5367-9523-3c5915b03493
-- title:
--   Exists Factor Through Isogeny Of Kills Kernel
-- statement:
--   Definitions and structural lemmas for Exists Factor Through Isogeny Of Kills Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorThroughIsogenyOfKillsKernel.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_24.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


