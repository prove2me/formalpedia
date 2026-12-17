-- Prove2me | Definitions.hex_0f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapInjectiveCardCokerOfIsogeny
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapInjectiveCardCokerOfIsogeny
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:22.157746+00:00
-- url     : https://prove2.me/theorems/0f6be8b5-0e80-54b0-9273-a482b920cfd0
-- title:
--   Tate Module Map Injective Card Coker Of Isogeny
-- statement:
--   Definitions and structural lemmas for Tate Module Map Injective Card Coker Of Isogeny, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapInjectiveCardCokerOfIsogeny.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_44.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKer
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointsDivisible
import Definitions.hex_37.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveIffPtMapSurjective
import Definitions.hex_de.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapCokerCardEqKerTorsionCardStatement
import Definitions.hex_ec.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLPowerTorsionKernelEqLPartIsogenyDegreeStatement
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


