-- Prove2me | Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:08:18.114641+00:00
-- url     : https://prove2.me/theorems/e715c12b-cc90-582e-b9f8-76b4ba6ca048
-- title:
--   Exists Alg Equiv Extending Padic Alg Cl
-- statement:
--   Definitions and structural lemmas for Exists Alg Equiv Extending Padic Alg Cl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgEquivExtendingPadicAlgCl.lean

import Mathlib
import Definitions.hex_42.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
namespace GlobalTheory.LKTrip
end GlobalTheory.LKTrip


