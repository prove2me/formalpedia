-- Prove2me | Definitions.hex_de.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapCokerCardEqKerTorsionCardStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapCokerCardEqKerTorsionCardStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:15:03.196508+00:00
-- url     : https://prove2.me/theorems/dee4f974-85b8-59e0-afc4-b99254711c72
-- title:
--   Tate Module Map Coker Card Eq Ker Torsion Card Statement
-- statement:
--   Definitions and structural lemmas for Tate Module Map Coker Card Eq Ker Torsion Card Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleMapCokerCardEqKerTorsionCardStatement.lean

import Mathlib
import Definitions.hex_77.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapCokerCardEqKerTorsionCard
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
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


