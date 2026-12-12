-- Prove2me | Definitions.hex_cc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfEtaleSurjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfEtaleSurjectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:35.63546+00:00
-- url     : https://prove2.me/theorems/cc0bda40-fb94-52fe-af44-386186a2d7b0
-- title:
--   Exists Lift Of Etale Surjective Statement
-- statement:
--   Definitions and structural lemmas for Exists Lift Of Etale Surjective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftOfEtaleSurjectiveStatement.lean

import Mathlib
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfEtaleSurjective
import Definitions.hex_9d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceOfIsConnected
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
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


