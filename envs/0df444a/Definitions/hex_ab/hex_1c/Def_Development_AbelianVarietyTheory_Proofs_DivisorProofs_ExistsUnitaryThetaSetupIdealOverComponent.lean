-- Prove2me | Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryThetaSetupIdealOverComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryThetaSetupIdealOverComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T04:49:30.110365+00:00
-- url     : https://prove2.me/theorems/ab1c778f-8b86-533f-b3d0-5f203da26923
-- title:
--   Exists Unitary Theta Setup Ideal Over Component
-- statement:
--   Definitions and structural lemmas for Exists Unitary Theta Setup Ideal Over Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryThetaSetupIdealOverComponent.lean

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUSetupProj
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointClosureEqOfIsClopen
import Definitions.hex_28.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastBis
import Definitions.hex_f6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryExistsNormalModelEffCartierAlongTraitsStatement
import Definitions.hex_47.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDescendingDivisorPowerStatement
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZRam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical


