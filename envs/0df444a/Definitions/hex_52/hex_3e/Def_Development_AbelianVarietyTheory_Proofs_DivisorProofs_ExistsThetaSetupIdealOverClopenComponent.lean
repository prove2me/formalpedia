-- Prove2me | Definitions.hex_52.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupIdealOverClopenComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupIdealOverClopenComponent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:35:28.994927+00:00
-- url     : https://prove2.me/theorems/523e45f0-5476-537e-a3e2-e1b8c8ef967d
-- title:
--   Exists Theta Setup Ideal Over Clopen Component
-- statement:
--   Definitions and structural lemmas for Exists Theta Setup Ideal Over Clopen Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSetupIdealOverClopenComponent.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_16.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ThetaSetupGenericPointExists
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemGenericPointsClosureEqOfIsClopen
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailTail
import Definitions.hex_2a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelCartierDivisorThetaSetupStatement
import Definitions.hex_54.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDescendingDivisorPowerThetaSetupStatement
import Definitions.hex_ce.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealOrdersOfProperModel
import Definitions.hex_94.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimAddRank
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc


