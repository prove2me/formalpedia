-- Prove2me | Definitions.hex_81.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:37:46.376719+00:00
-- url     : https://prove2.me/theorems/8187dd56-1c9d-5856-b6d3-52c27d4489f8
-- title:
--   Principally Polarised Fibre Base Change
-- statement:
--   Definitions and structural lemmas for Principally Polarised Fibre Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipallyPolarisedFibreBaseChange.lean

import Mathlib
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsE8WeightedBundle
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_GtBaseChangeSharp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Poinc.Sep.E8Fibration
end GlobalTheory.Poinc.Sep.E8Fibration
end


