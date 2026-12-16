-- Prove2me | Definitions.hex_48.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoEqCoordinatewisePower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoEqCoordinatewisePower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:56:03.39348+00:00
-- url     : https://prove2.me/theorems/487b0b6f-17e1-5b7d-8b45-997b92c17d8e
-- title:
--   Eighth Power Fibre Iso Eq Coordinatewise Power
-- statement:
--   Definitions and structural lemmas for Eighth Power Fibre Iso Eq Coordinatewise Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerFibreIsoEqCoordinatewisePower.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigid
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_e6.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeEighthPowerProductMonHomStatement
import Definitions.hex_88.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionActionStatement
import Definitions.hex_e0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoGrpPullbackIdentityTransportStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PoincDiag
end GlobalTheory.PoincDiag


