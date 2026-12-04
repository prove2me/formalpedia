-- Prove2me | Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmExistsClosed
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmExistsClosed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:42.611652+00:00
-- url     : https://prove2.me/theorems/05317609-8fa1-5b46-bdd5-366b38da0f45
-- title:
--   Cm Exists Closed
-- statement:
--   Definitions and structural lemmas for Cm Exists Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CmExistsClosed.lean

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointObjectExistsOfLawsStatement
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarieties
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_07.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCmEllipticCurveWithPeriodStatement
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CmPointClosed
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelFiniteFlatHolds
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory
end GlobalTheory


