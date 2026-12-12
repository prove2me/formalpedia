-- Prove2me | Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismMatrixTorsionAdjointOnCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismMatrixTorsionAdjointOnCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:33:45.59249+00:00
-- url     : https://prove2.me/theorems/96ee28c5-cd04-5c3d-ba3c-17b782259de3
-- title:
--   Endomorphism Matrix Torsion Adjoint On Characters
-- statement:
--   Definitions and structural lemmas for Endomorphism Matrix Torsion Adjoint On Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndomorphismMatrixTorsionAdjointOnCharacters.lean

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuationSubring
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelCongruenceEndoAllAlgClosedFieldsStatement
import Definitions.hex_60.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTauLineBundleCoordinateEqExpStatement
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdjointApplyOfWeightedQuadraticSumPolarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8
noncomputable section
namespace GlobalTheory.Poinc.FibMatrix
end GlobalTheory.Poinc.FibMatrix


