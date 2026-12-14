-- Prove2me | Definitions.hex_65.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointEqAdicSumTerms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointEqAdicSumTerms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:03.40692+00:00
-- url     : https://prove2.me/theorems/65ea55b6-c58e-5ab6-a76b-7b74aaa61c31
-- title:
--   Section Value Integral Point Eq Adic Sum Terms
-- statement:
--   Definitions and structural lemmas for Section Value Integral Point Eq Adic Sum Terms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueIntegralPointEqAdicSumTerms.lean

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HRedFst
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_6f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGeneratorRigidificationAllLevelsStatement
import Definitions.hex_0e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointCongruentTermSumStatement
import Definitions.hex_59.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralCoefficientSectionCoordinateRigStatement
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationTermsRationalPointFrameStatement
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueGenericPointIntegralSectionStatement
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
namespace GlobalTheory.Poinc.IntEval
end GlobalTheory.Poinc.IntEval


