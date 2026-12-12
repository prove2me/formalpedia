-- Prove2me | Definitions.hex_72.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesLogVectorFieldsDeterminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesLogVectorFieldsDeterminant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:25:48.639644+00:00
-- url     : https://prove2.me/theorems/72f74288-3e2c-578f-bcb9-81ee448e611f
-- title:
--   Exists Coordinates Log Vector Fields Determinant
-- statement:
--   Definitions and structural lemmas for Exists Coordinates Log Vector Fields Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordinatesLogVectorFieldsDeterminant.lean

import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_ef.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncStalkRegularParametersFromAffineOpenStatement
import Definitions.hex_be.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAffineOpenFinitePresentationStalkKaehlerFrStatement
import Definitions.hex_71.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesExtendingRegularParametersStatement
import Definitions.hex_e4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivationDetEqUnitMulProdNormalCrossingsStatement
import Definitions.hex_7c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenTopFormFrameOfStalkKaehlerBasisStatement
import Definitions.hex_ce.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafEqSpanOnBasicOpensOfStalkPrincipalStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false


