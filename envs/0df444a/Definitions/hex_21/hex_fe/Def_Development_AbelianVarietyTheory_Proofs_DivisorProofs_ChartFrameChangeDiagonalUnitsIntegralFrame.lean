-- Prove2me | Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFrameChangeDiagonalUnitsIntegralFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFrameChangeDiagonalUnitsIntegralFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:28:39.438932+00:00
-- url     : https://prove2.me/theorems/21fe8f46-5375-5ab6-b180-dfee0612b3f1
-- title:
--   Chart Frame Change Diagonal Units Integral Frame
-- statement:
--   Definitions and structural lemmas for Chart Frame Change Diagonal Units Integral Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFrameChangeDiagonalUnitsIntegralFrame.lean

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_2d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianMapModelOfIntegralFramedPointStatement
import Definitions.hex_ac.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelTangentOfPullbackTangentStatement
import Definitions.hex_52.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackTangentLiftOfModelTangentStatement
import Definitions.hex_d5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackGroupPointToModelGroupLinearCombinationStatement
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEigenvectorIntegralOfTangentPullbackMemStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorEqIntegralFrameTangentOnModelStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
noncomputable section
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IntFrameDiag
end GlobalTheory.IntFrameDiag


