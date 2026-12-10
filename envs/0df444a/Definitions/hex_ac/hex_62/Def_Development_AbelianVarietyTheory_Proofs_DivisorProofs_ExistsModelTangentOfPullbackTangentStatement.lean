-- Prove2me | Definitions.hex_ac.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelTangentOfPullbackTangentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelTangentOfPullbackTangentStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:36:27.783706+00:00
-- url     : https://prove2.me/theorems/ac621940-8e90-5e7b-8e1c-5cc39643b779
-- title:
--   Exists Model Tangent Of Pullback Tangent Statement
-- statement:
--   Definitions and structural lemmas for Exists Model Tangent Of Pullback Tangent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelTangentOfPullbackTangentStatement.lean

import Mathlib
import Definitions.hex_25.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelTangentOfPullbackTangent
import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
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
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory


