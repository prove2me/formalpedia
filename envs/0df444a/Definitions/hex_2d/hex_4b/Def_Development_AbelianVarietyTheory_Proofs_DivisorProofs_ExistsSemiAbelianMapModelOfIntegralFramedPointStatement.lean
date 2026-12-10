-- Prove2me | Definitions.hex_2d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianMapModelOfIntegralFramedPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianMapModelOfIntegralFramedPointStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T15:08:03.313487+00:00
-- url     : https://prove2.me/theorems/2d4b28bc-b61a-5900-bff8-2f6495fbf5ad
-- title:
--   Exists Semi Abelian Map Model Of Integral Framed Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian Map Model Of Integral Framed Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianMapModelOfIntegralFramedPointStatement.lean

import Mathlib
import Definitions.hex_8d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianMapModelOfIntegralFramedPoint
import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_91.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianDvrExtensionsIsoCompatible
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


