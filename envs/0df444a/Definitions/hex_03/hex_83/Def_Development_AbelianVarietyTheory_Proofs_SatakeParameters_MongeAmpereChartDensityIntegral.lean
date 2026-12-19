-- Prove2me | Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MongeAmpereChartDensityIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MongeAmpereChartDensityIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T13:14:33.65865+00:00
-- url     : https://prove2.me/theorems/03834384-3827-5769-a187-8fec0460056f
-- title:
--   Monge Ampere Chart Density Integral
-- statement:
--   Definitions and structural lemmas for Monge Ampere Chart Density Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MongeAmpereChartDensityIntegral.lean

import Mathlib
import Definitions.hex_a5.hex_26.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CharacterLevelCondition
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodConjSelfDualTwistSplitUnramified
import Definitions.hex_d7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolySmulMat
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_PureDegreeZero
import Definitions.hex_b6.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TaylorYoshidaSquareIntegrable_75c2662ba47c8a89
import Definitions.hex_b8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepTwistDetAwayFromL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.RoadU.CharTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.RoadU.CharTwist


