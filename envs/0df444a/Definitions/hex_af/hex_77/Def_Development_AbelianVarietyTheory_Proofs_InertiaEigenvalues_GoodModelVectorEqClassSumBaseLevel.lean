-- Prove2me | Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodModelVectorEqClassSumBaseLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodModelVectorEqClassSumBaseLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:32:47.795573+00:00
-- url     : https://prove2.me/theorems/af772b26-3abb-5645-93a1-c80a3818bf57
-- title:
--   Good Model Vector Eq Class Sum Base Level
-- statement:
--   Definitions and structural lemmas for Good Model Vector Eq Class Sum Base Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodModelVectorEqClassSumBaseLevel.lean

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_dc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedLiftUnipotentTypeBaseLevelFormStatement
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedThetaLiftExtremalVectorEqClassSumStatement
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFormsBaseLevelLeSpanIntegralStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeClassSum
end GlobalTheory.TypeClassSum


