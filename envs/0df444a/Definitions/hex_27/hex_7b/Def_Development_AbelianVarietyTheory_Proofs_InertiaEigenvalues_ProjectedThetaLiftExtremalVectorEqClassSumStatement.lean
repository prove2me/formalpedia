-- Prove2me | Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedThetaLiftExtremalVectorEqClassSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedThetaLiftExtremalVectorEqClassSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:54:10.136562+00:00
-- url     : https://prove2.me/theorems/277b0243-0308-565a-a2e3-b2fb7b85ae48
-- title:
--   Projected Theta Lift Extremal Vector Eq Class Sum Statement
-- statement:
--   Definitions and structural lemmas for Projected Theta Lift Extremal Vector Eq Class Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProjectedThetaLiftExtremalVectorEqClassSumStatement.lean

import Mathlib
import Definitions.hex_72.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedThetaLiftExtremalVectorEqClassSum
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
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
set_option maxHeartbeats 1600000


