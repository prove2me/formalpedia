-- Prove2me | Definitions.hex_86.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedLiftUnipotentTypeBaseLevelForm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectedLiftUnipotentTypeBaseLevelForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:28:22.323137+00:00
-- url     : https://prove2.me/theorems/869f7995-253d-557c-b6ec-0259888137a0
-- title:
--   Projected Lift Unipotent Type Base Level Form
-- statement:
--   Definitions and structural lemmas for Projected Lift Unipotent Type Base Level Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProjectedLiftUnipotentTypeBaseLevelForm.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLevelActionEqInvSmulTranslate
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLiftsStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialTwistBaseLevelEqTupleParahoricStatement
import Definitions.hex_a5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelLiftBaseOfRealisationLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
namespace GlobalTheory.AvgLevel
open Formalism.IndefR.Lev
end GlobalTheory.AvgLevel
end


