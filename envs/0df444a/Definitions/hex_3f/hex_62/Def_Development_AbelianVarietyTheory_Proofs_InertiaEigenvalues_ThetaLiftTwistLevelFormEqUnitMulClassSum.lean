-- Prove2me | Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftTwistLevelFormEqUnitMulClassSum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftTwistLevelFormEqUnitMulClassSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:24:06.167783+00:00
-- url     : https://prove2.me/theorems/3f625f2f-0564-590f-a0fb-feace5ca17e6
-- title:
--   Theta Lift Twist Level Form Eq Unit Mul Class Sum
-- statement:
--   Definitions and structural lemmas for Theta Lift Twist Level Form Eq Unit Mul Class Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftTwistLevelFormEqUnitMulClassSum.lean

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftEqMultiplePrincipalLevelClassSum
import Definitions.hex_9f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumPrincipalLevelEqConstMulClassSum
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesVecFlatEqSum
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVectorStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
namespace GlobalTheory.LiftClassSumTwist
open GlobalTheory.FlatVecSum GlobalTheory.LiftClassSumPrinc
section General
variable {D : D7} {S T : HSp D}
end General
end GlobalTheory.LiftClassSumTwist
end


