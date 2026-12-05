-- Prove2me | solution 1 for GlobalTheory.T.classNumber_finite_and_genusMass
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:52.389677+00:00
-- url     : https://prove2.me/submissions/e6e6857e-7563-4a3f-9058-360c3c91ef73

import Mathlib
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberFiniteAndGenusMass
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_ea.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberFiniteAndGenusMassStatement
import Theorems.hex_1d.hex_9a.Thm_GlobalTheory_ClassNumberMass_classFin_and_classMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, ClassFin D ∧ ClassMass D := by
  first | exact @GlobalTheory.ClassNumberMass.classFin_and_classMass | exact GlobalTheory.ClassNumberMass.classFin_and_classMass | (intros; apply GlobalTheory.ClassNumberMass.classFin_and_classMass <;> assumption)
