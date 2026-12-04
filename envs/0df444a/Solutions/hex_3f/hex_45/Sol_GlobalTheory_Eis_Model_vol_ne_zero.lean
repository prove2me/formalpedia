-- Prove2me | solution 1 for GlobalTheory.Eis.Model.vol_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:17:44.663638+00:00
-- url     : https://prove2.me/submissions/85ded67e-53c7-4dee-bcdc-4be8cbf963f2

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Model
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) (m : Measure (GA D V)) [m.IsHaarMeasure]
namespace GlobalTheory.Eis.Model
theorem _root_.solution : (((autMeasure V m).real univ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨NeZero.ne _, measure_ne_top _ _⟩)
end GlobalTheory.Eis.Model
