-- Prove2me | solution 1 for GlobalTheory.T.exists_integer_of_relative_trace_norm_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:48:20.492426+00:00
-- url     : https://prove2.me/submissions/80ab351b-5900-4516-a7b1-a72209737386

import Mathlib
import Definitions.hex_7b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerOfRelativeTraceNormIntegral
import Mathlib
import Definitions.hex_e3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SigV
import Definitions.hex_58.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerOfRelativeTraceNormIntegralStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_8e.Thm_GlobalTheory_FixedUnitNorm_integral_of_trace_norm_integral
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl IsDedekindDomain NumberField GlobalTheory.FixedUnitNorm
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (w : D.host.E) (t n : 𝓞 D.host.F), w + D.sp.cm.sig w = algebraMap D.host.F D.host.E t → w * D.sp.cm.sig w = algebraMap D.host.F D.host.E n → ∃ x : 𝓞 D.host.E, (x : D.host.E) = w := by
  first | exact @GlobalTheory.FixedUnitNorm.integral_of_trace_norm_integral | exact GlobalTheory.FixedUnitNorm.integral_of_trace_norm_integral | (intros; apply GlobalTheory.FixedUnitNorm.integral_of_trace_norm_integral <;> assumption)
end _root_.GlobalTheory.T
