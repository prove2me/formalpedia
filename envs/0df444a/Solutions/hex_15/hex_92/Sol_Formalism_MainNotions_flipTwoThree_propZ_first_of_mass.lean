-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.propZ_first_of_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:53.384939+00:00
-- url     : https://prove2.me/submissions/fc309f89-2bab-4e45-bb19-4b6e4a85518a

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_3a.hex_c0.Thm_Formalism_MainNotions_flipTwoThree_exists_projection_estimate
import Theorems.hex_16.hex_89.Thm_Formalism_MainNotions_flipTwoThree_heckeValue_estimate_of_record_value
import Theorems.hex_15.hex_c5.Thm_Formalism_MainNotions_flipTwoThree_opNorm_estimate_of_theta_mass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn Cd Cper Cth C1 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), adm1 D Cn Cper x → adm2 D Cn Cth x → adm6 D →
    Conclusion1 D Cn C1 x → Conclusion4 D Cn Cd C x := by
  obtain ⟨C2, hZ1⟩ := opNorm_estimate_of_theta_mass Cn Cd C1
  obtain ⟨CP, hP⟩ := exists_projection_estimate Cn
  obtain ⟨C4, h4⟩ := heckeValue_estimate_of_record_value Cn Cd Cper Cth C2 CP
  exact ⟨C4, fun D x a1 a2 a6 p1 => h4 D x a1 a2 (hZ1 D x Cth a2 p1) (hP D x a6)⟩
end Formalism.MainNotions.flipTwoThree
