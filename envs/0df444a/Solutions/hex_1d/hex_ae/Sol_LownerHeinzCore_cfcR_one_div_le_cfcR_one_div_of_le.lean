-- Prove2me | solution 1 for LownerHeinzCore.cfcR_one_div_le_cfcR_one_div_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:34.802217+00:00
-- url     : https://prove2.me/submissions/2755a24b-79a2-4ff1-a479-ac6a15638498

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Theorems.hex_09.hex_c9.Thm_LownerHeinzCore_one_div_operatorAntitoneOn_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ 1 / x) A ≤ cfcR (fun x : ℝ ↦ 1 / x) B :=
  one_div_operatorAntitoneOn_Ioi hA hB hBA hspA hspB
end LownerHeinzCore
