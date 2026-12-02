-- Prove2me | solution 1 for LownerHeinzCore.Spectral.cfcR_one_div_add_le_cfcR_one_div_add_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:43:27.724056+00:00
-- url     : https://prove2.me/submissions/0bda2d90-be44-435b-83fa-685714345fc8

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_05.hex_1a.Thm_LownerHeinzCore_Spectral_one_div_add_t_operatorAntitoneOn_Ici
import Theorems.hex_3c.hex_13.Thm_LownerHeinzCore_one_div_add_t_operatorAntitoneOn_Ici


set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
omit [Nontrivial 𝓐]
namespace LownerHeinzCore.Spectral
theorem _root_.solution {t : ℝ} (ht : 0 < t)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ 1 / (x + t)) A ≤ cfcR (fun x : ℝ ↦ 1 / (x + t)) B :=
  one_div_add_t_operatorAntitoneOn_Ici t ht hA hB hBA hspA hspB
end LownerHeinzCore.Spectral
