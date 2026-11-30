-- Prove2me | solution 1 for GlobalTheory.T.finite_adele_approximation_mod_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:22:31.314364+00:00
-- url     : https://prove2.me/submissions/b499c9c2-090e-4610-a7e5-36b2d4f8f5dc

import Mathlib
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproximationModConductor
import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproximationModConductorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e6.hex_65.Thm_GlobalTheory_CMVal_ApproxHatO_exists_sub_mul_mem_hatO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ → ∀ (y : (Af E)ˣ) (z : Af E), ∃ x : E, (z - algebraMap E (Af E) x) * ((y⁻¹ : (Af E)ˣ) : Af E) ∈ hatO c := by
  first | exact @GlobalTheory.CMVal.ApproxHatO.exists_sub_mul_mem_hatO | exact GlobalTheory.CMVal.ApproxHatO.exists_sub_mul_mem_hatO | (intros; apply GlobalTheory.CMVal.ApproxHatO.exists_sub_mul_mem_hatO <;> assumption)
end _root_.GlobalTheory.T
