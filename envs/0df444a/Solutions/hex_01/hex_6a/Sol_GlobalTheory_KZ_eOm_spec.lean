-- Prove2me | solution 1 for GlobalTheory.KZ.eOm_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:42.291811+00:00
-- url     : https://prove2.me/submissions/0f16e905-2974-4df5-ae79-434895c5a5c7

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Theorems.hex_c2.hex_2c.Thm_GlobalTheory_KZ_exists_eq_exp_of_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ
namespace GlobalTheory.KZ
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ)
    (hε : Function.Injective ε) (x : ℚ) :
    ε (eOm ε x) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) :=
  Function.invFun_eq (exists_eq_exp_of_rat ε hε x)
end GlobalTheory.KZ
