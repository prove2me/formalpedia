-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.val_rat_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:59:26.550871+00:00
-- url     : https://prove2.me/submissions/421b979c-9e4d-45fe-9f82-86485374df2c

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_25.hex_a5.Thm_GlobalTheory_CMVal_ObjModel_mem_rat
import Theorems.hex_9a.hex_82.Thm_Formalism_Q3_CMRootsOfUnity_not_dvd_one
import Theorems.hex_6d.hex_fb.Thm_GlobalTheory_CMVal_ValEx_val_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
open GlobalTheory.CMVal.ValEx Rat.HeightOneSpectrum
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution (p : HeightOneSpectrum (𝓞 ℚ)) : p.valuation ℚ ((primesEquiv p : ℕ) : ℚ) = WithZero.exp (-1 : ℤ) :=
  val_prime (primesEquiv p).2 (by
    rw [Rat.numberField_discr]
    exact_mod_cast (primesEquiv p).2.not_dvd_one) p ((mem_rat p _).2 dvd_rfl)
end GlobalTheory.CMVal.ObjModel
