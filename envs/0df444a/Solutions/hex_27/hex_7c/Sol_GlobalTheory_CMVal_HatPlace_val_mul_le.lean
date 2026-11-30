-- Prove2me | solution 1 for GlobalTheory.CMVal.HatPlace.val_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:14.003707+00:00
-- url     : https://prove2.me/submissions/857f81d1-fbc8-4719-8c61-c0bcf1684221

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Theorems.hex_c0.hex_e6.Thm_GlobalTheory_CMVal_HatPlace_mem_iff_val
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f2.hex_77.Thm_GlobalTheory_CMVal_Euler_mul_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.HatPlace
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.HatPlace
theorem _root_.solution {c : Ideal (OF E)} (hc : c ≠ ⊥) {n : OF E} (hn : n ∈ c) {y : Af E} (hy : ∀ w, Valued.v (y w) ≤ 1)
    (w : HeightOneSpectrum (𝓞 E)) : Valued.v ((iota n * y) w) ≤
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.map (algebraMap (OF E) (𝓞 E)) c) : ℤ)) := by
  rw [mul_coord, map_mul]
  exact (mul_le_mul' ((mem_iff_val (Ideal.map_ne_bot_of_ne_bot hc) _).1 (Ideal.mem_map_of_mem _ hn) w)
    (hy w)).trans_eq (mul_one _)
end GlobalTheory.CMVal.HatPlace
