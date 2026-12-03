-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiFix.pow_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:50:55.336466+00:00
-- url     : https://prove2.me/submissions/65215393-3c25-4ea4-8f94-676996c2826e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_c1.hex_a2.Thm_DividedPowerInCrisZero_Bridge_dividedPower_mem_Acris0
import Theorems.hex_6e.hex_0a.Thm_GlobalTheory_RingBasics_isUnit_nat
import Theorems.hex_7c.hex_a1.Thm_GlobalTheory_RingIface_dividedPower_mem_Acris0
import Theorems.hex_b9.hex_36.Thm_NatIsUnit_Bridge_RingBasics_isUnit_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.PhiFix
theorem _root_.solution (x : Per.Ainf l) (hx : Per.θ l x = 0) :
    ∃ t ∈ Per.Acris0 l, algebraMap (Per.Ainf l) (Per.AinfP l) x ^ l = (l : Per.AinfP l) * t := by
  obtain ⟨d, hd⟩ := (GlobalTheory.RingBasics.isUnit_nat l l.factorial l.factorial_ne_zero).exists_right_inv
  have hdm : d * algebraMap (Per.Ainf l) (Per.AinfP l) x ^ l ∈ Per.Acris0 l :=
    GlobalTheory.RingIface.dividedPower_mem_Acris0 l x l _ hx (by rw [← mul_assoc, hd, one_mul])
  refine ⟨_, mul_mem (natCast_mem _ (l - 1).factorial) hdm, ?_⟩
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred (Fact.out : l.Prime).ne_zero, ← mul_assoc, hd, one_mul]
end GlobalTheory.MemLoc.PhiFix
