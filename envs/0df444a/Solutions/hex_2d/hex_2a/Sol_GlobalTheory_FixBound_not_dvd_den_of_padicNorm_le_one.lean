-- Prove2me | solution 1 for GlobalTheory.FixBound.not_dvd_den_of_padicNorm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:24.703536+00:00
-- url     : https://prove2.me/submissions/ca4dd199-8df4-45d2-93f2-055b6d7541ae

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FixBound
theorem _root_.solution (q : ℚ) (hq : padicNorm p q ≤ 1) : ¬ p ∣ q.den := by
  intro hd
  have hp := (Fact.out : p.Prime)
  have hn : ¬ (p : ℤ) ∣ q.num := fun hn => by
    have h1 : p ∣ q.num.natAbs := Int.ofNat_dvd_left.1 hn
    have h2 := Nat.dvd_gcd h1 hd
    rw [q.reduced.gcd_eq_one] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  have h1 : padicNorm p (q.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hn
  have h2 : padicNorm p ((q.den : ℤ) : ℚ) < 1 := (padicNorm.int_lt_one_iff _).2 (Int.natCast_dvd_natCast.2 hd)
  have h3 : (q.num : ℚ) = q * ((q.den : ℤ) : ℚ) := by push_cast; exact (Rat.mul_den_eq_num q).symm
  rw [h3, padicNorm.mul] at h1
  have h4 := padicNorm.nonneg (p := p) ((q.den : ℤ) : ℚ)
  nlinarith
end GlobalTheory.FixBound
