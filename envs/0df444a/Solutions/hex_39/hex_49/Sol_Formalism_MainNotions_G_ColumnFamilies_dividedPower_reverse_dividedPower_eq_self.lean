-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.dividedPower_reverse_dividedPower_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:17:02.197311+00:00
-- url     : https://prove2.me/submissions/78b36ef6-2ec2-4f14-9fb7-3bbed647d9db

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf
import Theorems.hex_3c.hex_63.Thm_Formalism_MainNotions_G_ColumnFamilies_dividedPower_zero_apply
import Theorems.hex_dc.hex_51.Thm_Formalism_MainNotions_G_ColumnFamilies_dividedPower_eq_zero_of_annihilated
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_7b.hex_56.Thm_Formalism_MainNotions_G_GLWeightTheory_raise_lower_dividedPower_binomial
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution [CharZero (KK O)] {E : GLOps n (KK O) V} (hE : IsGLRep E) {a b : Fin n} (hab : a ≠ b)
    {nu : Fin n → ℤ} {y : V} (hy : y ∈ weightSp E nu) (h0 : E a b y = 0) (k : ℕ) (hk : nu a - nu b = (k : ℤ)) :
    divPowE E a b k (divPowE E b a k y) = y := by
  rw [raise_lower_dividedPower_binomial hE hab hy k k, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, if_pos le_rfl]
  · rw [Nat.sub_self, dividedPower_zero_apply, dividedPower_zero_apply]
    have : nu a - nu b + (k : ℤ) - (k : ℤ) = (k : ℤ) := by rw [hk]; ring
    rw [this]
    have h1 : Ring.choose (k : ℤ) k = 1 := by
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    rw [h1, Int.cast_one, one_smul]
  · intro j hj
    have hj' : j < k := Finset.mem_range.1 hj
    rw [if_pos hj'.le, dividedPower_eq_zero_of_annihilated E a b h0 (by omega), map_zero, smul_zero]
end Formalism.MainNotions.G.ColumnFamilies
