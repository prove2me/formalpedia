-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.factorial_ratio_choose_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:16:18.501911+00:00
-- url     : https://prove2.me/submissions/a4e483e0-2c2d-41d0-ad52-ffab97431ef8

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (b q k : ℕ) (hk : k ≤ q) :
    ((b.factorial : K) / (((q + b).factorial : K) * (q.factorial : K))) * ((q.choose k : ℕ) : K) =
      (1 / (((q + b).choose k : ℕ) : K)) * ((k.factorial : K)⁻¹ *
        (((b.factorial : K) / (((q - k + b).factorial : K) * ((q - k).factorial : K))) * (k.factorial : K)⁻¹)) := by
  have hk' : k ≤ q + b := le_trans hk (Nat.le_add_right q b)
  rw [Nat.cast_choose K hk, Nat.cast_choose K hk', Nat.sub_add_comm hk]
  have h1 : ((q + b).factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (q.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (k.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : ((q - k).factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h5 : ((q - k + b).factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h6 : (b.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
end Formalism.MainNotions.G.GLWeightTheory
