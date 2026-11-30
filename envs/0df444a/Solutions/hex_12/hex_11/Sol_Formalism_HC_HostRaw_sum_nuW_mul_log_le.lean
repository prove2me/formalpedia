-- Prove2me | solution 1 for Formalism.HC.HostRaw.sum_nuW_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:06.620955+00:00
-- url     : https://prove2.me/submissions/ef7a231a-ec47-4da5-b16a-6427128221b4

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_8f.hex_50.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsPrimitiveRootTorsionOrder
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.HC Formalism.HC.HostRaw
variable {φ : Frame} (H : HostRaw φ)
namespace Formalism.HC.HostRaw
theorem _root_.solution (S : Finset ℕ) : ∑ l ∈ S, (H.nuW l : ℝ) * Real.log l ≤ Real.log H.w := by
  classical
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have h0 : ∀ l : ℕ, 0 ≤ (H.w.factorization l : ℝ) * Real.log l := fun l => by positivity
  calc ∑ l ∈ S, (H.nuW l : ℝ) * Real.log l
      = ∑ l ∈ S ∩ H.w.factorization.support, (H.w.factorization l : ℝ) * Real.log l := by
        refine (Finset.sum_subset Finset.inter_subset_left fun l hl hl' => ?_).symm
        have : H.w.factorization l = 0 := by
          by_contra h
          exact hl' (Finset.mem_inter.2 ⟨hl, Finsupp.mem_support_iff.2 h⟩)
        simp [HostRaw.nuW, this]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun l _ _ => h0 l
end Formalism.HC.HostRaw
