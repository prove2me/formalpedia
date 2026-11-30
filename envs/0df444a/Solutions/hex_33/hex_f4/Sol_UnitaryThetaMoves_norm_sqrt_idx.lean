-- Prove2me | solution 1 for UnitaryThetaMoves.norm_sqrt_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:29.712363+00:00
-- url     : https://prove2.me/submissions/85f36a68-5bfb-457e-aac1-cc5893dd52c1

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
variable {V : Type*} [Fintype V]
namespace UnitaryThetaMoves
theorem _root_.solution (M M' : ℕ) (Q : V → ℕ) (a a' : V → ℤ) (hQ : ∀ v, (Q v : C) ≠ 0)
    (n : ℕ) (hn : (n : C) = ∏ v, (Q v : C) ^ idxExp M M' (a v) (a' v)) (s : C) (hs : s * s = n) :
    ‖s‖ = ∏ v, ‖(Q v : C)‖ ^ ((M' : ℤ) * a v - (M : ℤ) * a' v) := by
  have hQn : ∀ v, ‖(Q v : C)‖ ≠ 0 := fun v => norm_ne_zero_iff.mpr (hQ v)
  have hR : 0 ≤ ∏ v, ‖(Q v : C)‖ ^ ((M' : ℤ) * a v - (M : ℤ) * a' v) :=
    Finset.prod_nonneg fun v _ => zpow_nonneg (norm_nonneg _) _
  have hsq : ‖s‖ * ‖s‖ = (∏ v, ‖(Q v : C)‖ ^ ((M' : ℤ) * a v - (M : ℤ) * a' v)) *
      (∏ v, ‖(Q v : C)‖ ^ ((M' : ℤ) * a v - (M : ℤ) * a' v)) := by
    rw [← norm_mul, hs, hn, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [norm_zpow, ← zpow_add₀ (hQn v), idxExp, two_mul]
  first
  | exact (mul_self_inj (norm_nonneg _) hR).1 hsq
  | nlinarith [norm_nonneg s]
end UnitaryThetaMoves
