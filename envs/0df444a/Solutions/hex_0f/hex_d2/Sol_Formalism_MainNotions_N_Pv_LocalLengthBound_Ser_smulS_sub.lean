-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:47:18.326738+00:00
-- url     : https://prove2.me/submissions/590ecdc9-4f55-451e-94e0-7f793e92b7d5

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Theorems.hex_f5.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_eq_sum
import Theorems.hex_5e.hex_e1.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
private theorem exists_nat_gt_int_sub (k m : ℤ) : ∃ N : ℕ, k - m < N := by
  first
  | exact exists_nat_gt (k - m)
  | exact ⟨(k - m).toNat + 1, by omega⟩
  | exact ⟨(k - m).toNat + 1, by have := Int.self_le_toNat (k - m); omega⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
end
end

set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
theorem _root_.solution {m : ℤ} {f f' : ℤ → V} (hf : LB m f) (hf' : LB m f') (g : PowerSeries LL) :
    smulS g (f - f') = smulS g f - smulS g f' := by
  funext k
  obtain ⟨N, hN⟩ := exists_nat_gt_int_sub k m
  rw [Pi.sub_apply, smulS_eq_sum (LB_sub hf hf') g k N hN,
    smulS_eq_sum hf g k N hN, smulS_eq_sum hf' g k N hN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, smul_sub]
end Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
