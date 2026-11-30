-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:36:59.106826+00:00
-- url     : https://prove2.me/submissions/89f9fc71-d22e-4808-ab10-4fb2f08a90ce

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Theorems.hex_21.hex_4f.Thm_P2M_Formalism_L2_LocGap_Gal__Q_zero_26f1284fed08
import Theorems.hex_63.hex_42.Thm_P2M_Formalism_L2_LocGap_Gal__Q_one_8226ae6668b9
import Theorems.hex_08.hex_e9.Thm_P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4
import Theorems.hex_a5.hex_45.Thm_P2M_Formalism_L2_LocGap_Gal__Q_pow_eq_one_7f009e52e1b1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}
variable (l)
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (m : ℕ) : IsPrimitiveRoot (ζQ l m) (l ^ m) := by
  cases m with
  | zero =>
    rw [ζQ_zero, pow_zero]
    exact IsPrimitiveRoot.one
  | succ n =>
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow ?_ (ζQ_pow_eq_one l (n + 1))
    have h := ζQ_pow l 1 n
    rw [add_comm 1 n] at h
    rw [h]
    exact ζQ_one l
end Formalism.L2.LocGap.Gal
