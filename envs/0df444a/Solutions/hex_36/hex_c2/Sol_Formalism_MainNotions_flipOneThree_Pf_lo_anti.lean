-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lo_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:50:21.062809+00:00
-- url     : https://prove2.me/submissions/2de0aa20-5fa1-424d-b8cb-32fcb80f7519

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero
import Theorems.hex_67.hex_a4.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_last_ne_zero___9c22d21251e4
import Theorems.hex_10.hex_5b.Thm_Formalism_MainNotions_flipOneThree_Pf_lo_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) (ccl P Q : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (h0 : lam 0 = (P : ℤ) + ccl) (hl : lam (Fin.last m) = -((Q : ℤ) + ccl))
    (hmid : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → |lam i| ≤ ccl) : Antitone (lam - wtPQ m P Q) := by
  have hl0 := last_ne_zero'' m hm
  have hc : (0 : ℤ) ≤ ccl := Nat.cast_nonneg _
  have hab : ∀ k : Fin (m + 1), k ≠ 0 → k ≠ Fin.last m → -(ccl : ℤ) ≤ lam k ∧ lam k ≤ ccl := by
    intro k hk0 hkl
    refine abs_le.mp (hmid k ?_ ?_)
    · exact Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h)
    · have h1 := k.isLt
      have h2 : k.val ≠ m := fun h => hkl (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
  intro i j hij
  rw [lo_apply m ccl P Q lam h0 hl i, lo_apply m ccl P Q lam h0 hl j]
  by_cases hj0 : j = 0
  · have hi0 : i = 0 := le_antisymm (hj0 ▸ hij) (Fin.zero_le _)
    rw [if_pos hj0, if_pos hi0]
  by_cases hil : i = Fin.last m
  · have hjl : j = Fin.last m := le_antisymm (Fin.le_last _) (hil ▸ hij)
    rw [if_neg hj0, if_pos hjl, if_neg (hil ▸ hl0), if_pos hil]
  rw [if_neg hj0]
  by_cases hjl : j = Fin.last m
  · rw [if_pos hjl]
    by_cases hi0 : i = 0
    · rw [if_pos hi0]
      linarith
    · rw [if_neg hi0, if_neg hil]
      linarith [(hab i hi0 hil).1]
  · rw [if_neg hjl]
    by_cases hi0 : i = 0
    · rw [if_pos hi0]
      linarith [(hab j hj0 hjl).2]
    · rw [if_neg hi0, if_neg hil]
      exact hlam hij
end Formalism.MainNotions.flipOneThree.Pf
