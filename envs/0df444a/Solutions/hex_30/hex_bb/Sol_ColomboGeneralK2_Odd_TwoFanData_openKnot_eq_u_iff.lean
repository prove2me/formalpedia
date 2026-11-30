-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.openKnot_eq_u_iff
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:47:52.10935+00:00
-- url     : https://prove2.me/submissions/530cf2c2-0390-4b2d-8cd9-423914e29936

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData

theorem solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    (q : Fin (4 * m - 2)) :
    D.openKnot q = D.u j ↔ q = D.mergeOpenIndex (D.beta j) := by
  have _ := hm
  have hmerge : ∀ r : Fin (2 * m), D.openKnot (D.mergeOpenIndex r) = D.z r := by
    intro r
    unfold TwoFanData.openKnot TwoFanData.mergeOpenIndex
    have hr := r.isLt
    have hm2 := D.hm
    rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
    exact congrArg D.z (Fin.ext (by dsimp; omega))
  constructor
  · intro hq
    unfold TwoFanData.openKnot at hq
    unfold TwoFanData.u at hq
    by_cases h1 : (q : Nat) < m - 1
    · rw [dif_pos h1] at hq
      exfalso
      exact (ne_of_lt (D.leftAnchor_lt (D.beta j))) hq
    · rw [dif_neg h1] at hq
      by_cases h2 : (q : Nat) < 3 * m - 1
      · rw [dif_pos h2] at hq
        have hz := D.z_strict.injective hq
        have hval := congrArg Fin.val hz
        dsimp at hval
        ext
        unfold TwoFanData.mergeOpenIndex
        dsimp
        omega
      · rw [dif_neg h2] at hq
        exfalso
        exact (ne_of_gt (D.lt_rightAnchor (D.beta j))) hq
  · rintro rfl
    unfold TwoFanData.u
    exact hmerge (D.beta j)
