-- Prove2me | solution 1 for ColomboGeneralK2.Odd.openKnot_le_s_of_le
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:42.919551+00:00
-- url     : https://prove2.me/submissions/9cab3cf1-ae31-468e-a8fb-3049f323149a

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

theorem solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {q : Fin (4 * m - 2)} (hq : (q : Nat) ≤ m - 1 + (D.alpha j : Nat)) :
    D.openKnot q ≤ D.s j := by
  have _ := hm
  unfold TwoFanData.openKnot TwoFanData.s
  by_cases hA : (q : Nat) < m - 1
  · rw [dif_pos hA]
    exact le_of_lt (D.leftAnchor_lt (D.alpha j))
  · rw [dif_neg hA]
    have hZ : (q : Nat) < 3 * m - 1 := by
      have hja := (D.alpha j).isLt
      omega
    rw [dif_pos hZ]
    exact D.z_strict.monotone (Fin.mk_le_mk.mpr (by dsimp [TwoFanData.alpha] at hq ⊢; omega))
