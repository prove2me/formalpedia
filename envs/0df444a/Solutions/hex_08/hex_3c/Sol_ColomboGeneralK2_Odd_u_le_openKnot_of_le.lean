-- Prove2me | solution 1 for ColomboGeneralK2.Odd.u_le_openKnot_of_le
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:36.571736+00:00
-- url     : https://prove2.me/submissions/7427f675-5c80-4e30-96b2-a1d92af439b5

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
    {q : Fin (4 * m - 2)} (hq : m - 1 + (D.beta j : Nat) ≤ (q : Nat)) :
    D.u j ≤ D.openKnot q := by
  have _ := hm
  unfold TwoFanData.openKnot TwoFanData.u
  have hA : ¬ (q : Nat) < m - 1 := by omega
  rw [dif_neg hA]
  by_cases hZ : (q : Nat) < 3 * m - 1
  · rw [dif_pos hZ]
    exact D.z_strict.monotone (Fin.mk_le_mk.mpr (by dsimp [TwoFanData.beta] at hq ⊢; omega))
  · rw [dif_neg hZ]
    exact le_of_lt (D.lt_rightAnchor (D.beta j))
