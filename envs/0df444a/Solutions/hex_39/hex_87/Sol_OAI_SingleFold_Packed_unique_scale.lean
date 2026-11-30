-- Prove2me | solution 1 for OAI.SingleFold.Packed.unique_scale
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:08:48.441052+00:00
-- url     : https://prove2.me/submissions/9835aca6-3d0d-49bf-ae30-1a3ab1b479b6

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed

open OAI OAI.SingleFold OAI.SingleFold.Packed


theorem solution {L : ℕ} (hL : 0 < L) : ∃! w : ℕ, 2*L < 2^w ∧ 2^w ≤ 4*L := by
  refine ⟨Nat.log 2 L + 2, ⟨?_, ?_⟩, ?_⟩
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) L
    rw [pow_succ] at this ⊢; omega
  · have := Nat.pow_log_le_self 2 hL.ne'
    rw [pow_succ, pow_succ]; omega
  · rintro w ⟨h1, h2⟩
    have a := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) L
    have b := Nat.pow_log_le_self 2 hL.ne'
    have c1 : 2^w < 2^(Nat.log 2 L + 3) := by rw [pow_succ, pow_succ, pow_succ] at *; omega
    have c2 : 2^(Nat.log 2 L + 1) < 2^w := by rw [pow_succ] at *; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (2:ℕ))).1 c1
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (2:ℕ))).1 c2
    omega

