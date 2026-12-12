-- Prove2me | solution 1 for MatroidHStarCore.affine_signed_preservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:32:31.66103+00:00
-- url     : https://prove2.me/submissions/b3495689-18a5-4e11-a007-6aefdcd30d83

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (sgn a b : Int) (lam lamMax : Nat)
    (hle : lam ≤ lamMax)
    (h0 : 0 < sgn * a)
    (hmax : 0 < sgn * (a - (lamMax : Int) * b)) :
    0 < sgn * (a - (lam : Int) * b) := by
  have h : (lam : Int) ≤ lamMax := by exact_mod_cast hle
  have e1 : sgn * (a - (lam : Int) * b) = sgn * a - (lam : Int) * (sgn * b) := by ring
  have e2 : sgn * (a - (lamMax : Int) * b) = sgn * a - (lamMax : Int) * (sgn * b) := by ring
  rw [e2] at hmax
  rw [e1]
  have l0 : (0:Int) ≤ lam := by positivity
  rcases le_total 0 (sgn * b) with hb | hb
  · nlinarith
  · nlinarith
