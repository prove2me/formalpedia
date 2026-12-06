-- Prove2me | Definitions.hex_14.hex_87.Def_SscOriginalBudget
-- name    : SscOriginalBudget
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:20.216233+00:00
-- url     : https://prove2.me/theorems/14872383-ce93-530d-9fc5-c70f9dcc626b
-- title:
--   Normalize the original evaluation cost
-- statement:
--   Absorb entry-evaluator polynomial overhead into a uniform exponent while preserving its separate exponential time factor.

import Definitions.hex_85.hex_19.Def_SscWorkflowBracket
import Definitions.hex_c4.hex_a0.Def_SscOriginalValue

namespace Ssc.D1.OriginalBudget

open WordCode.Resources StackCode.Workflow

def room (p B Z : ℕ) := 35*(B+1)+(19*(B^p+B+1)+B^p+8*Z+12)+2

def maximum (p e B : ℕ) := room p B B+(room p B B)^e+B^p+11*B+20

theorem polynomial (p e : ℕ) : ∃ D : ℕ,∀ B,2≤B → maximum p e B≤B^D := by
  let N := Bound.size
  let C := Bound.const
  let X := Bracket.powerOf N p
  let local_ := Bound.add (.add (.add (.mul (C 19) (.add (.add X N) (C 1))) X) (.mul (C 8) N)) (C 12)
  let W := Bound.add (.add (.mul (C 35) (.add N (C 1))) local_) (C 2)
  let S := Bound.add (.add (.add (.add W (Bracket.powerOf W e)) X) (.mul (C 11) N)) (C 20)
  obtain ⟨D,b⟩ := S.power
  exact ⟨D,fun B big=>by simpa only [S,W,local_,C,X,N,maximum,room,Bound.eval,Bracket.powerOfEval] using b B big⟩

theorem nativeBound {Z b s A W t : ℕ} (cost : (t:ℝ)≤(Z:ℝ)^b*(2:ℝ)^((A:ℝ)*(s:ℝ)^(9/10:ℝ)))
    (exponent : (A:ℝ)*(s:ℝ)^(9/10:ℝ)≤(W:ℝ)) : t≤Z^b*2^W := by
  have h := cost.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent) (by positivity))
  rw [Real.rpow_natCast] at h; exact_mod_cast h

theorem bounds {p e B Z W t n : ℕ} (input : Z≤B) (time_ : t≤Z*2^W)
    (steps : n≤B^p+4*t+7*Z+(room p B Z)^e+16) :
    room p B Z+(room p B Z)^e+1≤maximum p e B ∧ n≤maximum p e B*2^W := by
  have small : room p B Z≤room p B B := by unfold room; omega
  have power := Nat.pow_le_pow_left small e
  have tv : t≤B*2^W := time_.trans (Nat.mul_le_mul_right _ input)
  let overhead := B^p+7*B+(room p B B)^e+16
  have cost : n≤(4*B)*2^W+overhead := by
    have h := Nat.mul_le_mul_left 4 tv; rw [←Nat.mul_assoc] at h; dsimp only [overhead]; omega
  have cover : 4*B+overhead≤maximum p e B := by unfold maximum; dsimp only [overhead]; omega
  refine ⟨by unfold maximum; omega,cost.trans ?_⟩
  have enough : overhead≤overhead*2^W := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left overhead (Nat.one_le_two_pow (n:=W))
  calc
    _ ≤ 4*B*2^W+overhead*2^W := Nat.add_le_add_left enough _
    _ = (4*B+overhead)*2^W := (Nat.add_mul ..).symm
    _ ≤ maximum p e B*2^W := Nat.mul_le_mul_right _ cover

end Ssc.D1.OriginalBudget


