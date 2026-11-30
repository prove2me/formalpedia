-- Prove2me | solution 1 for HlawkaTrial.signed_iff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:21:23.783267+00:00
-- url     : https://prove2.me/submissions/138576c4-5ece-4043-a373-0daf641f9ae8

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

namespace HlawkaSchatten

variable {E : Type*} [Add E]

/-- The triangle-inequality deficit of a size functional at two vectors. -/
def pairGap (size : E → ℝ) (x y : E) : ℝ :=
  size x + size y - size (x + y)

/-- The triangle-inequality deficit of a size functional at three vectors. -/
def tripleGap (size : E → ℝ) (x y z : E) : ℝ :=
  size x + size y + size z - size (x + y + z)

/-- The sum of all three pair deficits associated to a triple. -/
def pairGapSum (size : E → ℝ) (x y z : E) : ℝ :=
  pairGap size x y + pairGap size x z + pairGap size y z

/-- A size functional satisfies the three-vector Hlawka inequality with constant `C`. -/
def HasHlawkaConstant (size : E → ℝ) (C : ℝ) : Prop :=
  ∀ x y z, tripleGap size x y z ≤ C * pairGapSum size x y z







end HlawkaSchatten
namespace HlawkaTrial
open HlawkaSchatten

def Signed {V : Type*} [AddCommGroup V] (N : V → ℝ) : Prop := ∀ a b c,
  2 * (N a + N b + N c) ≤ N (a+b+c) + N (a+b-c) + N (a-b+c) + N (-a+b+c)

theorem checked_signed_iff {V : Type*} [AddCommGroup V] (N : V → ℝ)
    (double : ∀ x, N (x+x) = 2*N x) : HasHlawkaConstant N 1 ↔ Signed N := by
  constructor
  · intro h a b c
    have ht := h (a+b-c) (a-b+c) (-a+b+c)
    simp only [tripleGap, pairGapSum, pairGap, one_mul] at ht
    rw [show a+b-c+(a-b+c)+(-a+b+c)=a+b+c by abel,
        show a+b-c+(a-b+c)=a+a by abel, show a+b-c+(-a+b+c)=b+b by abel,
        show a-b+c+(-a+b+c)=c+c by abel, double, double, double] at ht
    linarith
  · intro h x y z
    have ht := h (x+y) (x+z) (y+z)
    rw [show x+y+(x+z)+(y+z)=(x+y+z)+(x+y+z) by abel,
        show x+y+(x+z)-(y+z)=x+x by abel, show x+y-(x+z)+(y+z)=y+y by abel,
        show -(x+y)+(x+z)+(y+z)=z+z by abel, double, double, double, double] at ht
    simp only [tripleGap, pairGapSum, pairGap, one_mul]
    linarith

end HlawkaTrial

theorem solution {V : Type*} [AddCommGroup V]
    (N : V → ℝ) (double : ∀ x, N (x+x) = 2*N x) :
    let pair := fun x y : V => N x + N y - N (x+y)
    (∀ x y z, N x + N y + N z - N (x+y+z) ≤ 1 * (pair x y + pair x z + pair y z)) ↔
    (∀ a b c, 2 * (N a + N b + N c) ≤ N (a+b+c) + N (a+b-c) + N (a-b+c) + N (-a+b+c)) := by
  exact HlawkaTrial.checked_signed_iff N double
