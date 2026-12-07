-- Prove2me | Definitions.hex_60.hex_df.Def_WeilConjectures_CurveTrace_TwistFiniteConstantExtension
-- name    : WeilConjectures_CurveTrace_TwistFiniteConstantExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:50.964337+00:00
-- url     : https://prove2.me/theorems/60dfaeda-e696-5e34-819d-1ac6c95c96f9
-- title:
--   Finite constant extensions inside an algebraically closed field
-- statement:
--   Let $k$ be a finite field with $q=p^e$ elements and $K\supseteq k$ a field. For $r>0$, `finiteConstantExtension K p e he r` is the intermediate field of the $x\in K$ with $x^{q^r}=x$ (containing $k$); it is finite with $q^r$ elements when $K$ contains them (`finiteConstantExtension_card`).
-- source:
--   Standard (e.g. Lang, Algebra, V, §5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Definitions.hex_9d.hex_5b.Def_WeilConjectures_CurveTrace_TwistFiniteConstantField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite constant extensions inside an algebraically closed field -/

noncomputable section
set_option autoImplicit false
namespace WeilConjectures.CurveTrace.Twist
variable (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {k : Type*} [Field k] [Finite k] [Algebra k K] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

def finiteConstantExtension (r : ℕ) : IntermediateField k K :=
  (finiteConstantSubfield K p (e * r)).toIntermediateField
    (base_mem_finiteConstantSubfield K p e he r)

include he in
theorem finiteField_card_exponent_pos : 0 < e := by
  letI : Fintype k := Fintype.ofFinite k
  have h : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  by_contra he'
  have he0 : e = 0 := by omega
  rw [he, he0, pow_zero] at h
  exact (lt_irrefl 1) h

theorem finiteConstantExtension_finite (r : ℕ) (hr : 0 < r) : Finite (finiteConstantExtension K p e he r) :=
  finiteConstantSubfield_finite K p (e * r) (Nat.mul_pos (finiteField_card_exponent_pos p e he) hr)

theorem finiteConstantExtension_card (r : ℕ) (hr : 0 < r) :
    Nat.card (finiteConstantExtension K p e he r) = (Nat.card k) ^ r := by
  have h := finiteConstantSubfield_card K p (e * r) (Nat.mul_pos (finiteField_card_exponent_pos p e he) hr)
  exact h.trans (by rw [pow_mul, he])

theorem finiteConstantExtension_pow (r : ℕ) (x : finiteConstantExtension K p e he r) :
    (x : K) ^ (Nat.card k) ^ r = x := by
  rw [he, ← pow_mul]
  exact (mem_finiteConstantSubfield K p (e * r) x).1 x.property
end WeilConjectures.CurveTrace.Twist


