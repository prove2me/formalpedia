-- Prove2me | Definitions.hex_e7.hex_79.Def_P06_IPSPITWitnessModel
-- name    : P06_IPSPITWitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:13:57.397693+00:00
-- url     : https://prove2.me/theorems/e7798923-b3c2-50d9-b6fd-e5ead246df04
-- title:
--   An ordinary IPS certificate parameterized by a polynomial identity instance
-- statement:
--   For A over F₂ in payload variables disjoint from x,Y₁,Y₂, form C=Y₁+Y₂+A·Y₁·(Y₁+x). The zero substitution sets both source slots to zero; the native substitution sets them to x and 1+x while keeping all other variables symbolic.
-- source:
--   P06 research archive, ordinary IPS semantic-degree auditing and PIT; no originality claim.

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

namespace PitAuditDegreeGap

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Coeff := ZMod 2
abbrev Vars := Fin 3 ⊕ ℕ
abbrev R := MvPolynomial Vars Coeff
abbrev Payload := MvPolynomial ℕ Coeff
noncomputable def x : R := MvPolynomial.X (Sum.inl (0 : Fin 3))
noncomputable def y₁ : R := MvPolynomial.X (Sum.inl (1 : Fin 3))
noncomputable def y₂ : R := MvPolynomial.X (Sum.inl (2 : Fin 3))
noncomputable def liftPayload (A : Payload) : R :=
  MvPolynomial.rename (fun n : ℕ => Sum.inr n) A
noncomputable def certificate (A : Payload) : R :=
  y₁ + y₂ + liftPayload A * y₁ * (y₁ + x)
noncomputable def zeroAssignment (i : Vars) : R :=
  if i = Sum.inl 0 then x else
  if i = Sum.inl 1 then 0 else
  if i = Sum.inl 2 then 0 else MvPolynomial.X i
noncomputable def nativeAssignment (i : Vars) : R :=
  if i = Sum.inl 0 then x else
  if i = Sum.inl 1 then x else
  if i = Sum.inl 2 then 1 + x else MvPolynomial.X i
noncomputable def substitute (f : Vars → R) (p : R) : R :=
  MvPolynomial.eval₂ (algebraMap Coeff R) f p
noncomputable def zeroReplay (A : Payload) : R := substitute zeroAssignment (certificate A)
noncomputable def nativeReplay (A : Payload) : R := substitute nativeAssignment (certificate A)

end PitAuditDegreeGap


