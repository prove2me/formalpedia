-- Prove2me | Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
-- name    : WeilConjectures_Etale_GeomCurveSystems
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:09.608696+00:00
-- url     : https://prove2.me/theorems/0f05234b-f01f-5569-918f-31a2ef2ab45f
-- title:
--   Elements of an algebraic closure of a finite field are fixed by a power of Frobenius
-- statement:
--   Let $k$ be a finite field of characteristic $p$.
--   - Every $a\in\bar k$ satisfies $a^{p^n}=a$ for some $n>0$ (`algebraicClosure_pow_eq_self`).
--   - A prime $\ell\ne p$ is nonzero in $\bar k$ (`natCast_ne_zero_algebraicClosure`).
--   - For $f:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, proper and geometrically integral, the geometric curve $\bar X$ is integral (instance).
-- source:
--   Standard facts on finite fields; auxiliary lemmas of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elements of an algebraic closure of a finite field are fixed by a power of Frobenius -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in

theorem algebraicClosure_pow_eq_self (a : AlgebraicClosure k) :
    ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a := by
  have hint : IsIntegral k a := Algebra.IsIntegral.isIntegral a
  let L := IntermediateField.adjoin k ({a} : Set (AlgebraicClosure k))
  have : FiniteDimensional k L := IntermediateField.adjoin.finiteDimensional hint
  have : Finite L := Module.finite_of_finite k
  have := Fintype.ofFinite L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card L p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨a, IntermediateField.mem_adjoin_simple_self k a⟩ : L)
  rw [hn] at h
  exact congrArg Subtype.val h

include p in
lemma natCast_ne_zero_algebraicClosure {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓp : ℓ ≠ p) :
    (ℓ : AlgebraicClosure k) ≠ 0 := by
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure k) p]
  intro h
  exact hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ.out).1 h).symm

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
  [GeometricallyIntegral f]

/-- The base change of a geometrically integral curve to an algebraic closure is integral. Registered as an instance. -/
instance instIsIntegralGeom : IsIntegral (geom f) := inferInstance

end WeilConjectures.Etale


