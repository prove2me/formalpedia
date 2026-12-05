-- Prove2me | Definitions.hex_38.hex_15.Def_FiniteFields_FiniteField_Frobenius
-- name    : FiniteFields_FiniteField_Frobenius
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:22.572991+00:00
-- url     : https://prove2.me/theorems/3815b979-f8d6-5fcc-ac9e-d4281bc44d93
-- title:
--   Arithmetic and geometric Frobenius of a finite field extension
-- statement:
--   For a finite field $k$ of characteristic $p$ and $n\in\mathbb N$, let $k_n$ be the extension of $k$ of degree $n+1$ used in this project.
--   - `arithmeticFrobenius k p n` is the $k$-algebra automorphism $x\mapsto x^{|k|}$ of $k_n$ (Mathlib's Frobenius of the extension).
--   - `geometricFrobenius k p n` is its inverse.
--   - Their $(n+1)$-st powers are the identity, and they are mutually inverse.
-- source:
--   Standard (e.g. Lang, Algebra, Ch. V, §5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_09.hex_cf.Def_FiniteFields_FiniteField_ExtensionComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Arithmetic and geometric Frobenius of a finite field extension -/

noncomputable section

namespace FiniteFields

variable (k : Type) [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

@[simp]
theorem arithmeticFrobenius_pow_apply (n i : ℕ) (x : Extension k p n) :
    (arithmeticFrobenius k p n ^ i) x = x ^ (Nat.card k ^ i) :=
  FiniteField.Extension.frob_iterate_apply k p (n + 1) i

@[simp]
theorem arithmeticFrobenius_pow_extensionDegree (n : ℕ) :
    arithmeticFrobenius k p n ^ (n + 1) = 1 := by
  letI := Fintype.ofFinite (Extension k p n)
  ext x
  rw [arithmeticFrobenius_pow_apply]
  change x ^ (Nat.card k ^ (n + 1)) = x
  rw [← natCard_extension]
  simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card x

noncomputable def geometricFrobenius (n : ℕ) :
    Extension k p n ≃ₐ[k] Extension k p n :=
  (arithmeticFrobenius k p n).symm

theorem geometricFrobenius_arithmeticFrobenius (n : ℕ) (x : Extension k p n) :
    geometricFrobenius k p n (arithmeticFrobenius k p n x) = x :=
  (arithmeticFrobenius k p n).symm_apply_apply x

theorem arithmeticFrobenius_geometricFrobenius (n : ℕ) (x : Extension k p n) :
    arithmeticFrobenius k p n (geometricFrobenius k p n x) = x :=
  (arithmeticFrobenius k p n).apply_symm_apply x

@[simp]
theorem geometricFrobenius_pow_card (n : ℕ) (x : Extension k p n) :
    geometricFrobenius k p n x ^ Nat.card k = x := by
  rw [← arithmeticFrobenius_apply]
  exact arithmeticFrobenius_geometricFrobenius k p n x

@[simp]
theorem geometricFrobenius_pow_extensionDegree (n : ℕ) :
    geometricFrobenius k p n ^ (n + 1) = 1 := by
  change (arithmeticFrobenius k p n)⁻¹ ^ (n + 1) = 1
  calc
    (arithmeticFrobenius k p n)⁻¹ ^ (n + 1) =
      (arithmeticFrobenius k p n ^ (n + 1))⁻¹ :=
      inv_pow (arithmeticFrobenius k p n) (n + 1)
    _ = 1 := by rw [arithmeticFrobenius_pow_extensionDegree, inv_one]

end FiniteFields


