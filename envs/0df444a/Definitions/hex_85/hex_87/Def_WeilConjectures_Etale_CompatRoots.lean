-- Prove2me | Definitions.hex_85.hex_87.Def_WeilConjectures_Etale_CompatRoots
-- name    : WeilConjectures_Etale_CompatRoots
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:20.172704+00:00
-- url     : https://prove2.me/theorems/8587e4b8-9dbd-549b-b324-66ac1ee5e941
-- title:
--   A root of a primitive ℓ^(ν+1)-th root of unity of order ℓ is primitive of order ℓ^(ν+2)
-- statement:
--   In an algebraically closed field $K$ and for a prime $\ell$: if $\zeta$ is a primitive $\ell^{\nu+1}$-th root of unity and $\zeta'^{\ell}=\zeta$, then $\zeta'$ is a primitive $\ell^{\nu+2}$-th root of unity. This is the step building compatible systems of roots of unity.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A root of a primitive ℓ^(ν+1)-th root of unity of order ℓ is primitive of order ℓ^(ν+2) -/

namespace WeilConjectures.Etale

variable {K : Type*} [Field K] [IsAlgClosed K] {ℓ : ℕ} [hℓp : Fact ℓ.Prime]

lemma isPrimitiveRoot_of_pow_eq {ν : ℕ} {ζ ζ' : K} (hζ : IsPrimitiveRoot ζ (ℓ ^ (ν + 1)))
    (h : ζ' ^ ℓ = ζ) : IsPrimitiveRoot ζ' (ℓ ^ (ν + 1 + 1)) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime_pow
  · rw [pow_succ', pow_mul, h]
    exact hζ.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hℓp.out.ne_zero)
      (pow_lt_pow_right₀ hℓp.out.one_lt (Nat.lt_succ_self ν))
  · rw [pow_succ', pow_mul, h]
    exact hζ.pow_eq_one

end WeilConjectures.Etale


