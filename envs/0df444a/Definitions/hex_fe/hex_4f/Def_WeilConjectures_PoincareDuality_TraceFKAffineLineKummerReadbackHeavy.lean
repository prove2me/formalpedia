-- Prove2me | Definitions.hex_fe.hex_4f.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineKummerReadbackHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineKummerReadbackHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:05.004794+00:00
-- url     : https://prove2.me/theorems/fe4fa2bf-3572-5da8-8d89-9beaf5bcd22b
-- title:
--   Compatible roots of unity in an algebra
-- statement:
--   `affineCompatibleRoot`: the image in $A$ of a compatible primitive $\ell^{\nu+1}$-th root of unity of $K$; $\zeta^k-1$ is a unit for $0<k<\ell^{\nu+1}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Definitions.hex_8c.hex_09.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineKummerReadback

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.instNeZeroNatHPowHAddOfNat_readback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatible roots of unity in an algebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

namespace WeilConjectures.PoincareDuality.TraceFK

section

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  (hℓ : (ℓ : K) ≠ 0)
  (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (ν : ℕ)

/-- The image in `A` of a compatible primitive `ℓ^{ν+1}`-th root of unity. -/
abbrev affineCompatibleRoot : A :=
  algebraMap K A ((WeilConjectures.Etale.exists_compatible_roots K hℓ).choose ν)

lemma affineCompatibleRoot_pow :
    affineCompatibleRoot ℓ hℓ A ν ^ (ℓ ^ (ν + 1)) = 1 := by
  change (algebraMap K A ((WeilConjectures.Etale.exists_compatible_roots K hℓ).choose ν)) ^
    (ℓ ^ (ν + 1)) = 1
  rw [← map_pow, ((WeilConjectures.Etale.exists_compatible_roots K hℓ).choose_spec.1 ν).pow_eq_one, map_one]

lemma affineCompatibleRoot_units (k : ℕ) (hk : 0 < k) (hk' : k < ℓ ^ (ν + 1)) :
    IsUnit (affineCompatibleRoot ℓ hℓ A ν ^ k - 1) := by
  have hne : ((WeilConjectures.Etale.exists_compatible_roots K hℓ).choose ν) ^ k - 1 ≠ 0 :=
    sub_ne_zero.2 (fun hz ↦ (Nat.not_dvd_of_pos_of_lt hk hk')
      (((WeilConjectures.Etale.exists_compatible_roots K hℓ).choose_spec.1 ν).dvd_of_pow_eq_one k hz))
  simpa only [affineCompatibleRoot, map_sub, map_pow, map_one] using
    (isUnit_iff_ne_zero.2 hne).map (algebraMap K A)

end
end WeilConjectures.PoincareDuality.TraceFK


