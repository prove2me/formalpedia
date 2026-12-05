-- Prove2me | Definitions.hex_8c.hex_09.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineKummerReadback
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineKummerReadback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:29.675011+00:00
-- url     : https://prove2.me/theorems/8c0971ef-8695-5c3c-8c50-0ef43dca67ae
-- title:
--   The level is a unit on the projective line
-- statement:
--   $\ell^{\nu+1}$ is a unit in $\Gamma(\mathbb P^1_A)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_45.hex_c0.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigher
import Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The level is a unit on the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

namespace WeilConjectures.PoincareDuality.TraceFK

section

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  (hℓ : (ℓ : K) ≠ 0)
  (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (ν : ℕ)

local instance instNeZeroNatHPowHAddOfNat_readback : NeZero (ℓ ^ (ν + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

include hℓ in
lemma affineLevelGlobalUnit : IsUnit ((ℓ ^ (ν + 1) : ℕ) : Γ(P1 A, ⊤)) :=
  isUnit_natCast (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (ℓ ^ (ν + 1)) (natCast_pow_ne_zero ℓ hℓ _)

end
end WeilConjectures.PoincareDuality.TraceFK


