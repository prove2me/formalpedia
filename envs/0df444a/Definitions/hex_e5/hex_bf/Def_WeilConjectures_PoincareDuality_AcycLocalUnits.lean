-- Prove2me | Definitions.hex_e5.hex_bf.Def_WeilConjectures_PoincareDuality_AcycLocalUnits
-- name    : WeilConjectures_PoincareDuality_AcycLocalUnits
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:32:59.111119+00:00
-- url     : https://prove2.me/theorems/e5bfea83-a38a-5e08-a552-b1cd5232bb28
-- title:
--   Ind-étale models over algebras of finite type
-- statement:
--   `IndModel B`: $B$ is noetherian and ind-étale over an algebra of finite type over a field.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_ac.hex_04.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ind-étale models over algebras of finite type -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section Descent

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X)

end Descent

section Radicial

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

end Radicial

section Origin

/-- `B` is noetherian and ind-étale over an algebra of finite type over a field. -/
def IndModel (B : Type) [CommRing B] : Prop :=
  IsNoetherianRing B ∧ ∃ (k : Type) (_ : Field k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (_ : Algebra.FiniteType k R) (_ : Algebra R B), IndEtale R B

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

end Origin

end WeilConjectures.PoincareDuality.AcycLocal


