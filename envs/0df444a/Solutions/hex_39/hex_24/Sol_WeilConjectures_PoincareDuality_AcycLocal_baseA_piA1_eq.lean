-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.baseA_piA1_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:14.231154+00:00
-- url     : https://prove2.me/submissions/fc34ed4c-9208-40b9-951e-5d45a3d50ec7

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.baseA_piA1_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

section Descent

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  {X : Scheme.{0}}
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X)

end Descent

section Radicial

variable {A : Type}
  [CommRing A]
  (B : Type)
  [CommRing B]
  [Algebra A B]
  {K : Type}
  [Field K]
  (K₁ : Type)
  [Field K₁]
  [Algebra K K₁]

end Radicial

section Origin

set_option backward.isDefEq.respectTransparency false in

/-- The base map for the affine line -/
theorem _root_.solution {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A))) : (baseA (piA1 A) a).hom = baseOSh a := by
  have h : baseA (piA1 A) a = CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A) ≫
      (Scheme.ΓSpecIso (.of (Polynomial A))).inv ≫
        colimit.ι (shDiagram a) (Opposite.op (nbhdId a)) := by
    rw [baseA, ← Category.assoc, ← Category.assoc]
    congr 1
    change (Scheme.ΓSpecIso (.of A)).inv ≫ (𝟙 _ ≫ piA1 A).appTop = _
    rw [Category.id_comp, piA1, ← Scheme.ΓSpecIso_inv_naturality]
  rw [h]
  refine RingHom.ext fun r ↦ ?_
  change (colimit.ι (shDiagram a) (Opposite.op (nbhdId a))).hom
      ((Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom (Polynomial.C r)) =
    (colimit.ι (shDiagram a) (Opposite.op (V₀ a).1)).hom
      ((Scheme.Hom.appTop (𝟙 _)).hom ((Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom (Polynomial.C r)))
  rw [Scheme.Hom.id_appTop]
  rfl

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {A : Type}
  [CommRing A]
  [HenselianLocalRing A]
  [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A]
  {K : Type}
  [Field K]
  [IsSepClosed K]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))

end Origin

end WeilConjectures.PoincareDuality.AcycLocal
end

end
