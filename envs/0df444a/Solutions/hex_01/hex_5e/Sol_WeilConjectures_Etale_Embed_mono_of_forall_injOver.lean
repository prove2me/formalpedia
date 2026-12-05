-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.mono_of_forall_injOver
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:48.684431+00:00
-- url     : https://prove2.me/submissions/6df44e78-bd5b-43bb-93b6-ae6db8cf748f

import Mathlib
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.mono_of_forall_injOver`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Unit

variable {C D E : Type*}
  [Category* C]
  [Category* D]
  [Category* E]

end Unit

variable {X : Scheme.{u}}

/-- A morphism injective on stalks over every point is a monomorphism -/
theorem _root_.solution {G H : SmallEtaleAbelianSheaf X} (φ : G ⟶ H)
    (h : ∀ x : X, InjOver φ x) : Mono φ := by
  have hcons := isConservative_pointSmallEtale_ulift (fun x : X ↦ geomPt X x) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, default, geomPt_default X y⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun x : X ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (geomPt X x)))).FullSubcategory,
      Mono (Φ.obj.sheafFiber (A := Ab.{u + 1}).map φ) := by
    rintro ⟨_, ⟨x⟩⟩
    change Mono ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (geomPt X x))).sheafFiber
      (A := Ab.{u + 1}).map φ)
    rw [mono_map_iff_of_iso (sheafFiberUliftIso _)]
    exact h x _ (geomPt X x) (geomPt_default X x)
  exact (hcons.jointlyReflectMonomorphisms Ab.{u + 1}).mono _

end WeilConjectures.Etale.Embed
end

end
