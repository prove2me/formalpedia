-- Prove2me | Definitions.hex_88.hex_62.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy2
-- name    : WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:21.042466+00:00
-- url     : https://prove2.me/theorems/88627ce6-8eba-5388-b200-aadab8f078a6
-- title:
--   The map from a subalgebra to the field is a monomorphism of pushforwards
-- statement:
--   For every $A$-subalgebra $B$ of a field $K$, `iotaB E B` is injective on sections over affine étale objects (`iotaB_injective`), hence a monomorphism (`mono_iotaB`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4c.hex_b4.Thm_WeilConjectures_Etale_Embed_lcComap_mapPB_injective
import Theorems.hex_23.hex_6b.Thm_WeilConjectures_Etale_Embed_nonempty_specPres

attribute [local instance] WeilConjectures.Etale.Embed.hasFiniteBiproducts_sheaf'''

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map from a subalgebra to the field is a monomorphism of pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.Embed



universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

variable {Z Y W : Scheme.{u}} (gK : Y ⟶ Z) (π : W ⟶ Z) (h : Y ⟶ W) (hh : h ≫ π = gK)
  (E : Ab.{u + 1})

end Iota

variable {A : Type u} [CommRing A]


attribute [instance] SpecPres.ring SpecPres.alg SpecPres.etale

section Factor

variable {K : Type u} [Field K] [Algebra A K] (E : Ab.{u + 1})

lemma iotaB_injective (B : Subalgebra A K) (V : (Spec (CommRingCat.of A)).Etale)
    [IsAffine V.left] : Function.Injective ((iotaB E B).hom.app (op V)) := by
  obtain ⟨Pv⟩ := WeilConjectures.Etale.Embed.nonempty_specPres V
  apply app_injective_of_iso (iotaB E B).hom Pv.iso
  exact WeilConjectures.Etale.Embed.lcComap_mapPB_injective (C := Pv.C) B

lemma mono_iotaB (B : Subalgebra A K) : Mono (iotaB E B) :=
  mono_of_injective_affine _ fun V hV ↦ by
    have := hV
    exact iotaB_injective E B V

end Factor

end WeilConjectures.Etale.Embed


