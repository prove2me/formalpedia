-- Prove2me | Definitions.hex_c3.hex_fb.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy2
-- name    : WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:16.082066+00:00
-- url     : https://prove2.me/theorems/c3fbc1ca-f4e7-5352-a58d-61c28115fc8e
-- title:
--   The map from a finite approximation to $g_*\mathcal{LC}_E$ is a monomorphism
-- statement:
--   Let $g:X'\to X$ be quasi-compact and quasi-separated with affine preimages of affine opens. For every set $T$ of global functions on $X'$, `iotaT g T E` is injective on sections over small objects (`iotaT_injective`), hence a monomorphism (`mono_iotaT`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_03.Def_WeilConjectures_Etale_FiniteApproximationChartHeavy
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_sheafG

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map from a finite approximation to $g_*\mathcal{LC}_E$ is a monomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal




universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [QuasiCompact g] [QuasiSeparated g] (T : Set Γ(X', ⊤))
  (E : Ab.{u + 1})

variable (hAff : ∀ W : X.Opens, IsAffineOpen W → IsAffineOpen (g ⁻¹ᵁ W))

include hAff in
lemma iotaT_injective (V : X.Etale) (hV : IsSmallEt V) :
    Function.Injective ((iotaT g T E).hom.app (op V)) := by
  obtain ⟨hVa, W, hW, hVW⟩ := hV
  exact lcComap_mapPB_injective_chart g hW (hAff W hW) (Vs := V.left) V.hom (hV := hVa) hVW T
    (ToType E)

include hAff in
lemma mono_iotaT : Mono (iotaT g T E) :=
  mono_of_injective_small _ fun V hV ↦ iotaT_injective g T E hAff V hV

variable (hsurj : ∀ W : X.Opens, Function.Surjective (resTop g W).hom)

end Iota

attribute [instance] GDatum.isFinite

end WeilConjectures.Etale.EmbedGlobal


