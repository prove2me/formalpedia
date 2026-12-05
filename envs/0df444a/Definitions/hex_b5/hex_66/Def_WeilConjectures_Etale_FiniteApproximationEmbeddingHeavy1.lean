-- Prove2me | Definitions.hex_b5.hex_66.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy1
-- name    : WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:31.780634+00:00
-- url     : https://prove2.me/theorems/b5662d36-1c5b-5b1f-8b81-930d99c64479
-- title:
--   Sections of $g_*\mathcal{LC}_E$ over small objects come from finite approximations
-- statement:
--   Let $g:X'\to X$ be quasi-compact and quasi-separated with affine preimages of affine opens and surjective restrictions to global sections. For a small étale object $V$ and a section $t$ of $g_*\mathcal{LC}_E$ over $V$, there is a finite set $T_0$ of global functions on $X'$ such that $t$ lies in the image of `iotaT g T E` for every $T\supseteq T_0$ (`exists_finset_mem_range_iotaT`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_fc.hex_fc.Thm_WeilConjectures_Etale_EmbedGlobal_exists_finset_lcComap_chart
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_sheafG

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of $g_*\mathcal{LC}_E$ over small objects come from finite approximations -/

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

variable (hsurj : ∀ W : X.Opens, Function.Surjective (resTop g W).hom)

include hAff hsurj in

lemma exists_finset_mem_range_iotaT (V : X.Etale) (hV : IsSmallEt V)
    (t : ToType (((smallEtalePushforward g).obj (LocConstU.LC (X := X') E)).obj.obj (op V))) :
    ∃ T₀ : Finset Γ(X', ⊤), ∀ T : Set Γ(X', ⊤), (↑T₀ : Set Γ(X', ⊤)) ⊆ T →
      ∃ u, (iotaT g T E).hom.app (op V) u = t := by
  classical
  obtain ⟨hVa, W, hW, hVW⟩ := hV
  obtain ⟨S, hSi, H⟩ := WeilConjectures.Etale.EmbedGlobal.exists_finset_lcComap_chart g hW (hAff W hW) (Vs := V.left) V.hom
    (hV := hVa) hVW (ToType E) t
  choose pre hpre using hsurj W
  refine ⟨S.image pre, fun T hT ↦ ?_⟩
  refine H T fun s hs ↦ ?_
  let _ := (g.app W).hom.toAlgebra
  refine subset_subA ⟨pre s, hT (Finset.mem_image_of_mem _ hs), hpre s⟩ (hSi s hs)

end Iota

attribute [instance] GDatum.isFinite

end WeilConjectures.Etale.EmbedGlobal


