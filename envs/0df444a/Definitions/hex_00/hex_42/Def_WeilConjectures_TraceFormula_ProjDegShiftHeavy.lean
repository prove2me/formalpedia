-- Prove2me | Definitions.hex_00.hex_42.Def_WeilConjectures_TraceFormula_ProjDegShiftHeavy
-- name    : WeilConjectures_TraceFormula_ProjDegShiftHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:53:48.73536+00:00
-- url     : https://prove2.me/theorems/0042bfb5-76da-58d7-95af-90f0fb0b24d3
-- title:
--   Restriction is bijective if it is on an embedding
-- statement:
--   If every torsion sheaf on $Y$ embeds into a torsion sheaf on which restriction to $Y_0$ is bijective in all degrees, then `Good g` holds (`Good.of_embed`). Here `res g F q` is the restriction map $H^q(Y,F)\to H^q(Y_0,g^*F)$ and `Good g` means it is bijective for every torsion sheaf $F$ and every $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d2.hex_d8.Thm_WeilConjectures_Gabber_bijective_res_of_embed
import Definitions.hex_09.hex_bb.Def_WeilConjectures_Etale_GabberRestrictionHeavy1
import Definitions.hex_57.hex_d0.Def_WeilConjectures_TraceFormula_ProjDegShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction is bijective if it is on an embedding -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Gabber

universe w w' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

variable (T : 𝒜 → Prop)

end WeilConjectures.Gabber

namespace WeilConjectures.TraceFormula.Proj

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale

universe u

theorem Good.of_embed {Y₀ Y : Scheme.{u}} (g : Y₀ ⟶ Y)
    (hE : ∀ F : SmallEtaleAbelianSheaf Y, HenselPair.IsTorsionSheaf F →
      ∃ (G : SmallEtaleAbelianSheaf Y) (m : F ⟶ G), Mono m ∧ HenselPair.IsTorsionSheaf G ∧
        ∀ q, Function.Bijective (GabberAffine.res g G q)) : Good g :=
  fun F hF q ↦ WeilConjectures.Gabber.bijective_res_of_embed (smallEtalePullback g) (GabberAffine.tau g)
    HenselPair.IsTorsionSheaf (fun m _ _ hF' ↦ GabberAffine.isTorsionSheaf_cokernel m hF') hE q F hF

end WeilConjectures.TraceFormula.Proj


