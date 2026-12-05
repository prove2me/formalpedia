-- Prove2me | Definitions.hex_c0.hex_2e.Def_WeilConjectures_Etale_OpenEtaleObjects
-- name    : WeilConjectures_Etale_OpenEtaleObjects
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:38.251252+00:00
-- url     : https://prove2.me/theorems/c02e0734-bb8f-5beb-a891-1a18712f5afc
-- title:
--   Open subschemes as étale objects, and basic opens of a spectrum
-- statement:
--   - `oE O`: an open $O$ of a scheme $X$ as the étale $X$-scheme $O\hookrightarrow X$; `oHom h` the morphism $oE\,O\to oE\,O'$ for $O\le O'$; morphisms into `oE O` are unique, and a morphism `oE O → oE O'` forces $O\le O'$.
--   - `toAway u`: for a ring $S$ and $u\in S$, the morphism of étale $\operatorname{Spec}S$-schemes from the basic open $D(u)$ to $\operatorname{Spec}S[1/u]$ (the canonical isomorphism).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed
import Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Open subschemes as étale objects, and basic opens of a spectrum -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Site

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  [EnoughInjectives (Sheaf J Ab.{u + 1})]

end Site

section Opens

variable {X : Scheme.{u}}

/-- An open subscheme as an object of the small étale site. -/
abbrev oE (O : X.Opens) : X.Etale := MorphismProperty.Over.mk ⊤ O.ι inferInstance

/-- The inclusion of open subschemes as a morphism of étale objects. -/
def oHom {O O' : X.Opens} (h : O ≤ O') : oE O ⟶ oE O' :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h) trivial

lemma oE_hom_ext {O : X.Opens} {Y : X.Etale} (f g : Y ⟶ oE O) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  have hf : f.left ≫ O.ι = Y.hom := MorphismProperty.Over.w f
  have hg : g.left ≫ O.ι = Y.hom := MorphismProperty.Over.w g
  exact (cancel_mono O.ι).1 (hf.trans hg.symm)

lemma le_of_hom {O O' : X.Opens} (f : oE O ⟶ oE O') : O ≤ O' := by
  intro x hx
  have hf : f.left ≫ O'.ι = O.ι := MorphismProperty.Over.w f
  have : O.ι ⟨x, hx⟩ = O'.ι (f.left ⟨x, hx⟩) := by rw [← hf]; rfl
  change x ∈ O'
  rw [show x = O.ι ⟨x, hx⟩ from rfl, this]
  exact (f.left ⟨x, hx⟩).2

end Opens

section Zariski

variable {S : Type u} [CommRing S]

local notation "𝕏" => Torsor.SpecR S

/-- The basic open `D(u)` mapped to `Spec S[1/u]` as étale objects over `Spec S`. -/
def toAway (u : S) : oE (PrimeSpectrum.basicOpen u : (𝕏).Opens) ⟶
    Torsor.obj (Iso.refl 𝕏) (Localization.Away u) :=
  MorphismProperty.Over.homMk (basicOpenIsoSpecAway (R := CommRingCat.of S) u).hom (by
    change _ ≫ Spec.map _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of S) u) trivial

end Zariski

end WeilConjectures.Etale.B7


