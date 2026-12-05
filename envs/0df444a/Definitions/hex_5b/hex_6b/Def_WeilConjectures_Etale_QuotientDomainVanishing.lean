-- Prove2me | Definitions.hex_5b.hex_6b.Def_WeilConjectures_Etale_QuotientDomainVanishing
-- name    : WeilConjectures_Etale_QuotientDomainVanishing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:24.918311+00:00
-- url     : https://prove2.me/theorems/5b6bf10c-a9f8-51d8-a590-ce746bbb43cc
-- title:
--   The final object of a basic open as a localization
-- statement:
--   For a ring $S$ and $h\in S$, `topToAway h` is the morphism of étale objects over the basic open $D(h)\subseteq\operatorname{Spec}S$ from its final object to $\operatorname{Spec}S[1/h]$, given by the canonical isomorphism $D(h)\cong\operatorname{Spec}S[1/h]$.
-- source:
--   Auxiliary construction of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_56.hex_b9.Def_WeilConjectures_Etale_FiniteEtaleSections
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_2e.hex_30.Def_WeilConjectures_Etale_OpenRestrictionExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The final object of a basic open as a localization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {R K S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K] [CommRing S]


/-- The final étale object of `D(h)` mapped to `Spec S[1/h]` by the canonical isomorphism. -/
def topToAway (h : S) :
    topEtale (bO S h).toScheme ⟶
      Torsor.obj (basicOpenIsoSpecAway (R := CommRingCat.of S) h) (Localization.Away h) :=
  MorphismProperty.Over.homMk (basicOpenIsoSpecAway (R := CommRingCat.of S) h).hom (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ _ = 𝟙 _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp,
      Iso.hom_inv_id]) trivial

end WeilConjectures.Etale.B7


