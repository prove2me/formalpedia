-- Prove2me | Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
-- name    : WeilConjectures_Etale_HigherDirectImageComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:35.09516+00:00
-- url     : https://prove2.me/theorems/bb12534b-3d5a-5357-beed-a44347307da3
-- title:
--   Restriction maps of the relative cohomology presheaf
-- statement:
--   For a continuous functor $\Phi:\mathcal C'\to\mathcal C$ of sites and an abelian sheaf $G$ on $\mathcal C$, the presheaf $U\mapsto\operatorname{Ext}^q(\mathbb Z[\Phi U],G)$ on $\mathcal C'$ (`relH`) acts on a morphism $g$ by precomposition with the map of free sheaves induced by $\Phi(g)$ (`relH_obj_map_apply`). This complements the published bundle on higher direct images.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps of the relative cohomology presheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

variable {C' : Type (u + 1)} [Category.{u} C'] (Φ : C' ⥤ C)

lemma relH_obj_map_apply (q : ℕ) (G : Sheaf J Ab.{u + 1}) {U U' : C'ᵒᵖ} (g : U ⟶ U')
    (x : Ext (freeSheaf J (Φ.obj U.unop)) G q) :
    ((relH J Φ q).obj G).map g x =
      (Ext.mk₀ ((freeSheafFunctor J).map (Φ.map g.unop))).comp x (zero_add q) := rfl

end Generic

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

end WeilConjectures.Etale


