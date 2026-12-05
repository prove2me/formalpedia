-- Prove2me | Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
-- name    : WeilConjectures_CurveTrace_ShriekCartesianPaste
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:49:55.156148+00:00
-- url     : https://prove2.me/theorems/90fffe7e-9b6c-5d1d-84fa-537f361917d5
-- title:
--   Components of the restriction isomorphism for a cartesian square of étale morphisms
-- statement:
--   Let $j:U\to X$ be étale, $f:Y\to X$ a morphism of schemes (universe $0$), and $P=U\times_XY$ with projections $p:P\to U$ and $j':P\to Y$ ($j'$ étale). For an abelian sheaf $G$ on the small étale site of $Y$ and an étale $U$-scheme $W$, the component at $W$ of the isomorphism `restrCartesianPushforwardIso` (restriction to $U$ of $f_*G$ against $p_*$ of the restriction of $G$ to $P$) is the restriction map of $G$ along the comparison of étale sites `shriekCartesianSiteIso` (`restrCart_hom_app`, true by definition).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

theorem restrCart_hom_app (G : SmallEtaleAbelianSheaf Y) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restrCartesianPushforwardIso j f p j' H).hom.app G).hom.app W =
      G.obj.map ((shriekCartesianSiteIso j f p j' H).hom.app W.unop).op := rfl

end

variable {U X Y₁ Y₂ P₁ P₂ : Scheme.{0}} {j : U ⟶ X} [Etale j] {f₂ : Y₂ ⟶ X} {p₂ : P₂ ⟶ U}
  {j₂ : P₂ ⟶ Y₂} [Etale j₂] (H₂ : IsPullback p₂ j₂ j f₂) {f₁ : Y₁ ⟶ Y₂} {p₁ : P₁ ⟶ P₂}
  {j₁ : P₁ ⟶ Y₁} [Etale j₁] (H₁ : IsPullback p₁ j₁ j₂ f₁)

end WeilConjectures.CurveTrace.ParallelComponents.Pasting


