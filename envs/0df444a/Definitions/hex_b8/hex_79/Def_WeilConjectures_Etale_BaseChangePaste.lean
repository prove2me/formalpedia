-- Prove2me | Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
-- name    : WeilConjectures_Etale_BaseChangePaste
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:26.158554+00:00
-- url     : https://prove2.me/theorems/b879e294-e4c1-575d-bada-adb2cdc1ba35
-- title:
--   Components of the pushforward of a morphism of étale abelian sheaves
-- statement:
--   For a morphism of schemes $f:X\to Y$ (universe $0$), a morphism $\varphi:F\to G$ of abelian sheaves on the small étale site of $X$ and an étale $Y$-scheme $V$, the component of $f_*\varphi$ at $V$ is the component of $\varphi$ at the base change $V\times_YX$ (`push_map_app`, true by definition).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

section
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem push_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (V : (SmallEtaleSite Y)ᵒᵖ) :
    ((smallEtalePushforward f).map φ).hom.app V = φ.hom.app (op ((smallEtaleBaseChange f).obj V.unop)) := rfl
end

variable {X X' X'' Y Y' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

end WeilConjectures.Etale


