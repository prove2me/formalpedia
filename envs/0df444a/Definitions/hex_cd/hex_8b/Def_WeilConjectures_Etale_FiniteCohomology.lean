-- Prove2me | Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
-- name    : WeilConjectures_Etale_FiniteCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:46:36.681012+00:00
-- url     : https://prove2.me/theorems/cd8b2081-12da-535b-9e5b-da8914382b7f
-- title:
--   Cohomology of a pushforward along a finite morphism, as a map
-- statement:
--   For a finite morphism $f:Y\to X$ (universe $u$), an abelian sheaf $G$ on $Y_{ét}$ and $n\ge 0$, `HFinite f G n` is the additive map $H^n(X_{ét},f_*G)\to H^n(Y_{ét},G)$ obtained from the adjunction $f^{*}\dashv f_*$ and the identification $f^{*}\mathbb Z\cong\mathbb Z$ of constant sheaves. Its bijectivity is in the heavy companion.
-- source:
--   Exactness of finite pushforward; auxiliary construction of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_e2.hex_f3.Def_WeilConjectures_Etale_FinitePushforwardExact
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of a pushforward along a finite morphism, as a map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]

/-- The map `H^n(X, f_* G) → H^n(Y, G)` for a finite morphism `f`. -/
def HFinite (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    SmallEtaleCohomology X ((smallEtalePushforward f).obj G) n →+ SmallEtaleCohomology Y G n :=
  (AddMonoidHom.mk' (fun e : Ext _ G n ↦
      (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift ℤ))).inv).comp e (zero_add n))
    (fun a b ↦ by simp [Ext.comp_add])).comp
    (extAdj (smallEtalePullbackPushforwardAdjunction f) _ G n)

end WeilConjectures.Etale


