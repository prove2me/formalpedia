-- Prove2me | Definitions.hex_28.hex_c5.Def_WeilConjectures_Etale_LerayModelTower_RecOn
-- name    : WeilConjectures_Etale_LerayModelTower_RecOn
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:06:25.058817+00:00
-- url     : https://prove2.me/theorems/28c5ad1e-35bf-5cc5-85a9-16c3043a15ae
-- title:
--   Model towers for two composable maps
-- statement:
--   For a model $(j,p)$ of $X\to S$, a model $(i_3,r_3)$ of $Y_2\to S$ and maps $f_1:X\to Y_1$, $f_2:Y_1\to Y_2$, a `LerayModelTower` consists of a model $(u_2,b_2)$ of $f_2$ over $(i_3,r_3)$ with $b_2$, $b_2r_3$ locally projective, and a compactification graph $G_1$ of $(j,p)$ and $(u_2,b_2r_3)$ along $f_1$ with $G_1.b\,b_2$ locally projective.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.2.6, p. 193, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Model towers for two composable maps -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayCompactificationGraph)

namespace WeilConjectures.Etale

/-- A model `(u₂, b₂)` of `f₂` compatible with the model of `Y₂`, with locally projective proper parts, and a compactification graph of the models of `X` and `Y₁` along `f₁`. -/
structure LerayModelTower {K : Type} [Field K] {X Y₁ Y₂ S P M₃ : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) (p : P ⟶ S) (i₃ : Y₂ ⟶ M₃) (r₃ : M₃ ⟶ S)
    (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂) where
  T₂ : Scheme.{0}
  u₂ : Y₁ ⟶ T₂
  b₂ : T₂ ⟶ M₃
  [open_u₂ : IsOpenImmersion u₂]
  [proper_b₂ : IsProper b₂]
  right₂ : u₂ ≫ b₂ = f₂ ≫ i₃
  b₂Projective : LocallyProjective K b₂
  b₂r₃Projective : LocallyProjective K (b₂ ≫ r₃)
  G₁ : LerayCompactificationGraph w j p u₂ (b₂ ≫ r₃) f₁
  βb₂Projective : LocallyProjective K (G₁.b ≫ b₂)

attribute [instance] LerayModelTower.open_u₂ LerayModelTower.proper_b₂

end WeilConjectures.Etale


