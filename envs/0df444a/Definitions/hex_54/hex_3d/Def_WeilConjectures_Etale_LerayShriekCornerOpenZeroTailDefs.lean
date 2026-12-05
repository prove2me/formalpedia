-- Prove2me | Definitions.hex_54.hex_3d.Def_WeilConjectures_Etale_LerayShriekCornerOpenZeroTailDefs
-- name    : WeilConjectures_Etale_LerayShriekCornerOpenZeroTailDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:29:32.598314+00:00
-- url     : https://prove2.me/theorems/543d3252-d2bd-51ea-93f4-8b81404a066e
-- title:
--   $R(\iota,1)_!G[0]\cong\iota_!G[0]$ for an open immersion
-- statement:
--   For an open immersion $\iota:X\to Y$ and a diagram $G$ of sheaves on $X$: `r2cF₂ ι G` is the diagram $x\mapsto(\iota_!G_x)[0]$ in $D^+(Y)$, and `r2cFI ι G x` is the isomorphism $R(\iota,1_Y)_!(G_x[0])\cong(\iota_!G_x)[0]$ (through $R1_*\cong\mathrm{id}$ and $\iota_!^+(G_x[0])\cong(\iota_!G_x)[0]$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_e6.Def_WeilConjectures_Etale_LerayShriekLevels
import Definitions.hex_21.hex_89.Def_WeilConjectures_Etale_PullPlusShriekCompSingleDefs
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $R(\iota,1)_!G[0]\cong\iota_!G[0]$ for an open immersion -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb exactPlusSingleNatIso)

local notation "Sp" => DerivedCategory.Plus.singleFunctor



namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance r2cShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in

/-- The diagram `x ↦ (ι_! G x)[0]` in `D⁺(Y)`. -/
noncomputable def r2cF₂ {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf Y) :=
  (G ⋙ shriek ι) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `R(ι, 𝟙)_!(G x [0]) ≅ (ι_! G x)[0]`. -/
noncomputable def r2cFI {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) :
    ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y)).obj x ≅ (r2cF₂ ι G).obj x :=
  (pushIdPlus Y).app ((pullPlus (shriek ι)).obj ((Sp (SmallEtaleAbelianSheaf X) 0).obj (G.obj x))) ≪≫
    (exactPlusSingleNatIso (shriek ι) 0).app (G.obj x)

end WeilConjectures.Etale


