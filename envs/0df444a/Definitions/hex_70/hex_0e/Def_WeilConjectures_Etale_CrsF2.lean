-- Prove2me | Definitions.hex_70.hex_0e.Def_WeilConjectures_Etale_CrsF2
-- name    : WeilConjectures_Etale_CrsF2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:29:57.311255+00:00
-- url     : https://prove2.me/theorems/700ed47d-e011-51b7-a3db-a9aa15a89887
-- title:
--   The complex $r_*i_!G[0]$ of a diagram of sheaves
-- statement:
--   For an open immersion $i:X\to M$, a morphism $r:M\to Y$ and a diagram $G$ of abelian sheaves on $X$, `crsF₂ i r G` is the diagram $x\mapsto (r_*i_!G_x)[0]$ in $D^+(Y)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_e6.Def_WeilConjectures_Etale_LerayShriekLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The complex $r_*i_!G[0]$ of a diagram of sheaves -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale





local notation "Sp" => DerivedCategory.Plus.singleFunctor



namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance c13rsDefShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

/-- The diagram `x ↦ (r_* i_! G x)[0]` in `D⁺(Y)`. -/
noncomputable def crsF₂ {X M Y : Scheme.{0}} (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) {D : Type*}
    [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf Y) :=
  (G ⋙ (shriek i ⋙ smallEtalePushforward r)) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)

end WeilConjectures.Etale


