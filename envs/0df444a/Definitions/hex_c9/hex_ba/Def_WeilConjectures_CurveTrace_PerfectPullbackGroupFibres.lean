-- Prove2me | Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
-- name    : WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:43.351067+00:00
-- url     : https://prove2.me/theorems/c9baa77f-dded-5b7e-8526-16b47fd2ba85
-- title:
--   Stalks with group action under pullback
-- statement:
--   `groupFibrePullbackIso`: for $f:X\to Y$ and a geometric point $s$ of $X$, the stalk of $F$ at $f\circ s$ and of $f^{*}F$ at $s$ agree as $\mathbb Z/n[G]$-modules.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks with group action under pullback -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
  (F : SmallEtaleAbelianSheaf Y) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

local instance fibre_additive {T : Scheme.{0}} (t : Spec (.of Ω) ⟶ T) :
    (sf (Scheme.pointSmallEtale t)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Stalks of a sheaf with action and of its pullback agree as group-ring modules. -/
def groupFibrePullbackIso :
    TorsionActions.throughModule (sf (Scheme.pointSmallEtale (s ≫ f))) n F hF ρ ≅
      TorsionActions.throughModule (sf (Scheme.pointSmallEtale s)) n
        ((smallEtalePullback f).obj F) (TorsionActions.mapKilled (smallEtalePullback f) n F hF)
        (TorsionActions.mappedAction (smallEtalePullback f) F ρ) :=
  TorsionActions.throughIso _ _ n F hF ρ (sheafFiberPullbackIso f s) ≪≫
    TorsionActions.compositionIso (smallEtalePullback f) (sf (Scheme.pointSmallEtale s)) n F hF ρ

end WeilConjectures.CurveTrace


