-- Prove2me | Definitions.hex_3f.hex_b6.Def_WeilConjectures_Etale_CrsF2Heavy
-- name    : WeilConjectures_Etale_CrsF2Heavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T12:05:18.335667+00:00
-- url     : https://prove2.me/theorems/3fb61727-1b49-5788-9069-a0f5c2c7fc77
-- title:
--   $R(i,r)_!G[0]\cong r_*i_!G[0]$ for a finite $r$
-- statement:
--   For an open immersion $i$, a finite $r$ and a diagram $G$ of sheaves, `crsFI i r G x` is the isomorphism $R(i,r)_!(G_x[0])\cong(r_*i_!G_x)[0]$: $Rr_*$ of $i_!^+(G_x[0])\cong(i_!G_x)[0]$, then $Rr_*\cong r_*^+$ ($r_*$ is exact), then $r_*^+(F[0])\cong(r_*F)[0]$.\n\n**Formalization Note.** This bundle holds only this isomorphism; the diagram itself is in the bundle `crsF₂`; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_70.hex_0e.Def_WeilConjectures_Etale_CrsF2

attribute [local instance] WeilConjectures.Etale.c13rsDefShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $R(i,r)_!G[0]\cong r_*i_!G[0]$ for a finite $r$ -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb exactPlusSingleNatIso rightDerivedExactNatIso)

local notation "Sp" => DerivedCategory.Plus.singleFunctor



namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The isomorphism `R(i, r)_!(G x [0]) ≅ (r_* i_! G x)[0]` for `r` finite. -/
noncomputable def crsFI {X M Y : Scheme.{0}} (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) :
    ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r).obj x ≅ (crsF₂ i r G).obj x :=
  (derivedPush r).mapIso ((exactPlusSingleNatIso (shriek i) 0).app (G.obj x)) ≪≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).app ((Sp _ 0).obj ((shriek i).obj (G.obj x))) ≪≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).app ((shriek i).obj (G.obj x))

end WeilConjectures.Etale


