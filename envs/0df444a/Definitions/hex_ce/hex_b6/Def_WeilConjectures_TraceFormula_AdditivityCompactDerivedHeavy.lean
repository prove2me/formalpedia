-- Prove2me | Definitions.hex_ce.hex_b6.Def_WeilConjectures_TraceFormula_AdditivityCompactDerivedHeavy
-- name    : WeilConjectures_TraceFormula_AdditivityCompactDerivedHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:22.581055+00:00
-- url     : https://prove2.me/theorems/ceb61c4f-bbaf-5eca-8ca2-66c2e413c4e6
-- title:
--   Cohomology of an extension by zero pulled back along a proper map, under fibre vanishing
-- statement:
--   Let $p:X'\to X$ be a morphism and $L$ a locally closed subscheme $W\subset X$ (`LocClosed`, see `AdditivityLocClosed`), with base changes $p_Z, p_W$ of $p$ over $Z$ and $W$, and assume $p_W$ is an isomorphism (`IsIso (bcW L p)`). For a sheaf $G'$ on $p^{-1}(W)$ satisfying `ShriekFibreVanish` (all higher direct images of its extension by zero vanish at the geometric points of $T$):
--   - `derivedPushShriekIso`: $Rp_*$ of the extension by zero of $G'$ to $X'$ is the derived extension by zero of $p_{W*}G'$;
--   - `HcCompactIso`: consequently $H^q(X',\,\mathrm{ext}_0 G')\cong H^q_c$-type group `L.Hc q` of $p_{W*}G'$ for every $q\in\mathbb Z$.
--
--   This is the companion of `AdditivityCompactDerived` holding the two isomorphisms that use the fibre-vanishing results of `AdditivityCompactSheaf`.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (if $R^qf_*F=0$ for $q>0$ then $H^p(C,F)=H^p(D,f_*F)$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_10.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy5
import Definitions.hex_69.hex_9b.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy6
import Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of an extension by zero pulled back along a proper map, under fibre vanishing -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Compact

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X) [IsIso (bcW L p)]

variable {p L} in

/-- Under `ShriekFibreVanish`, the derived pushforward of the extension by zero of `G'` is the derived extension by zero of its pushforward to `W`. -/
def derivedPushShriekIso {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))}
    (h : ShriekFibreVanish p L G') :
    (derivedPush p).obj (single (extZeroPull' p L G')) ≅
      L.extPlus.obj (single ((smallEtalePushforward (bcW L p)).obj G')) :=
  derivedPushSingleIso p _ (higherDirectImage_shriek_isZero h) ≪≫
    singleMapIso (pushforwardShriekIso h) ≪≫ (extPlusSingleIso L _).symm

variable {p L} in

/-- Under `ShriekFibreVanish`, the hypercohomology of the extension by zero of `G'` on `X'` agrees with `L.Hc q` of its pushforward to `W`. -/
def HcCompactIso {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))}
    (h : ShriekFibreVanish p L G') (q : ℤ) :
    HH X' q (single (extZeroPull' p L G')) ≅
      L.Hc q (single ((smallEtalePushforward (bcW L p)).obj G')) :=
  (lerayIsoCx p q (single (extZeroPull' p L G'))).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor Ab.{1} q).mapIso
      ((CompactSupportModel.derivedGlobalSections (X := X)).mapIso (derivedPushShriekIso h))

end Compact

end WeilConjectures.TraceFormula.Additivity


