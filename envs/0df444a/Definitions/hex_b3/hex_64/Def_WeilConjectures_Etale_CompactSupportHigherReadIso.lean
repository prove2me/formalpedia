-- Prove2me | Definitions.hex_b3.hex_64.Def_WeilConjectures_Etale_CompactSupportHigherReadIso
-- name    : WeilConjectures_Etale_CompactSupportHigherReadIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:40.690983+00:00
-- url     : https://prove2.me/theorems/b364ee05-060e-5369-96d9-1ff60a3fd643
-- title:
--   $H^q\big(R\bar f_*(j_!F)\big)\cong R^q\bar f_*(j_!F)$
-- statement:
--   Let $j:U\to P$ be an open immersion and $\bar f:P\to S$ a morphism of schemes. `compactSupportHigherReadIso j fbar q` is a natural isomorphism, for abelian sheaves $F$ on $U$, between the $q$-th cohomology sheaf of the right derived pushforward $R\bar f_*(j_!F)$ (computed in $D^+$) and the higher direct image $R^q\bar f_*(j_!F)$ (`RfShriek.higher j fbar q`).
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.1.8 and (5.1.8.3), PDF p. 224. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^q\big(R\bar f_*(j_!F)\big)\cong R^q\bar f_*(j_!F)$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The `q`-th cohomology of `R f̄_* (j_! F)` is naturally the higher direct image `R^q f̄_* (j_! F)`. -/
def WeilConjectures.Etale.compactSupportHigherReadIso
    {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (fbar : P ⟶ S) (q : ℕ) :
    shriek j ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0 ⋙
        (smallEtalePushforward fbar).rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (q : ℤ) ≅
      RfShriek.higher j fbar q := by
  exact Functor.isoWhiskerLeft (shriek j)
    (WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso
        (smallEtalePushforward fbar) q ≪≫
      (WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso
        fbar q).symm)


