-- Prove2me | Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
-- name    : WeilConjectures_Etale_PushIdPlus
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:56:15.524034+00:00
-- url     : https://prove2.me/theorems/685819ff-7625-5197-9edd-d1e0cb79e9ef
-- title:
--   Normalizations $R1_*\cong\mathrm{id}$, $1_!\cong\mathrm{id}$ and the base change map of a model
-- statement:
--   * `pushIdPlus X` is $R(1_X)_*\cong\mathrm{id}$ on $D^+(X)$, and `shriekIdPlus X` is $(1_X)_!^+\cong\mathrm{id}$.\n* For a cartesian square $(v_X,j',j,v_P)$ over an open immersion and a commutative square $v_Pp=p'v$, `lerayShriekBaseChange` is the derived base change map $v^*R(j,p)_!\to R(j',p')_!v_X^*$: the derived base change map of $p$ at $j_!$, followed by $Rp'_*$ of $v_P^*j_!\cong j'_!v_X^*$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, (5.2.2.1), p. 221; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Normalizations $R1_*\cong\mathrm{id}$, $1_!\cong\mathrm{id}$ and the base change map of a model -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb rightDerivedExactNatIso rightDerivedOfNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o3bc5gDefShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `R(𝟙 X)_* ≅ 𝟭` on `D⁺`. -/
def pushIdPlus (X : Scheme.{0}) : derivedPush (𝟙 X) ≅ 𝟭 _ :=
  rightDerivedOfNatIso (smallEtalePushforwardId X) ≪≫
    rightDerivedExactNatIso (𝟭 (SmallEtaleAbelianSheaf X)) ≪≫
    WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso (SmallEtaleAbelianSheaf X)

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `(𝟙 X)_! ≅ 𝟭` on `D⁺`. -/
def shriekIdPlus (X : Scheme.{0}) : pullPlus (shriek (𝟙 X)) ≅ 𝟭 _ :=
  (rightDerivedExactNatIso (shriek (𝟙 X))).symm ≪≫
    rightDerivedOfNatIso (shriekIdIso X) ≪≫
    rightDerivedExactNatIso (𝟭 (SmallEtaleAbelianSheaf X)) ≪≫
    WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso (SmallEtaleAbelianSheaf X)

variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in

/-- The base change map `v^* R(j, p)_! ⟶ R(j', p')_! v_X^*` of a model. -/
def lerayShriekBaseChange (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v) :
    lerayShriekAb j p ⋙ pullPlus (smallEtalePullback v) ⟶
      pullPlus (smallEtalePullback vX) ⋙ lerayShriekAb j' p' :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (pullPlus (shriek j)) (derivedBaseChange wP) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (shriekBaseChangePlus hj).hom (derivedPush p') ≫ (Functor.associator _ _ _).hom

end WeilConjectures.Etale


