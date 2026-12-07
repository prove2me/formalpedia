-- Prove2me | Definitions.hex_6f.hex_35.Def_WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange
-- name    : WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:24:56.260688+00:00
-- url     : https://prove2.me/theorems/6f35bc00-f591-5270-b475-fbe96a6436ba
-- title:
--   The exchange morphism between extension by zero and direct image
-- statement:
--   Consider a cartesian square of schemes $P=X\times_YV$ with open immersions $j_P:P\to X$, $j_V:V\to Y$, morphisms $r:P\to V$, $g:X\to Y$, and an open immersion $j:U\to P$. On bounded-below derived categories of abelian étale sheaves write $\Phi_{j,r}=Rr_*\circ j_!$.
--
--   - `openProperRestrictIso`: the restriction to $V$ of $Rg_*(j_P\circ j)_!$ is isomorphic to $Rr_*j_!$;
--   - `openProperExchange`: the exchange morphism $j_{V!}\,Rr_*\,j_!\to Rg_*\,(j_P\circ j)_!$ (precomposed with any functor $E$ into $D^+(U)$), obtained from this isomorphism through the adjunction $j_{V!}\dashv j_V^*$;
--   - `adjunctionExchange`: the categorical construction behind it, for an adjunction $L\dashv R$ and an isomorphism $B\circ R\cong A$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.1.5, the morphism (5.1.5.2) $d:j_{2!}Rg_*K\to Rf_*j_{1!}K$, and Lemma 5.1.6, PDF p. 222–223. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The exchange morphism between extension by zero and direct image -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)

open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale.OpenProperExchange

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

/-- For an adjunction `L ⊣ R` and an isomorphism `B ⋙ R ≅ A`, the induced transformation `E ⋙ A ⋙ L ⟶ E ⋙ B` built from the counit. -/
def adjunctionExchange {C C' Dd I : Type*} [Category* C] [Category* C'] [Category* Dd]
    [Category* I] {L : C ⥤ C'} {R : C' ⥤ C} (a : L ⊣ R) (E : I ⥤ Dd) (A : Dd ⥤ C)
    (B : Dd ⥤ C') (ρ : B ⋙ R ≅ A) : E ⋙ A ⋙ L ⟶ E ⋙ B :=
  Functor.whiskerLeft E (Functor.whiskerRight ρ.inv L ≫ (Functor.associator B R L).hom) ≫
    (Functor.associator E B (R ⋙ L)).inv ≫
    (Functor.whiskerLeft (E ⋙ B) a.counit ≫ (Functor.rightUnitor (E ⋙ B)).hom)

set_option backward.isDefEq.respectTransparency.types false in

/-- Restricting `Rg_* (j_P ∘ j)_!` to the open `V` gives `Rr_* j_!`. -/
def openProperRestrictIso {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] :
    lerayShriekAb (j ≫ jP) g ⋙ pullPlus (restr jV) ≅ lerayShriekAb j r :=
  WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict jP r g jV H j

set_option backward.isDefEq.respectTransparency.types false in

/-- The exchange morphism `j_V! Rr_* j_! ⟶ Rg_* (j_P ∘ j)_!` obtained by adjunction. -/
def openProperExchange {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    E ⋙ lerayShriekAb j r ⋙ pullPlus (shriek jV) ⟶ E ⋙ lerayShriekAb (j ≫ jP) g :=
  adjunctionExchange (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jV) E
    (lerayShriekAb j r)
    (lerayShriekAb (j ≫ jP) g) (openProperRestrictIso jP r g jV H j)

end WeilConjectures.Etale.OpenProperExchange


