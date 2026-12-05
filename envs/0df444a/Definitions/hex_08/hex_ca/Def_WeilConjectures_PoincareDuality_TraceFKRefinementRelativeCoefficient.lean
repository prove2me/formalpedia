-- Prove2me | Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:39:04.144417+00:00
-- url     : https://prove2.me/theorems/08ca7c9f-8476-5e6f-89e1-16060b7cbef4
-- title:
--   Restriction maps along a refinement
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. Restriction of supports and of pulled-back sheaves along the refinement.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps along a refinement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

/-- Restriction of a pulled-back sheaf to `U`. -/
private def supportRestriction {W : Scheme.{0}} (i : U ⟶ W) [IsOpenImmersion i]
    (f : W ⟶ Y) :
    (PB (i ≫ f)).obj F ≅ (restr i).obj ((PB f).obj F) :=
  (smallEtalePullbackComp i f).app F ≪≫
    ((restrIsoPullback i).app ((PB f).obj F)).symm

/-- The pullback of `F` to `U` through `P`, as a restriction. -/
private def refinementTargetRestriction :
    (PB (j ≫ (r ≫ p))).obj F ≅ (restr j).obj ((PB r).obj ((PB p).obj F)) :=
  supportRestriction F j (r ≫ p) ≪≫
    (restr j).mapIso ((smallEtalePullbackComp r p).app F)

/-- The comparison on `U` of the two pullbacks of `F`. -/
def refinementRelativeOpenMap :
    (PB (𝟙 U)).obj ((PB (j' ≫ p)).obj F) ⟶ (PB (j ≫ (r ≫ p))).obj F :=
  (PB (𝟙 U)).map (supportRestriction F j' p).hom ≫
    (restrCartesianMate j' r (𝟙 U) j h).app ((PB p).obj F) ≫
    (refinementTargetRestriction j p F).inv

/-- The pullback along `r` of `j'_!` of the pulled-back sheaf, to `j_!`. -/
def refinementRelativePullMap :
    (PB r).obj ((shriek j').obj ((PB (j' ≫ p)).obj F)) ⟶
      (shriek j).obj ((PB (j ≫ (r ≫ p))).obj F) :=
  (shriekCartesianIso j' r (𝟙 U) j h).hom.app ((PB (j' ≫ p)).obj F) ≫
    (shriek j).map (refinementRelativeOpenMap j j' h p F)

end WeilConjectures.PoincareDuality.TraceFK


