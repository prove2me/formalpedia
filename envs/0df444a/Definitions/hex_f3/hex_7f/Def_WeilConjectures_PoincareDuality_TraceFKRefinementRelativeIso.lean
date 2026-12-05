-- Prove2me | Definitions.hex_f3.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIso
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:38:52.844456+00:00
-- url     : https://prove2.me/theorems/f37fb2da-a44f-5dc4-9f09-84b98b32c447
-- title:
--   The relative open comparison is an isomorphism
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. `refinementRelativeOpenIso`: the two pullbacks of $F$ to $U$ are isomorphic.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush
import Definitions.hex_fa.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The relative open comparison is an isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

local notation "A" => (Functor.obj (PB (j' ≫ p)) F)

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementRelativeOpenMap_isIso :
    IsIso (refinementRelativeOpenMap j j' h p F) := by
  unfold refinementRelativeOpenMap
  let B := (PB p).obj F
  let b := (restrCartesianMate j' r (𝟙 U) j h).app B
  let e := (restrIsoPullback j).app ((PB r).obj B)
  have hb := restrCartesianMate_eq_sqPullIso j' r (𝟙 U) j h B
  change b ≫ e.hom = _ at hb
  have : IsIso (b ≫ e.hom) := hb.symm ▸ inferInstance
  have : IsIso b := IsIso.of_isIso_comp_right b e.hom
  infer_instance

/-- The two pullbacks of `F` to `U` are isomorphic. -/
private def refinementRelativeOpenIso :
    A ≅ (PB (j ≫ (r ≫ p))).obj F :=
  ((smallEtalePullbackId U).app A).symm ≪≫
    @asIso _ _ _ _ (refinementRelativeOpenMap j j' h p F)
      (refinementRelativeOpenMap_isIso j j' h p F)

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementRelativePullMap_factor :
    refinementRelativePullMap j j' h p F =
      (refinementSupportPullIso j j' h A).hom ≫
        (shriek j).map (refinementRelativeOpenIso j j' h p F).hom := by
  let J := shriek j
  let k := (shriekCartesianIso j' r (𝟙 U) j h).hom.app A
  let a := (smallEtalePullbackId U).app A
  let b := refinementRelativeOpenMap j j' h p F
  change k ≫ J.map b = (k ≫ J.map a.hom) ≫ J.map (a.inv ≫ b)
  rw [Category.assoc, ← J.map_comp, a.hom_inv_id_assoc]

end WeilConjectures.PoincareDuality.TraceFK


