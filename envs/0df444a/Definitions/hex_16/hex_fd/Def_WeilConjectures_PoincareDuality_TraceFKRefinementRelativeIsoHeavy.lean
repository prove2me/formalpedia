-- Prove2me | Definitions.hex_16.hex_fd.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIsoHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIsoHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:50:55.271153+00:00
-- url     : https://prove2.me/theorems/16fd02dd-96c0-5ac5-a037-1c3190c4aad9
-- title:
--   The refinement comparison is an isomorphism
-- statement:
--   For finite $r$, the refinement comparison $p_*j'_!\to(r\circ p)_*j_!$ is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_ee.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIsoHeavy
import Definitions.hex_f3.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The refinement comparison is an isomorphism -/

open private WeilConjectures.PoincareDuality.TraceFK.refinementRelativeOpenIso WeilConjectures.PoincareDuality.TraceFK.refinementRelativePullMap_factor from Definitions.hex_f3.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIso

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat


namespace WeilConjectures.PoincareDuality.TraceFK
open private refinementRelativeOpenIso refinementRelativePullMap_factor from Definitions.hex_f3.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeIso

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

local notation "A" => (Functor.obj (PB (j' ≫ p)) F)

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementRelativeAdjoint_factor [IsFinite r] :
    (smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j').obj A) ≫
        (PF r).map (refinementRelativePullMap j j' h p F) =
    (refinementSupportIso j j' h A).hom ≫
        (PF r).map ((shriek j).map (refinementRelativeOpenIso j j' h p F).hom) := by
  let R := PF r
  let η := (smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j').obj A)
  let b := (refinementSupportPullIso j j' h A).hom
  let c := (shriek j).map (refinementRelativeOpenIso j j' h p F).hom
  change η ≫ R.map (refinementRelativePullMap j j' h p F) = (η ≫ R.map b) ≫ R.map c
  exact (congrArg (fun e ↦ η ≫ R.map e) (refinementRelativePullMap_factor j j' h p F)).trans
    ((congrArg (η ≫ ·) (R.map_comp b c)).trans (Category.assoc η (R.map b) (R.map c)).symm)

set_option backward.isDefEq.respectTransparency.types false in
include h in

theorem refinementRelativePushMap_isIso [IsFinite r] :
    IsIso (refinementRelativePushMap j j' h p F) := by
  let b := (smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j').obj A) ≫
    (PF r).map (refinementRelativePullMap j j' h p F)
  let e := (smallEtalePushforwardComp r p).hom.app ((shriek j).obj ((PB (j ≫ (r ≫ p))).obj F))
  let c := (refinementSupportIso j j' h A).hom ≫
    (PF r).map ((shriek j).map (refinementRelativeOpenIso j j' h p F).hom)
  have hb : b = c := refinementRelativeAdjoint_factor j j' h p F
  have hc : IsIso c := by
    change IsIso ((refinementSupportIso j j' h A).hom ≫
      (PF r).map ((shriek j).map (refinementRelativeOpenIso j j' h p F).hom))
    infer_instance
  have : IsIso b := (congrArg (fun m ↦ IsIso m) hb).mpr hc
  change IsIso ((PF p).map b ≫ e)
  infer_instance

end WeilConjectures.PoincareDuality.TraceFK


