-- Prove2me | Definitions.hex_ef.hex_6c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy4
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:42:03.518068+00:00
-- url     : https://prove2.me/theorems/ef6cd3eb-1ffb-58d3-b6a1-d7ec57cd10a8
-- title:
--   Off-diagonal entries of the stalk matrix vanish
-- statement:
--   The entry at $(w,t)$ with $t$ different from the lift of $w$ vanishes (`shriekCompFiniteMatrixEntry_off`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** Declarations of this bundle carry a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a1.hex_28.Thm_WeilConjectures_Etale_TraceFlat_sectionGraphPoint_of_range
import Theorems.hex_9e.hex_eb.Thm_WeilConjectures_Etale_TraceFlat_sectionSupportedUnit_stalk_off
import Theorems.hex_01.hex_4c.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_entry
import Definitions.hex_36.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Off-diagonal entries of the stalk matrix vanish -/

open private WeilConjectures.Etale.TraceFlat.entry_eq_zero from Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_eq_zero from Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
  (G : SmallEtaleAbelianSheaf V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "h" => finiteShriekSquare a f

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem shriekCompFiniteMatrixEntry_off (w : FibPt (a ≫ f) s) (t : FibPt f s)
    (hne : shriekCompLift a f s w ≠ t) :
    shriekCompFiniteMatrixEntry a f s G w t = 0 := by
  obtain ⟨u, rfl⟩ := w
  obtain ⟨v, rfl⟩ := (fibPtEquiv h u).surjective t
  have hv : v.val default ∉ Set.range d := fun hm ↦
    hne ((congrArg (fibPtEquiv h u)
      (WeilConjectures.Etale.TraceFlat.sectionGraphPoint_of_range d p (finiteShriekGraph_left a f) u v hm)).trans
        (fibPtEquiv_sectionGraphPoint a f u)).symm
  let H := (shriek a).obj G
  let ρ := (sheafFiberPullbackIso b v.val).app H
  let A := (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1})
  let y := (shriekAdj a).unit.app G ≫ (restrIsoPullback a).hom.app H
  let x := (sectionSupportedUnit d p b a (finiteShriekGraph_left a f)
    (finiteShriekGraph_right a f)).app H
  let m := stalkMap p u ((smallEtalePullback b).obj H) v
  let e := shriekCompFiniteMatrixEntry a f (u ≫ (a ≫ f)) G ⟨u, rfl⟩ (fibPtEquiv h u v)
  have he : e ≫ ρ.hom = A.map y ≫ (A.map x ≫ m) := WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_entry a f u G v
  have hzero : A.map x ≫ m = 0 :=
    WeilConjectures.Etale.TraceFlat.sectionSupportedUnit_stalk_off d p b a (finiteShriekGraph_left a f)
      (finiteShriekGraph_right a f) u v hv H
  exact entry_eq_zero e ρ (A.map y) _ he hzero

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_eq_zero from Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

end WeilConjectures.Etale.TraceFlat


