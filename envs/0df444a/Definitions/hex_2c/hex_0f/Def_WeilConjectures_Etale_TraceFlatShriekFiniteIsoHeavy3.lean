-- Prove2me | Definitions.hex_2c.hex_0f.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy3
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:05:56.378484+00:00
-- url     : https://prove2.me/theorems/2c0f177e-9374-59a3-b1c7-aedb6003e446
-- title:
--   Diagonal entries of the stalk matrix are isomorphisms
-- statement:
--   The entry at $(w,\text{lift of }w)$ of the stalk matrix of $(f\circ a)_!\to f_*a_!$ is an isomorphism (`shriekCompFiniteMatrixEntry_on`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** Declarations of this bundle carry a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b1.hex_cf.Thm_WeilConjectures_Etale_TraceFlat_isIso_sectionSupportedUnit_stalk_on
import Theorems.hex_01.hex_4c.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_entry
import Definitions.hex_36.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Diagonal entries of the stalk matrix are isomorphisms -/

open private WeilConjectures.Etale.TraceFlat.isIso_entry_of_comp from Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_entry_of_comp from Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
  (G : SmallEtaleAbelianSheaf V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "h" => finiteShriekSquare a f

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem shriekCompFiniteMatrixEntry_on (w : FibPt (a ≫ f) s) :
    IsIso (shriekCompFiniteMatrixEntry a f s G w (shriekCompLift a f s w)) := by
  obtain ⟨u, rfl⟩ := w
  rw [← fibPtEquiv_sectionGraphPoint a f u]
  let t := sectionGraphPoint u d p (finiteShriekGraph_left a f)
  let H := (shriek a).obj G
  let ρ := (sheafFiberPullbackIso b t.val).app H
  let A := (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1})
  let e := shriekCompFiniteMatrixEntry a f (u ≫ (a ≫ f)) G ⟨u, rfl⟩ (fibPtEquiv h u t)
  let y := (shriekAdj a).unit.app G ≫ (restrIsoPullback a).hom.app H
  let x := (sectionSupportedUnit d p b a (finiteShriekGraph_left a f)
    (finiteShriekGraph_right a f)).app H
  have he : e ≫ ρ.hom = A.map y ≫ (A.map x ≫ stalkMap p u ((smallEtalePullback b).obj H) t) :=
    WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_entry a f u G t
  have hOn : IsIso (A.map x ≫ stalkMap p u ((smallEtalePullback b).obj H) t) :=
    WeilConjectures.Etale.TraceFlat.isIso_sectionSupportedUnit_stalk_on d p b a (finiteShriekGraph_left a f)
      (finiteShriekGraph_right a f) u H
  have hY : IsIso (A.map y) :=
    (A.mapIso ((asIso ((shriekAdj a).unit.app G)) ≪≫ (restrIsoPullback a).app H)).isIso_hom
  exact isIso_entry_of_comp e ρ (A.map y) _ he hY hOn

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_entry_of_comp from Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

end WeilConjectures.Etale.TraceFlat


