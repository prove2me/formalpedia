-- Prove2me | Definitions.hex_37.hex_8a.Def_WeilConjectures_Etale_TraceFlatLocalSections
-- name    : WeilConjectures_Etale_TraceFlatLocalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:12.39019+00:00
-- url     : https://prove2.me/theorems/378a9a2f-8472-5790-8eed-d69b0d4c73dc
-- title:
--   Common neighbourhoods of finitely many points of a site
-- statement:
--   For a point of a site and finitely many objects with points over it, there is a common neighbourhood mapping to all of them compatibly (`exists_common_point_neighbourhood`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Common neighbourhoods of finitely many points of a site -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

theorem exists_common_point_neighbourhood {C : Type*} [Category* C]
    {J : GrothendieckTopology C} (pt : J.Point) {I : Type*} [Finite I]
    (V : I → C) (x : ∀ i, pt.fiber.obj (V i)) :
    ∃ (U : C) (u : pt.fiber.obj U) (k : ∀ i, U ⟶ V i),
      ∀ i, pt.fiber.map (k i) u = x i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let D (i : I) : pt.fiber.Elements := ⟨V i, x i⟩
  obtain ⟨T, hT⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image D)
  let g (i : I) : T ⟶ D i := (hT (Finset.mem_image_of_mem D (Finset.mem_univ i))).some
  exact ⟨T.1, T.2, fun i ↦ (g i).val, fun i ↦ (g i).property⟩

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)


end WeilConjectures.Etale.TraceFlat


