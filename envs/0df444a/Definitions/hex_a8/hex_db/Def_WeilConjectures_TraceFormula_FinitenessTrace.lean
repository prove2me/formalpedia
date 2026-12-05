-- Prove2me | Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
-- name    : WeilConjectures_TraceFormula_FinitenessTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:14.121761+00:00
-- url     : https://prove2.me/theorems/a8db289b-ffe8-5911-b9e6-72f6b06dcfd7
-- title:
--   Degree of a finite étale cover
-- statement:
--   `HasFibDegree π d`: every geometric fibre of $\pi$ over an algebraically closed field has $d$ points; lemmas on the base change maps `bcEMap` and on lifting geometric points along étale maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Degree of a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

lemma bcEMap_comp {W'' W' W : X.Etale} (g : W'' ⟶ W') (h : W' ⟶ W) :
    bcEMap π (g ≫ h) = bcEMap π g ≫ bcEMap π h := by
  simp [bcEMap]

lemma map_bcEMap_map (N : SmallEtaleAbelianSheaf X) {W'' W' W : X.Etale} (g : W'' ⟶ W')
    (h : W' ⟶ W) (a : ToType (N.obj.obj (op (bcE π W)))) :
    N.obj.map (bcEMap π g).op (N.obj.map (bcEMap π h).op a) = N.obj.map (bcEMap π (g ≫ h)).op a := by
  rw [bcEMap_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

lemma exists_lift_pt {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ X}
    {V W : X.Etale} (k : V ⟶ W) (x : (Scheme.pointSmallEtale s).fiber.obj W)
    (hx : ∀ xl : Spec (.of Ω) ⟶ W.left, xl = x.left → xl default ∈ Set.range k.left) :
    ∃ x' : (Scheme.pointSmallEtale s).fiber.obj V,
      (Scheme.pointSmallEtale s).fiber.map k x' = x := by
  let xl : Spec (.of Ω) ⟶ W.left := x.left
  have : AlgebraicGeometry.Etale V.hom := V.prop
  have : AlgebraicGeometry.Etale W.hom := W.prop
  have : AlgebraicGeometry.Etale k.left := by
    have h : k.left ≫ W.hom = V.hom := MorphismProperty.Over.w k
    have : AlgebraicGeometry.Etale (k.left ≫ W.hom) := by rw [h]; infer_instance
    exact AlgebraicGeometry.Etale.of_comp k.left W.hom
  obtain ⟨v, hv⟩ := hx xl rfl
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed k.left xl v hv
  have hls : l ≫ V.hom = s := by
    rw [← MorphismProperty.Over.w k, ← Category.assoc, hl]
    exact Over.w x
  exact ⟨Over.homMk l hls, Over.OverMorphism.ext hl⟩

variable [IsFinite π]

/-- Every geometric fibre of `π` has exactly `d` points. -/
def HasFibDegree (d : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X), Nat.card (FibPt π s) = d

end WeilConjectures.TraceFormula.Finiteness


