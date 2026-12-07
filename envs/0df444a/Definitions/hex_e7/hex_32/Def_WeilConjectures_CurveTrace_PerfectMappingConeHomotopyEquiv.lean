-- Prove2me | Definitions.hex_e7.hex_32.Def_WeilConjectures_CurveTrace_PerfectMappingConeHomotopyEquiv
-- name    : WeilConjectures_CurveTrace_PerfectMappingConeHomotopyEquiv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:30.27137+00:00
-- url     : https://prove2.me/theorems/e7324ef9-7025-50d6-a7aa-6a2e6374e43c
-- title:
--   Mapping cones of homotopy equivalent maps are homotopy equivalent
-- statement:
--   Given a commutative square up to homotopy $H$ between maps of complexes $f$ and $g$ whose vertical maps are homotopy equivalences, the induced map of mapping cones $\operatorname{cone}(f)\to\operatorname{cone}(g)$ is a homotopy equivalence (`exists_mappingCone_mapOfHomotopy_equiv`).
-- source:
--   Standard (e.g. Kashiwara–Schapira, Categories and Sheaves, §11.2); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Mapping cones of homotopy equivalent maps are homotopy equivalent -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
  (a : HomotopyEquiv K₁ K₂) (b : HomotopyEquiv L₁ L₂)
  (H : Homotopy (f ≫ b.hom) (a.hom ≫ g))

theorem exists_mappingCone_mapOfHomotopy_equiv :
    ∃ e : HomotopyEquiv (mappingCone f) (mappingCone g),
      e.hom = mappingCone.mapOfHomotopy H := by
  apply (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1
  let m := mappingCone.trianglehMapOfHomotopy H
  have ha : IsIso m.hom₁ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv a).hom
    infer_instance
  have hb : IsIso m.hom₂ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv b).hom
    infer_instance
  exact isIso₃_of_isIso₁₂ m
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (HomotopyCategory.mappingCone_triangleh_distinguished g) ha hb

end WeilConjectures.CurveTrace


