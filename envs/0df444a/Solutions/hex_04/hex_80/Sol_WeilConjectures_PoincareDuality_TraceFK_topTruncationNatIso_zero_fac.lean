-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:30.210371+00:00
-- url     : https://prove2.me/submissions/5a63d78a-bdea-4925-9950-db84b71244cf

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Theorems.hex_cb.hex_28.Thm_WeilConjectures_PoincareDuality_TraceFK_topTruncationNatIso_zero_homology_fac

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.concentratedIso_homology WeilConjectures.PoincareDuality.TraceFK.homology_injective_concentrated from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private concentratedIso_homology homology_injective_concentrated from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

set_option backward.isDefEq.respectTransparency.types false in

theorem concentratedDiagramIso_homology_fac_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0] (x : D) :
    let H := DerivedCategory.Plus.homologyFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    H.map ((concentratedDiagramIso E 0).hom.app x) ≫ c.hom.app (H.obj (E.obj x)) = 𝟙 _ := by
  exact concentratedIso_homology (E.obj x) 0

theorem homology_ext_concentrated_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K L : DerivedCategory.Plus A}
    [K.IsLE 0] [K.IsGE 0] [L.IsLE 0] [L.IsGE 0]
    {f g : K ⟶ L}
    (h : (DerivedCategory.Plus.homologyFunctor A 0).map f =
      (DerivedCategory.Plus.homologyFunctor A 0).map g) : f = g := by
  exact homology_injective_concentrated 0 h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0]

/-- The top truncation in degree zero -/
theorem _root_.solution (x : D) :
    (DerivedCategory.Plus.TStructure.t.truncGEπ 0).app (E.obj x) ≫
        (topTruncationNatIso E 0).hom.app x =
      (concentratedDiagramIso E 0).hom.app x := by
  let H := DerivedCategory.Plus.homologyFunctor A 0
  let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
    (DerivedCategory.homologyFunctor A 0) ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
  letI : ((E ⋙ H ⋙ DerivedCategory.Plus.singleFunctor A 0).obj x).IsLE 0 := by
    change ((DerivedCategory.Plus.singleFunctor A 0).obj (H.obj (E.obj x))).IsLE 0
    infer_instance
  letI : ((E ⋙ H ⋙ DerivedCategory.Plus.singleFunctor A 0).obj x).IsGE 0 := by
    change ((DerivedCategory.Plus.singleFunctor A 0).obj (H.obj (E.obj x))).IsGE 0
    infer_instance
  apply homology_ext_concentrated_zero (K := E.obj x)
    (L := (DerivedCategory.Plus.singleFunctor A 0).obj (H.obj (E.obj x)))
  apply (cancel_mono (c.hom.app (H.obj (E.obj x)))).mp
  exact (topTruncationNatIso_zero_homology_fac E x).trans
    (concentratedDiagramIso_homology_fac_zero E x).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
