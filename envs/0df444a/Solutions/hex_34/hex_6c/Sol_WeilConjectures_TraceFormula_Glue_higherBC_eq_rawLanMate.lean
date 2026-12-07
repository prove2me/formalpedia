-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.higherBC_eq_rawLanMate
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:49:36.582565+00:00
-- url     : https://prove2.me/submissions/51d17501-3001-4d35-9b5b-fc4c047a091a

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
import Definitions.hex_10.hex_f7.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanIso
set_option autoImplicit false

section

noncomputable section

set_option Elab.async false

open CategoryTheory

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000


theorem _root_.WeilConjectures.TraceFormula.Glue.rawLan_mate_leftAdjointUniq
    {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (a' : L' ⊣ R)
    (X : C) (Y : D) (r : X ⟶ R.obj Y) :
    (a.homEquiv X Y).symm r =
      (a.leftAdjointUniq a').hom.app X ≫ (a'.homEquiv X Y).symm r := by
  apply (a.homEquiv X Y).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]


theorem _root_.WeilConjectures.TraceFormula.Glue.rawLan_compAdjunction_mate
    {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {R : D ⥤ C} {G : D ⥤ E} {S : E ⥤ D}
    (a₁ : F ⊣ R) (a₂ : G ⊣ S) (X : C) (Y : D) (r : X ⟶ R.obj Y) :
    ((a₁.comp a₂).homEquiv X (G.obj Y)).symm
        (r ≫ R.map (a₂.unit.app Y)) =
      G.map ((a₁.homEquiv X Y).symm r) := by
  rw [Adjunction.comp_homEquiv]
  change (a₂.homEquiv (F.obj X) (G.obj Y)).symm
      ((a₁.homEquiv X (S.obj (G.obj Y))).symm (r ≫ R.map (a₂.unit.app Y))) = _
  rw [Adjunction.homEquiv_naturality_right_symm,
    Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_symm_unit, Category.comp_id]

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X Y Xb Yb : Scheme.{u}} {f : X ⟶ Y} {p : Yb ⟶ Y}
  {fb : Xb ⟶ Yb} {P : Xb ⟶ X} (H : IsPullback P fb f p)

theorem _root_.solution (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    WeilConjectures.Etale.higherDirectImageBaseChange H q G =
      (WeilConjectures.TraceFormula.Glue.rawLanSheafifyIso p).hom.app (WeilConjectures.Etale.relHPre f q G) ≫
        (presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).map
          (WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G) := by
  let U := WeilConjectures.Etale.relHPre f q G
  let T := WeilConjectures.Etale.relHPre fb q ((FiniteFields.Etale.smallEtalePullback P).obj G)
  let r := WeilConjectures.Etale.relHBaseChangePre H q G
  let t := r ≫ Functor.whiskerLeft (FiniteFields.Etale.smallEtaleBaseChange p).op
    (toSheafify (FiniteFields.Etale.smallEtaleSiteTopology Yb) T)
  have hLan : ((WeilConjectures.TraceFormula.Glue.rawLanSheafifyAdj p).homEquiv U
      ((presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).obj T)).symm t =
      (presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).map
        (WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G) := by
    rw [WeilConjectures.TraceFormula.Glue.rawLanSheafifyAdj, Adjunction.homEquiv_ofNatIsoRight_symm_apply]
    simp only [Iso.refl_inv, NatTrans.id_app, Category.comp_id]
    change ((((FiniteFields.Etale.smallEtaleBaseChange p).op.lanAdjunction Ab.{u + 1}).comp
        (sheafificationAdjunction (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1})).homEquiv U
        ((presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).obj T)).symm
      (r ≫ ((Functor.whiskeringLeft _ _ Ab.{u + 1}).obj
        (FiniteFields.Etale.smallEtaleBaseChange p).op).map
          ((sheafificationAdjunction (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).unit.app T)) = _
    exact WeilConjectures.TraceFormula.Glue.rawLan_compAdjunction_mate
      ((FiniteFields.Etale.smallEtaleBaseChange p).op.lanAdjunction Ab.{u + 1})
      (sheafificationAdjunction (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}) U T r
  have h := WeilConjectures.TraceFormula.Glue.rawLan_mate_leftAdjointUniq
    ((sheafificationAdjunction (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{u + 1}).comp
      (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction p))
    (WeilConjectures.TraceFormula.Glue.rawLanSheafifyAdj p) U
    ((presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).obj T) t
  rw [hLan] at h
  rw [Adjunction.comp_homEquiv] at h
  change WeilConjectures.Etale.higherDirectImageBaseChange H q G =
    (WeilConjectures.TraceFormula.Glue.rawLanSheafifyIso p).hom.app (WeilConjectures.Etale.relHPre f q G) ≫
      (presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}).map
        (WeilConjectures.TraceFormula.Glue.rawLan_relHMate H q G) at h
  exact h

end WeilConjectures.TraceFormula.Glue

end

end
