-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso_projY
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:10:42.201887+00:00
-- url     : https://prove2.me/submissions/8b14ab9a-eb83-4d06-90b2-e2715a5188b5

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_a7.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteProjection
import Definitions.hex_27.hex_63.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageFibreIso
import Definitions.hex_16.hex_55.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageObjectIso
import Definitions.hex_16.hex_98.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  (l : Over i)

theorem _root_.solution :
    (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l).hom.left ≫
      pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l).hom g ≫
      pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left =
    pullback.snd (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).hom
      ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map l.hom).left ≫
      WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left := by
  letI : Etale ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).hom :=
    ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).prop
  letI : Etale ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).hom :=
    ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).prop
  change (WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso c g l.hom V).hom.left ≫
    ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).hom g
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).hom
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageSquare c g l.left).flip).hom.app
        ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V)).left ≫
      pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l).hom g ≫
      pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left = _
  have hs := WeilConjectures.TraceFormula.Glue.finishBase_siteIso_fst ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).hom g
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).hom
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageSquare c g l.left).flip
      ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V)
  have hw := MorphismProperty.Over.w (WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso c g l.hom V).hom
  have hc : pullback.fst ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V).hom
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) ≫
      ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V).hom =
      pullback.snd ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V).hom
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) ≫ WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left := pullback.condition
  have hs' := congrArg (fun t => (WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso c g l.hom V).hom.left ≫
      (t ≫ pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left)) hs
  have hc' := congrArg (fun t => (WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso c g l.hom V).hom.left ≫ t) hc
  change (WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso c g l.hom V).hom.left ≫
      pullback.snd ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V).hom
        (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) =
      pullback.snd (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).hom
        ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map l.hom).left at hw
  have hw' := congrArg (fun t => t ≫ WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) hw
  exact hs'.trans (hc'.trans hw')

end WeilConjectures.TraceFormula.Glue

end

end
