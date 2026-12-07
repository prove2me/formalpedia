-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_stageNat_projY
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:35:10.541248+00:00
-- url     : https://prove2.me/submissions/d36e43a6-9383-4396-a4cb-ec081ed77712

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
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_16.hex_55.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageObjectIso
import Definitions.hex_16.hex_98.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
import Theorems.hex_33.hex_2f.Thm_WeilConjectures_TraceFormula_Glue_finishBase_stageObjectIso_projY
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y)
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  {l₂ l : Over i} (b : l₂ ⟶ l)

theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_stageTransition_projY :
    (WeilConjectures.Etale.ProLim.stageHom i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) b).left ≫
      (pullback.snd (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).hom
        ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map l.hom).left ≫ WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) =
    pullback.snd (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).hom
      ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map l₂.hom).left ≫
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l₂.left ≫ ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map b.left).left) := by
  have ht := WeilConjectures.Etale.pbDiagram_map_snd (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).hom
    (WeilConjectures.Etale.ProLim.EdOver (E := WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g) i)
    (fun j ↦ (WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g)).map j.hom)
    (WeilConjectures.Etale.ProLim.EdOver_w (E := WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g) i) b
  have hs := (WeilConjectures.Etale.ProLim.isPullback_bcSys_map g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c) b.left).w
  have ht' := congrArg (fun t => t ≫ WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) ht
  have hs' := congrArg (fun t => pullback.snd (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).hom
      ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map l₂.hom).left ≫ t) hs
  exact ht'.trans hs'

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  {l₂ l : Over i} (b : l₂ ⟶ l)

theorem _root_.solution :
    ((WeilConjectures.Etale.ProLim.stageHom i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) b).left ≫
      (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l).hom.left) ≫
        pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l).hom g ≫
        pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left =
    ((WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l₂).hom.left ≫
      ((FiniteFields.Etale.smallEtaleBaseChange g).map (WeilConjectures.Etale.ProLim.stageHom i V b)).left) ≫
        pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l).hom g ≫
        pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left := by
  have hl := congrArg (fun t => (WeilConjectures.Etale.ProLim.stageHom i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) b).left ≫ t)
      (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso_projY c g i V l)
  have ht := WeilConjectures.TraceFormula.Glue.finishBase_stageTransition_projY c g i V b
  have hb := WeilConjectures.Etale.pbDiagram_map_snd V.hom (WeilConjectures.Etale.ProLim.EdOver (E := WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c) i)
    (fun j ↦ (WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)).map j.hom)
    (WeilConjectures.Etale.ProLim.EdOver_w (E := WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c) i) b
  have hr := congrArg (fun t => (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l₂).hom.left ≫
      (t ≫ pullback.snd V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left))
    (WeilConjectures.Etale.ProLim.bc_map_fst g (WeilConjectures.Etale.ProLim.stageHom i V b))
  have hb' := congrArg (fun t => (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l₂).hom.left ≫
      (pullback.fst (WeilConjectures.Etale.ProLim.stageObj i V l₂).hom g ≫ t)) hb
  have hp := congrArg (fun t => t ≫ ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map b.left).left)
    (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso_projY c g i V l₂)
  simpa only [Category.assoc] using hl.trans (ht.trans (hp.symm.trans (hb'.symm.trans hr.symm)))

end WeilConjectures.TraceFormula.Glue

end

end
