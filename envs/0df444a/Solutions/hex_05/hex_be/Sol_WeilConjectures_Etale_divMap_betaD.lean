-- Prove2me | solution 1 for WeilConjectures.Etale.divMap_betaD
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:11:59.714711+00:00
-- url     : https://prove2.me/submissions/c130bd45-1378-4a45-9fa3-cde6d4a5f2f6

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
import Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
import Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_ChartTransport
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_ec.hex_a5.Def_WeilConjectures_Etale_DivisorKPoints
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap
import Definitions.hex_bb.hex_d1.Def_WeilConjectures_Etale_DivisorSheafMap
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_0d.hex_4b.Def_WeilConjectures_Etale_PointSheaf
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_23.hex_f4.Thm_WeilConjectures_Etale_ChartData_ordAt_lam
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

namespace ChartData

variable (d : WeilConjectures.Etale.ChartData Y)

lemma _root_.WeilConjectures.Etale.ChartData.ψ_kMap (y : Γ(((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y)).obj d.obj).left, ⊤)) :
    (d.transport θ).ψ ((d.kMap θ).appTop y) = d.lam θ (d.ψ y) := by
  simp only [WeilConjectures.Etale.ChartData.lam, RingHom.coe_comp, Function.comp_apply, WeilConjectures.Etale.ChartData.ψinv_ψ]

end ChartData

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

omit [IsIntegral Y'] [IsIso θ] in
lemma _root_.WeilConjectures.Etale.ChartData.ptIdeal_eK (d : WeilConjectures.Etale.ChartData Y) (m : Spec (CommRingCat.of K') ⟶ Spec d.B) :
    d.ptIdeal (WeilConjectures.Etale.eK ρ ≫ m) = d.ptIdeal m := by
  have h : Spec.preimage (WeilConjectures.Etale.eK ρ ≫ m) = Spec.preimage m ≫ CommRingCat.ofHom ρ.symm.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  unfold WeilConjectures.Etale.ChartData.ptIdeal
  rw [h, CommRingCat.hom_comp]
  exact RingHom.ker_comp_of_injective _ ρ.symm.injective

omit [IsIntegral Y'] [IsIso θ] in
lemma _root_.WeilConjectures.Etale.ChartData.ordAt_eK (d : WeilConjectures.Etale.ChartData Y) (m : Spec (CommRingCat.of K') ⟶ Spec d.B) (x : d.L) :
    d.ordAt (WeilConjectures.Etale.eK ρ ≫ m) x = d.ordAt m x := by
  unfold WeilConjectures.Etale.ChartData.ordAt
  simp only [d.ptIdeal_eK ρ m]

variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

theorem _root_.solution :
    WeilConjectures.Etale.divMap c ≫ WeilConjectures.Etale.betaD θ c c' ρ hθc = WeilConjectures.Etale.betaGpush θ ≫ (FiniteFields.Etale.smallEtalePushforward θ).map (WeilConjectures.Etale.divMap c') := by
  haveI := WeilConjectures.Etale.chartIncl_isCoverDense c
  apply Sheaf.hom_ext
  rw [← Functor.IsCoverDense.sheafHom_eq (WeilConjectures.Etale.chartIncl Y) (WeilConjectures.Etale.divMap c ≫ WeilConjectures.Etale.betaD θ c c' ρ hθc).hom,
    ← Functor.IsCoverDense.sheafHom_eq (WeilConjectures.Etale.chartIncl Y)
      (WeilConjectures.Etale.betaGpush θ ≫ (FiniteFields.Etale.smallEtalePushforward θ).map (WeilConjectures.Etale.divMap c')).hom]
  congr 1
  ext d s
  apply WeilConjectures.Etale.Cech.val_injective
  funext l
  set d₀ : WeilConjectures.Etale.ChartData Y := d.unop
  change WeilConjectures.Etale.Cech.val ((WeilConjectures.Etale.divMap c).hom.app (op d₀.obj) s) (WeilConjectures.Etale.ptMap θ c c' ρ hθc d₀.obj l) =
    WeilConjectures.Etale.Cech.val ((WeilConjectures.Etale.divMap c').hom.app (op ((FiniteFields.Etale.smallEtaleBaseChange θ).obj d₀.obj))
      ((WeilConjectures.Etale.betaGpush θ).hom.app (op d₀.obj) s)) l
  have hfst : pullback.fst d₀.obj.hom θ ≫ (d₀.transportHom θ).left = 𝟙 _ :=
    d₀.fst_transportHom θ
  let m : (WeilConjectures.Etale.etalePt (WeilConjectures.Etale.kPts c')).obj (d₀.transport θ).obj := ⟨l.1 ≫ pullback.fst d₀.obj.hom θ, by
    have := l.2
    change (l.1 ≫ pullback.fst d₀.obj.hom θ) ≫ (d₀.transport θ).obj.hom ∈ WeilConjectures.Etale.kPts c'
    have e : (l.1 ≫ pullback.fst d₀.obj.hom θ) ≫ (d₀.transport θ).obj.hom =
        l.1 ≫ ((FiniteFields.Etale.smallEtaleBaseChange θ).obj d₀.obj).hom :=
      (congrArg (_ ≫ ·) (d₀.transportHom_snd θ)).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (l.1 ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfst).trans
          (Category.id_comp _)))))
    exact e ▸ this⟩
  have hm : (WeilConjectures.Etale.etalePt (WeilConjectures.Etale.kPts c')).map (d₀.transportHom θ) m = l := by
    apply Subtype.ext
    change (l.1 ≫ pullback.fst d₀.obj.hom θ) ≫ (d₀.transportHom θ).left = l.1
    exact (Category.assoc _ _ _).trans ((congrArg (l.1 ≫ ·) hfst).trans (Category.comp_id _))
  rw [← hm, WeilConjectures.Etale.divMap_val, WeilConjectures.Etale.divMap_val]
  have hnat := congrFun (WeilConjectures.Etale.divMapP_naturality c' (d₀.transportHom θ)
    ((WeilConjectures.Etale.betaGpush θ).hom.app (op d₀.obj) s)) m
  simp only [Function.comp_apply] at hnat
  rw [← hnat, WeilConjectures.Etale.divMapP_app, WeilConjectures.Etale.divMapP_app]
  have hu : ((WeilConjectures.Etale.Gm.unit _ ((WeilConjectures.Etale.Gpush Y').obj.map (d₀.transportHom θ).op
      ((WeilConjectures.Etale.betaGpush θ).hom.app (op d₀.obj) s))) :
        Γ(((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y')).obj (d₀.transport θ).obj).left, ⊤)) =
      (d₀.kMap θ).appTop (WeilConjectures.Etale.Gm.unit _ s).1 := by
    change ((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y')).map (d₀.transportHom θ)).left.appTop
      ((WeilConjectures.Etale.genMap θ d₀.obj).appTop _) = _
    rw [WeilConjectures.Etale.ChartData.kMap, Scheme.Hom.comp_appTop]
    rfl
  have hpt : WeilConjectures.Etale.eK ρ ≫ (m.1 ≫ (d₀.transportHom θ).left) ≫ pullback.fst d₀.obj.hom θ = WeilConjectures.Etale.eK ρ ≫ m.1 :=
    congrArg (WeilConjectures.Etale.eK ρ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (m.1 ≫ ·)
      (d₀.transportHom_fst θ)).trans (Category.comp_id _)))
  change d₀.ordAt (WeilConjectures.Etale.eK ρ ≫ (m.1 ≫ (d₀.transportHom θ).left) ≫ pullback.fst d₀.obj.hom θ)
      (d₀.ψ (WeilConjectures.Etale.Gm.unit _ s).1) = (d₀.transport θ).ordAt m.1 ((d₀.transport θ).ψ (WeilConjectures.Etale.Gm.unit _
        ((WeilConjectures.Etale.Gpush Y').obj.map (d₀.transportHom θ).op ((WeilConjectures.Etale.betaGpush θ).hom.app (op d₀.obj) s))).1)
  refine (congrArg (fun z ↦ d₀.ordAt z (d₀.ψ (WeilConjectures.Etale.Gm.unit _ s).1)) hpt).trans ?_
  rw [hu, WeilConjectures.Etale.ChartData.ψ_kMap, WeilConjectures.Etale.ChartData.ordAt_lam]
  exact d₀.ordAt_eK ρ m.1 _

end WeilConjectures.Etale

end

end
