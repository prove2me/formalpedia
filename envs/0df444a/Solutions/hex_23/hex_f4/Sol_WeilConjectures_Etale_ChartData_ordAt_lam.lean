-- Prove2me | solution 1 for WeilConjectures.Etale.ChartData.ordAt_lam
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.5117+00:00
-- url     : https://prove2.me/submissions/06274292-a385-4a06-b9f9-c635614dc359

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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
import Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_ChartTransport
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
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

lemma _root_.WeilConjectures.Etale.ChartData.kMap_fst : d.kMap θ ≫ pullback.fst d.obj.hom (WeilConjectures.Etale.genericMap Y) =
    pullback.fst (d.transport θ).obj.hom (WeilConjectures.Etale.genericMap Y') := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (WeilConjectures.Etale.genMap_fst θ d.obj)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (WeilConjectures.Etale.bc_map_fst (WeilConjectures.Etale.genericMap Y') (d.transportHom θ))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (d.transportHom_fst θ)).trans
    (Category.comp_id _))

lemma _root_.WeilConjectures.Etale.ChartData.ψ_kMap (y : Γ(((FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.genericMap Y)).obj d.obj).left, ⊤)) :
    (d.transport θ).ψ ((d.kMap θ).appTop y) = d.lam θ (d.ψ y) := by
  simp only [WeilConjectures.Etale.ChartData.lam, RingHom.coe_comp, Function.comp_apply, WeilConjectures.Etale.ChartData.ψinv_ψ]

lemma _root_.WeilConjectures.Etale.ChartData.lam_algebraMap (b : d.B) :
    d.lam θ (algebraMap d.B d.L b) = algebraMap (d.transport θ).B (d.transport θ).L b := by
  rw [← d.ψ_fst, ← WeilConjectures.Etale.ChartData.ψ_kMap]
  have := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso d.B).inv b))
    (Scheme.Hom.comp_appTop (d.kMap θ) (pullback.fst d.obj.hom (WeilConjectures.Etale.genericMap Y)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  erw [← this]
  rw [WeilConjectures.Etale.ChartData.kMap_fst]
  exact (d.transport θ).ψ_fst b

theorem _root_.solution {Ω : Type} [Field Ω] (m : Spec (CommRingCat.of Ω) ⟶ Spec d.B) (x : d.L) :
    (d.transport θ).ordAt m (d.lam θ x) = d.ordAt m x := by
  unfold WeilConjectures.Etale.ChartData.ordAt
  change (if h : d.ptIdeal m = ⊥ then _ else _) = if h : d.ptIdeal m = ⊥ then _ else _
  split_ifs with h
  · rfl
  · congr 2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := d.B) x
    rw [map_div₀, WeilConjectures.Etale.ChartData.lam_algebraMap, WeilConjectures.Etale.ChartData.lam_algebraMap, map_div₀, map_div₀,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    rfl

end ChartData

end WeilConjectures.Etale

end

end
