-- Prove2me | solution 1 for PositivityTheory.HtPt.Cf.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:46:14.518082+00:00
-- url     : https://prove2.me/submissions/88b523e5-4dd3-41cd-b006-08145953abda

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_5c.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LbIsoPullPull
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cf
namespace PositivityTheory.HtPt.Cf
theorem _root_.solution {X₂ X0 : Scheme.{0}} (f : X₂ ⟶ X0) (z : X₂) {k : Type} [Field k] (x : Sp k ⟶ X0)
    (hx : x (IsLocalRing.closedPoint k) = f z) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (y : Sp Ω ⟶ X₂) (a : k →+* Ω),
      y (IsLocalRing.closedPoint Ω) = z ∧ y ≫ f = spMap a ≫ x := by
  obtain ⟨s, hs, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x) z _ hx.symm
  let P := pullback f x
  let Ω := AlgebraicClosure (P.residueField s)
  let r : Sp Ω ⟶ P := spMap (algebraMap (P.residueField s) Ω) ≫ P.fromSpecResidueField s
  have hr : r (IsLocalRing.closedPoint Ω) = s := Scheme.fromSpecResidueField_apply s _
  refine ⟨Ω, inferInstance, inferInstance, r ≫ pullback.fst f x, (Spec.preimage (r ≫ pullback.snd f x)).hom, ?_, ?_⟩
  · exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (pullback.fst f x) hr).trans hs)
  · show _ = Spec.map (Spec.preimage (r ≫ pullback.snd f x)) ≫ x
    rw [Spec.map_preimage, Category.assoc r, Category.assoc r, pullback.condition]
end PositivityTheory.HtPt.Cf
