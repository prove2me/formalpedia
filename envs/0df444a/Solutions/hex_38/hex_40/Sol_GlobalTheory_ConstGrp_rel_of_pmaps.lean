-- Prove2me | solution 1 for GlobalTheory.ConstGrp.rel_of_pmaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:40:13.393869+00:00
-- url     : https://prove2.me/submissions/a7946211-46be-4368-a392-30973c8906ce

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : Sp R ⟶ Sp R₀} {φ : D.P.A.left ⟶ D₀.P.A.left} (gp : IsGrpPullback D.P.A D₀.P.A f φ)
  (w : LB.Iso D.P.L (D₀.P.L.pull φ)) (e : D₀.X → D.X) {T : Over (Sp R)} {F : Type} [Field F]
  [Algebra (FractionRing R₀) F] (ρ : Over.mk (T.hom ≫ f) ⟶ TF (R := R₀) F)
variable {gp w e ρ}
namespace GlobalTheory.ConstGrp
theorem _root_.solution {g : GtPt D T} {g₀ : GtPtF D₀ F}
    (hc : ∀ x k, DegPre.gtφT D T g.b (e x) k ≫ φ = ρ.left ≫ DegPre.gtφ D₀ F g₀.b x k)
    (H : ∀ x, PMaps w _ _ DegPre.gtε (g.s (e x)) (LB.pullGen _ _ _ (g₀.s x) ρ.left) (𝟙 _)) : Rel gp w e ρ g g₀ := by
  refine ⟨Over.OverMorphism.ext (hc 0 2), fun x z J J' hJ hJ' h hh => ?_⟩
  obtain rfl : h = _ := funext hh
  have v := CubTransport.val_pmaps (fun k => (hc x k).trans (Category.id_comp _).symm) (H x) (𝟙 _) hJ hJ'
  rw [val_pull hJ, Category.id_comp] at v
  have p := FormalPoint.prod_gtφT (𝟙 T) g.b (e x) (fun q => gw w q z (J (q ≫ φ)) (J' q))
  rw [Category.id_comp] at p
  exact (congrArg (fun q => val (g₀.s x) q z J) (Category.id_comp _).symm).trans (v.trans (congrArg₂ (· * ·) p rfl))
end GlobalTheory.ConstGrp
