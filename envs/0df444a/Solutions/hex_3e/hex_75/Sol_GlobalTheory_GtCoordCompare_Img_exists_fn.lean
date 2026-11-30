-- Prove2me | solution 1 for GlobalTheory.GtCoordCompare.Img.exists_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:57.324552+00:00
-- url     : https://prove2.me/submissions/0ad42782-005d-4840-b6a3-fbf31b35c883

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_CanonicalRigidImages
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosets
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatSurjectiveKernel
import Theorems.hex_07.hex_16.Thm_GlobalTheory_GtCoordCompare_toTop_bijective
import Theorems.hex_5a.hex_1b.Thm_GlobalTheory_GtCoordCompare_gs_toTop
import Theorems.hex_a0.hex_5a.Thm_GlobalTheory_GtCoordCompare_ext_open
import Theorems.hex_d3.hex_60.Thm_GlobalTheory_GtCoordCompare_mem_of_comp
import Theorems.hex_af.hex_14.Thm_GlobalTheory_GtCoordCompare_gm_locU
import Theorems.hex_ea.hex_a1.Thm_P2M_GlobalTheory_GtCoordCompare_mem_wchart___8e22e4246bf5
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CanonicalRigidImages
open GlobalTheory GlobalTheory.GtCoordCompare
variable {Y G B : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] (q : G ⟶ B) {φ : K → (B ⟶ Y)} {φ' : K → (G ⟶ Y)}
  {ε ε' : K → ℤ}
variable {q} {x : LB.Gen (LB.LinComb L φ' ε')} {V : B.Opens}
namespace GlobalTheory.GtCoordCompare
namespace Img
theorem _root_.solution (hφ : ∀ k, φ' k = q ≫ φ k) {s : LB.Sec (LB.LinComb L (fun k => V.ι ≫ φ k) ε)}
    {a : Γ(G, q ⁻¹ᵁ V)} (H : Img q x V s a) {j : K → L.ι} (h : V ≤ LB.wchart L φ j) :
    ∃ c, a = (q.app V).hom c * (locU hφ x h).val := by
  have p := isPullback_morphismRestrict q V
  obtain ⟨c, hc⟩ := (toTop_bijective V).2 ((V.toScheme.presheaf.map (homOfLE
    (fun y _ => mem_wchart_ι h y : ⊤ ≤ LB.wchart L (fun k => V.ι ≫ φ k) j)).op).hom (s.f j))
  refine ⟨c, ext_open fun y => ?_⟩
  have m := mem_of_comp p.w y
  rw [H _ _ _ p.w y j (mem_wchart_ι h _), gs_mul _ y _ m, gs_pull _ q y V m, gs_unit _ y _ m, gm_locU _ _ _ _ y m,
    ← p.w, ← gs_toTop, hc]
  exact congrArg (· * _) (gs_res (q ∣_ V) y (V := ⊤) _ trivial _).symm
end Img
end GlobalTheory.GtCoordCompare
