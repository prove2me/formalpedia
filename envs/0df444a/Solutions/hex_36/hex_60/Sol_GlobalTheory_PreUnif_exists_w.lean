-- Prove2me | solution 1 for GlobalTheory.PreUnif.exists_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:44:35.15548+00:00
-- url     : https://prove2.me/submissions/3da9284c-9aa9-4e3d-b473-99d1577ba7b0

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_5c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTowerStatement
import Definitions.hex_25.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyAlgebraisationAbelianQuotientTowerStatement
import Definitions.hex_c6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsWeightPoints
import Definitions.hex_88.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompatStatement
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtCoordOfTorusQuotient
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivTorusQuotientTowerAlgebraisationStatement
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ad.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformisationDataBeforeChoice
import Theorems.hex_62.hex_85.Thm_GlobalTheory_PreUnif_cubV_map
import Theorems.hex_98.hex_5e.Thm_GlobalTheory_PreUnif_exists_isPullMap
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_PreUnif_IsPullMap_vals
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_1f.hex_c0.Thm_GlobalTheory_GroupConn_connectedSpace_group
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_SplitTorus_connectedSpace_of_isLocalRing
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PreUnif
variable {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) {G B : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.PreUnif
theorem _root_.solution (hG : GlobalFnsSt) [IsLocalRing R] (hI : I ≠ ⊤) (hS : IsSemiAbelian G) (P : CP G) (M : CP B)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] (Q : ∀ e, TQ (thickObj R I e G) X)
    (p : ∀ e, (Over.map (thick R I e)).obj (thickObj R I e G) ⟶ B)
    (hp : ∀ e, thickMap R I e G ≫ (p (e + 1)).left = (p e).left)
    (H : ∀ e, ∃ P' : CP (thickObj R I e G), IsLevelCP I e P' P ∧
      ∃ v, IsCPMap P' M (thick R I e) (p e).left (Over.w (p e)) v) :
    ∃ w : ∀ e, LB.Iso (P.L.L.pull (fstG I e G).left) (M.L.L.pull (p e).left), (∀ e, (w e).IsGen) ∧
      (∀ e, Vals I P M e (p e) (w e)) ∧
      ∀ (e : ℕ) (Z : Scheme.{0}) (x : Z ⟶ (thickObj R I e G).left) (z : Z) (j : M.L.L.ι) (k : P.L.L.ι),
        (p e).left (x z) ∈ M.L.L.U j → (fstG I e G).left (x z) ∈ P.L.L.U k →
        gw (w (e + 1)) (x ≫ thickMap R I e G) z j (fun _ => k) = gw (w e) x z j (fun _ => k) := by
  have hw : ∀ e, ∃ w, IsPullMap (G' := thickObj R I e G) P M (thick R I e) (fstG I e G).left pullback.condition
      (p e).left (Over.w (p e)) w := fun e => by
    obtain ⟨P', ⟨a, ha⟩, v, hv⟩ := H e
    exact exists_isPullMap ha hv
  choose w hw using hw
  refine ⟨w, fun e => (hw e).gen, fun e T z JG J hJG hJ W hW => ?_, fun e => ?_⟩
  · obtain ⟨a₁, a₂, a₃⟩ := (hw e).vals T z JG J hJG hJ W hW
    refine ⟨a₁, a₂, fun x y u => ?_⟩
    rw [cubV_map M.c (p e) (Over.w (p e)), cubV_map P.c (fstG I e G) pullback.condition]
    exact a₃ x y u
  · have hJ : I ^ (e + 1) ≠ ⊤ := fun h => hI (top_le_iff.1 (h ▸ Ideal.pow_le_self (Nat.succ_ne_zero e)))
    have : Nontrivial (R ⧸ I ^ (e + 1)) := Ideal.Quotient.nontrivial_iff.2 hJ
    have : IsLocalRing (R ⧸ I ^ (e + 1)) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : ConnectedSpace (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := SplitTorus.connectedSpace_of_isLocalRing _
    have := hS.smooth
    have := hS.geomConnected
    have : Smooth (thickObj R I e G).hom := inferInstanceAs (Smooth (pullback.snd _ _))
    have : GeometricallyConnected (thickObj R I e G).hom := inferInstanceAs (GeometricallyConnected (pullback.snd _ _))
    have : ConnectedSpace (thickObj R I e G).left := (GroupConn.connectedSpace_group _ _).1
    have eF : thickMap R I e G ≫ (fstG I (e + 1) G).left = (fstG I e G).left :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have hm : thickMap R I e G ≫ (thickObj R I (e + 1) G).hom = (thickObj R I e G).hom ≫ thickTrans R I e :=
      pullback.lift_snd _ _ _
    exact (hw (e + 1)).compat hG (Q e) (hw e) (isGrpPullback_pullback G _) hm (thickTrans_comp R I e) eF (hp e)
end GlobalTheory.PreUnif
