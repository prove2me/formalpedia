-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.points_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:53:38.84142+00:00
-- url     : https://prove2.me/submissions/f88c3be9-33ec-4558-926a-28e740fe4662

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_SiegelTypings_siegPB_iff
import Theorems.hex_92.hex_aa.Thm_GlobalTheory_SiegelTypings_siegPB_congr
import Theorems.hex_76.hex_ce.Thm_GlobalTheory_SiegelTypings_isLevel_lvOf
import Theorems.hex_d6.hex_0e.Thm_GlobalTheory_SiegelTypings_isSymmetricPair
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_SiegelTypings_lvOf_ofTriple
import Theorems.hex_f8.hex_36.Thm_GlobalTheory_SiegelTypings_translFixed_of_ample
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_SiegelTypings_translFixed_of_generic
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_SiegelTypings_isSymplectic_of_translFixed
import Theorems.hex_12.hex_96.Thm_GlobalTheory_SiegelTypings_ample_iff_along
import Theorems.hex_0b.hex_6a.Thm_GlobalTheory_SiegelTypings_principal_iff_along
import Theorems.hex_19.hex_c0.Thm_GlobalTheory_SiegelTypings_isUnitBall_intRing
import Theorems.hex_54.hex_bb.Thm_GlobalTheory_SiegelTypings_exists_ringEquiv
import Theorems.hex_8c.hex_32.Thm_GlobalTheory_SiegelTypings_spMap_comp
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_AmpleLocal_pb_comp
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BilinCalc_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_8c.hex_40.Thm_GlobalTheory_SiegelPullComp_pb_cancel
import Theorems.hex_f5.hex_eb.Thm_GlobalTheory_SiegelPullComp_pb_comp
import Theorems.hex_ac.hex_af.Thm_GlobalTheory_SiegelPullComp_pb_id
import Theorems.hex_47.hex_0c.Thm_GlobalTheory_SiegelPull_diag_iso
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6d.hex_3a.Thm_GlobalTheory_UnitBallVal_main
import Theorems.hex_84.hex_37.Thm_GlobalTheory_pol_pull
import Theorems.hex_8d.hex_c0.Thm_GlobalTheory_siegPre_pullback
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h M : ℕ} (p : ℕ) {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution {ζ : Bˣ} (hp : p ≠ 0) (hM : 2 ≤ M) (hζ : ζ ^ M = 1) (hu : IsUnit (M : B))
    (u : SiegPre h M (ζ : B) s) : PointsObj p u ↔ PointsTriple p ζ s u.A u.P (lvOf u) := by
  have h0 : M ≠ 0 := by omega
  constructor
  · intro H C _ _ _ _ _ hC β G _ P' lv' h₁ h₂ h₃ h₄ h₅
    let _ : NontriviallyNormedField C :=
      { ‹NormedField C› with
        non_trivial := ⟨(p : C)⁻¹, by
          rw [norm_inv]
          exact (one_lt_inv₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp))).2 hC⟩ }
    let o := ofTriple h0 hζ G P' lv' h₁ h₂ h₃
    obtain ⟨o', pb⟩ := (siegPre_pullback h M B ζ _ _ _ _ (spMap (algebraMap (intRing C) C)) o rfl).1
    obtain ⟨x, hx, m⟩ := H C (intRing C) (isUnitBall_intRing C) hC β o ⟨o', pb, (principal_iff_along pb).2 h₄⟩ h₅
    have m' := (siegPB_iff _ _ _).1 m
    rw [lvOf_ofTriple] at m'
    exact ⟨x, hx, m'⟩
  · rintro H C O _ _ _ _ _ _ _ _ hO hC β o ⟨o', pb', pr'⟩ sp
    obtain ⟨e, he⟩ := exists_ringEquiv hO (isUnitBall_intRing C)
    let g := spMap (e : O →+* intRing C)
    let g' := spMap (e.symm : intRing C →+* O)
    have gg : g' ≫ g = 𝟙 _ := by
      rw [← spMap_comp, RingEquiv.symm_comp]
      exact Spec.map_id _
    obtain ⟨o₁, pb₁⟩ := (siegPre_pullback h M B ζ _ _ _ _ g o (spMap_comp β _).symm).1
    have pbC : SiegPB o' o₁ (spMap (algebraMap (intRing C) C)) :=
      pb_cancel pb₁ (siegPB_congr pb' ((congrArg spMap he.symm).trans (spMap_comp _ _)))
    obtain ⟨_, v₁, v₂, v₃⟩ := UnitBallVal.main C (intRing C) (isUnitBall_intRing C)
    have tf := translFixed_of_generic (intRing C) C o₁ o' pbC (translFixed_of_ample o' pr'.1)
    obtain ⟨k₀, pk₀⟩ := (siegPre_pullback h M B ζ _ _ _ _ (spMap (IsLocalRing.residue O)) o rfl).1
    obtain ⟨k₁, pk₁⟩ := (siegPre_pullback h M B ζ _ _ _ _ (spMap (IsLocalRing.residue (intRing C))) o₁ rfl).1
    have : IsLocalHom (e : O →+* intRing C) := ⟨fun a ha => (MulEquiv.isUnit_map e).1 ha⟩
    have pk : SiegPB k₁ k₀ (spMap (IsLocalRing.ResidueField.map (e : O →+* intRing C))) :=
      pb_cancel pk₀ (siegPB_congr (pb_comp pb₁ pk₁) ((spMap_comp _ _).symm.trans
        ((congrArg spMap (IsLocalRing.ResidueField.map_comp_residue _).symm).trans (spMap_comp _ _))))
    have am : Out.RelAmple k₁.A k₁.diag := by
      obtain ⟨φ, φ₂, hφ, sq, iso, -⟩ := pk
      exact (pol_pull _ _ _ _ _ φ _ _ (pull_isLB k₀.isLB _) (pull_isLB k₁.isLB _) k₀.ab hφ (diag_iso sq iso)).2.1
        ((ample_iff_along pk₀).2 sp)
    obtain ⟨y, hy, m⟩ := H C hC _ o₁.A o₁.P (lvOf o₁) (isSymmetricPair hM hu o₁) (isLevel_lvOf o₁)
      (isSymplectic_of_translFixed h0 hζ hu o₁ tf) ((principal_iff_along pbC).1 pr') ((ample_iff_along pk₁).1 am)
    refine ⟨g' ≫ y, ?_, pb_comp ((siegPB_iff _ _ _).2 m) (pb_cancel pb₁ (by rw [gg]; exact pb_id o))⟩
    rw [Category.assoc, hy, spMap_comp, ← Category.assoc, gg, Category.id_comp]
end GlobalTheory.SiegelTypings
