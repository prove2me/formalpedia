-- Prove2me | solution 1 for GlobalTheory.RealInhabitant.exists_finite_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:28:16.263478+00:00
-- url     : https://prove2.me/submissions/b4d00277-00d5-4807-8c41-e02d62f522fb

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_RealInhabitant_unitOn_zpow
import Theorems.hex_c9.hex_51.Thm_GlobalTheory_RealInhabitant_isPrimitiveRoot_unitOn
import Theorems.hex_cf.hex_a1.Thm_GlobalTheory_RealInhabitant_map_unitOn
import Theorems.hex_56.hex_16.Thm_GlobalTheory_RealInhabitant_isPrimitiveRoot_map
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_71.hex_49.Thm_GlobalTheory_ConstThetaLevel_exists_symplectic_points
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e9.hex_82.Thm_GlobalTheory_TorsionGenerators_exists_fibre
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_TorsionGenerators_exists_finite_coordinates
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_TorsionGenerators_unitOn_injective
import Theorems.hex_79.hex_43.Thm_GlobalTheory_UnifPoint_exists_fibre
import Theorems.hex_15.hex_95.Thm_GlobalTheory_UnifPoint_exists_pointEquiv
import Theorems.hex_87.hex_ba.Thm_GlobalTheory_UnifPoint_weilIs_congr
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_72.hex_8d.Thm_GlobalTheory_exists_level_of_pairing
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealInhabitant
open TorsionGenerators NumberField
namespace GlobalTheory.RealInhabitant
theorem _root_.solution (hL : Laws) {R₀ Q : Type} [CommRing R₀] [Field Q] [IsAlgClosed Q] (t : R₀ →+* Q)
    (P₀ : PolAV (Sp R₀)) {M : ℕ} (hM : (M : Q) ≠ 0) {ζ : Qˣ} (hζ : IsPrimitiveRoot ζ M) :
    ∃ s : Set Q, s.Finite ∧ ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (io : B →+* Q) (j : R₀ →+* B) (z : Bˣ),
      Function.Injective io → io.comp j = t → (∀ y ∈ s, y ∈ io.range) → Units.map io.toMonoidHom z = ζ →
      IsUnit (M : B) → ∀ (P : PolAV (Sp B)) (φ : P.A.left ⟶ P₀.A.left), IsPolFibre j P₀ P φ →
      Nonempty (Out.Level P M (unitOn z)) := by
  have := P₀.isAb.comm
  have := P₀.isAb.smooth
  have := P₀.isAb.proper
  obtain ⟨P', φ', β, h', -, hW⟩ := exists_fibre hL P₀ t
  obtain ⟨x, hx, hw⟩ := ConstThetaLevel.exists_symplectic_points hL Q P' h'.1.symm M hM
    (unitOn ζ) (isPrimitiveRoot_unitOn hζ)
  choose s hs hb using fun i => exists_finite_coordinates P₀.A.hom t (β (x i)).left (Over.w _)
  refine ⟨⋃ i, s i, Set.finite_iUnion hs, fun B _ _ io j z hio hj hsB hzζ hMB P φ h => ?_⟩
  have := hio.isDomain io
  have : IsDominant (Geo.Tor.spMap io) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical io).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot io).1 hio]; exact bot_le)⟩
  choose b hb' using fun i => hb i B io hio (fun c => ⟨j c, congr($hj c)⟩)
    (fun y hy => hsB y (Set.mem_iUnion.2 ⟨i, hy⟩))
  have hs₀ : Geo.Tor.spMap io ≫ Geo.Tor.spMap j = Geo.Tor.spMap t := by rw [spMap_comp_spMap, hj]
  have hbw : ∀ i, b i ≫ P₀.A.hom = Geo.Tor.spMap j := fun i => ext_of_isDominant (Geo.Tor.spMap io) (by
    rw [← Category.assoc, hb', hs₀]
    exact Over.w (β (x i)))
  let u : Over.mk (Geo.Tor.spMap t) ⟶ Over.mk (Geo.Tor.spMap j) := Over.homMk (Geo.Tor.spMap io) hs₀
  let e : Fin (2 * P₀.g) → (Over.mk (Geo.Tor.spMap j) ⟶ P₀.A) := fun i => Over.homMk (b i) (hbw i)
  have he : ∀ i, u ≫ e i = β (x i) := fun i => Over.OverMorphism.ext (hb' i)
  have : IsReduced (Over.mk (Geo.Tor.spMap j)).left := inferInstanceAs (IsReduced (Sp B))
  have heM : ∀ i, e i ^ M = 1 := fun i => Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated P₀.A.hom
    (by rw [Over.w, Over.w]) (Geo.Tor.spMap io) (by
      show (u ≫ e i ^ M).left = (u ≫ 1).left
      rw [comp_pow, he, comp_one, ← map_pow]
      exact congrArg (·.left) ((congrArg β (hx i)).trans (map_one β))))
  have hz : IsPrimitiveRoot z M :=
    IsPrimitiveRoot.of_map_of_injective (hzζ ▸ hζ) (Units.map_injective (f := io.toMonoidHom) hio)
  obtain ⟨κ, hκ⟩ := UnifPoint.exists_pointEquiv h.2.1
  have hg := h.1
  let c : Fin (2 * P.g) → Fin (2 * P₀.g) := Fin.cast (congrArg (2 * ·) hg)
  have hy : ∀ i, κ.symm (e i) ^ M = 1 := fun i => (map_pow κ.symm _ _).symm.trans (by rw [heM, map_one])
  obtain ⟨lev, -⟩ := exists_level_of_pairing hL.globalFns hL.weil hL.mulN _ P M (unitOn z) (isPrimitiveRoot_unitOn hz)
    (fun F _ s => by
      obtain ⟨σ, rfl⟩ := Spec.map_surjective s
      have hF : (M : F) ≠ 0 := by rw [← map_natCast σ.hom]; exact (hMB.map σ.hom).ne_zero
      exact ⟨hF, (map_unitOn σ.hom z).symm ▸ isPrimitiveRoot_unitOn (isPrimitiveRoot_map σ.hom hF hz)⟩)
    (fun i => κ.symm (e (c i))) (fun i => hy _) (fun i i' => by
      obtain ⟨v, hv, -⟩ := (hL.weil _ P M _).1 _ _ (hy (c i)) (hy (c i'))
      have H := (weilIs_grpPullback_of_comm _ _ P₀.A P.A _ φ P₀.L P.L P₀.isLB P.isLB h.2.1 (LBIso.symm h.2.2) _ M _ _
        (pushPt h.2.1.1.w (κ.symm (e (c i)))) (pushPt h.2.1.1.w (κ.symm (e (c i')))) _ rfl rfl).1 hv
      have k : ∀ i, (pushPt h.2.1.1.w (κ.symm (e i))).left = (e i).left := fun i =>
        (hκ _).symm.trans (congrArg (·.left) (κ.apply_symm_apply _))
      have H₁ := CommPairing.weilIs_pull hL.globalFns P₀.isAb P₀.isLB u
        (UnifPoint.weilIs_congr (Category.id_comp _) (k _) (k _) H)
      rw [he, he] at H₁
      have e₁ := CommutatorPairing.weilIs_unique hL.globalFns P₀.isAb P₀.isLB H₁ (hW _ _ _ _ (hw _ _))
      let v' := Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toMonoidHom v
      have ev : unitOn v' = v := Units.ext (CommRingCat.inv_hom_apply (Scheme.ΓSpecIso (CommRingCat.of B)) v.val)
      have e₂ : unitOn (Units.map io.toMonoidHom v') = unitOn ζ ^ stdSymp P₀.g (c i) (c i') := by
        rw [← map_unitOn, ev]; exact e₁
      rw [← unitOn_zpow, ← hzζ, ← map_zpow] at e₂
      have e₃ := Units.map_injective (f := io.toMonoidHom) hio (unitOn_injective e₂)
      have e₄ : stdSymp P₀.g (c i) (c i') = stdSymp P.g i i' := by simp only [stdSymp, c, Fin.val_cast, hg]
      rw [← unitOn_zpow, ← e₄, ← e₃, ev]
      exact hv)
  exact ⟨lev⟩
end GlobalTheory.RealInhabitant
