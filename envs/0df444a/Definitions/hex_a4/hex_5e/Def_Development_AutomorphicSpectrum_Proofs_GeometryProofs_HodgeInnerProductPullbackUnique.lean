-- Prove2me | Definitions.hex_a4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUnique
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:54.749563+00:00
-- url     : https://prove2.me/theorems/a45e3b8a-54e1-5187-ac5a-e629dd6dfceb
-- title:
--   Hodge Inner Product Pullback Unique
-- statement:
--   Definitions and structural lemmas for Hodge Inner Product Pullback Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductPullbackUnique.lean

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_e8.hex_48.Thm_P2M_GlobalTheory_valAt__one_9935cf2928d8
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_41.hex_2a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_ValAt_valAt__res_9bf5469fe96a
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HodgeUnique
open GlobalTheory.TangentOrigin ReciprocityTheory.ChartRestriction.G.TB.ValAt
section Val
variable {X : Scheme.{0}} {M M' : LB X}
theorem val_unit_inv (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)ˣ) :
    valAt' x U (s⁻¹).val = (valAt' x U s.val)⁻¹ :=
  map_units_inv (valHom x U h) s
theorem val_unit_ne (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)ˣ) : valAt' x U s.val ≠ 0 :=
  (s.isUnit.map (valHom x U h)).ne_zero
theorem val_self (hM : M.IsLB) (x : Sp ℂ ⟶ X) (i : M.ι) (h : ⊤ ≤ x ⁻¹ᵁ M.U i) :
    valAt' x (M.U i ⊓ M.U i) (M.g i i).val = 1 := by
  have e := congrArg (fun t : Γ(X, M.U i)ˣ => valAt' x (M.U i) t.val) (hM.g_self i)
  simp only [Units.val_one] at e
  rw [TB.ValAt.valAt'_one x _ h] at e
  exact (TB.ValAt.valAt'_res x (le_inf le_rfl le_rfl : M.U i ≤ M.U i ⊓ M.U i) h _).symm.trans e
def isoU (w : LB.Iso M M') (a : M'.ι) (b : M.ι) : Γ(X, M'.U a ⊓ M.U b)ˣ := w.s (a, b)
theorem val_iso (w : LB.Iso M M') (hw : w.IsGen) (x : Sp ℂ ⟶ X) (a a' : M'.ι) (b b' : M.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ ((M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b'))) :
    valAt' x (M'.U a ⊓ M.U b) (isoU w a b).val * valAt' x (M.U b ⊓ M.U b') (M.g b b').val =
      valAt' x (M'.U a ⊓ M'.U a') (M'.g a a').val * valAt' x (M'.U a' ⊓ M.U b') (isoU w a' b').val := by
  have hm : ⊤ ≤ x ⁻¹ᵁ (M.U b ⊓ M.U b') := fun p hp => ⟨(h hp).1.2, (h hp).2.2⟩
  have hunit : res (inf_le_left : (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M'.U a ⊓ M.U b) (isoU w a b) =
      res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
        (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M'.U a ⊓ M'.U a') (M'.g a a') *
      (res (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
        (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M.U b ⊓ M.U b') (M.g b b'))⁻¹ *
      res (inf_le_right : (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M'.U a' ⊓ M.U b') (isoU w a' b') :=
    hw (a, b) (a', b')
  have e := congrArg (fun t : Γ(X, (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b'))ˣ =>
    valAt' x ((M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b')) t.val) hunit
  simp only [Units.val_mul] at e
  rw [TB.ValAt.valAt'_mul, TB.ValAt.valAt'_mul, val_unit_inv x _ h] at e
  have r1 := TB.ValAt.valAt'_res x (inf_le_left : (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M'.U a ⊓ M.U b) h (isoU w a b).val
  have r2 := TB.ValAt.valAt'_res x (inf_le_right : (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M'.U a' ⊓ M.U b') h (isoU w a' b').val
  have r3 := TB.ValAt.valAt'_res x (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
    (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M'.U a ⊓ M'.U a') h (M'.g a a').val
  have r4 := TB.ValAt.valAt'_res x (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
    (M'.U a ⊓ M.U b) ⊓ (M'.U a' ⊓ M.U b') ≤ M.U b ⊓ M.U b') h (M.g b b').val
  have hne := val_unit_ne x _ hm (M.g b b')
  have e' : valAt' x (M'.U a ⊓ M.U b) (isoU w a b).val = valAt' x (M'.U a ⊓ M'.U a') (M'.g a a').val *
      (valAt' x (M.U b ⊓ M.U b') (M.g b b').val)⁻¹ * valAt' x (M'.U a' ⊓ M.U b') (isoU w a' b').val :=
    r1.symm.trans (e.trans (by
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) r3 (congrArg (·⁻¹) r4)) r2))
  rw [e']
  field_simp
end Val
section Transport
variable {A : Over (Sp ℂ)} [GrpObj A] {M M' : LB A.left} {g : ℕ}
theorem exists_chart_at (hM : M.IsLB) (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) : ∃ b, ⊤ ≤ x.left ⁻¹ᵁ M.U b := by
  let pt : (𝟙_ (Over (Sp ℂ))).left := (default : PrimeSpectrum ℂ)
  have hsub : ∀ q : (𝟙_ (Over (Sp ℂ))).left, q = pt := fun q =>
    Subsingleton.elim (α := PrimeSpectrum ℂ) q pt
  have hc : x.left pt ∈ (⨆ i, M.U i) := by
    rw [hM.cover]
    trivial
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 hc
  refine ⟨b, fun q _ => ?_⟩
  rw [hsub q]
  exact hb
def frameAt (u : HolUnif A M g) (w : LB.Iso M M') (b : (Fin g → ℂ) → M.ι) (a : M'.ι) (z : Fin g → ℂ) : ℂ :=
  valAt' (u.ex z).left (M'.U a ⊓ M.U (b z)) (isoU w a (b z)).val * u.fr (b z) z
theorem frameAt_eq (hM' : M'.IsLB) (u : HolUnif A M g) (w : LB.Iso M M') (hw : w.IsGen) {b : (Fin g → ℂ) → M.ι}
    (hb : ∀ z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ M.U (b z)) (a : M'.ι) (b₁ : M.ι) (z : Fin g → ℂ)
    (ha : ⊤ ≤ (u.ex z).left ⁻¹ᵁ M'.U a) (h₁ : ⊤ ≤ (u.ex z).left ⁻¹ᵁ M.U b₁) :
    frameAt u w b a z = valAt' (u.ex z).left (M'.U a ⊓ M.U b₁) (isoU w a b₁).val * u.fr b₁ z := by
  have hall : ⊤ ≤ (u.ex z).left ⁻¹ᵁ ((M'.U a ⊓ M.U (b z)) ⊓ (M'.U a ⊓ M.U b₁)) :=
    fun p hp => ⟨⟨ha hp, hb z hp⟩, ⟨ha hp, h₁ hp⟩⟩
  have e := val_iso w hw (u.ex z).left a a (b z) b₁ hall
  rw [val_self hM' _ a ha, _root_.one_mul] at e
  have hc := u.fr_compat (b z) b₁ z (fun p hp => ⟨hb z hp, h₁ hp⟩)
  rw [frameAt, hc, ← _root_.mul_assoc, e]
def transport (u : HolUnif A M g) (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M M') (hw : w.IsGen) : HolUnif A M' g where
  ex := u.ex
  ex_add := u.ex_add
  ex_onto := u.ex_onto
  Λ := u.Λ
  ker := u.ker
  discrete := u.discrete
  full := u.full
  hol := u.hol
  fr := frameAt u w fun z => Classical.choose (exists_chart_at hM (u.ex z))
  fr_hol := by
    intro a z₀ hz₀
    have hb := fun z => Classical.choose_spec (exists_chart_at hM (u.ex z))
    set b : (Fin g → ℂ) → M.ι := fun z => Classical.choose (exists_chart_at hM (u.ex z)) with hbdef
    set b₀ := b z₀ with hb₀
    let N : Set (Fin g → ℂ) := {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (M'.U a ⊓ M.U b₀)}
    have hN : IsOpen N := (u.hol _ 0).1
    have hz : z₀ ∈ N := fun p hp => ⟨hz₀ hp, hb z₀ hp⟩
    have hd1 : DifferentiableAt ℂ (fun z => valAt' (u.ex z).left (M'.U a ⊓ M.U b₀) (isoU w a b₀).val) z₀ :=
      (u.hol _ _).2.differentiableAt (hN.mem_nhds hz)
    have hO : IsOpen {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ M.U b₀} := (u.hol _ 0).1
    have hd2 : DifferentiableAt ℂ (u.fr b₀) z₀ :=
      (u.fr_hol b₀).differentiableAt (hO.mem_nhds (hb z₀))
    refine ((hd1.mul hd2).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hN.mem_nhds hz] with z hzN
    exact frameAt_eq hM' u w hw hb a b₀ z (fun p hp => (hzN hp).1) (fun p hp => (hzN hp).2)
  fr_ne := by
    intro a z hz
    have hb := Classical.choose_spec (exists_chart_at hM (u.ex z))
    have hall : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (M'.U a ⊓ M.U (Classical.choose (exists_chart_at hM (u.ex z)))) :=
      fun p hp => ⟨hz hp, hb hp⟩
    exact mul_ne_zero (val_unit_ne _ _ hall _) (u.fr_ne _ z hb)
  fr_compat := by
    intro i j z hz
    have hb := Classical.choose_spec (exists_chart_at hM (u.ex z))
    have hall : ⊤ ≤ (u.ex z).left ⁻¹ᵁ ((M'.U i ⊓ M.U (Classical.choose (exists_chart_at hM (u.ex z)))) ⊓
        (M'.U j ⊓ M.U (Classical.choose (exists_chart_at hM (u.ex z))))) :=
      fun p hp => ⟨⟨(hz hp).1, hb hp⟩, ⟨(hz hp).2, hb hp⟩⟩
    have e := val_iso w hw (u.ex z).left i j (Classical.choose (exists_chart_at hM (u.ex z)))
      (Classical.choose (exists_chart_at hM (u.ex z))) hall
    rw [val_self hM _ _ hb, _root_.mul_one] at e
    simp only [frameAt]
    rw [e, _root_.mul_assoc]
end Transport
section Unif
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
def transl (u : HolUnif A L g) (z : Fin g → ℂ) : A ⟶ A := (toUnit A ≫ u.ex z) * 𝟙 A
end Unif
section Pull
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Sp ℂ ⟶ X}
  {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ G.left}
def push (h : IsGrpPullback A G z φ) {T : Over (Sp ℂ)} (x : T ⟶ A) : Over.mk (T.hom ≫ z) ⟶ G :=
  Over.homMk (x.left ≫ φ) (by
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w x]
    rfl)
def lft (h : IsGrpPullback A G z φ) (v : epsAt z ⟶ G) : epsR ℂ ⟶ A :=
  Over.homMk (h.1.lift v.left (spMap (algebraMap ℂ (DualNumber ℂ))) (Over.w v)) (h.1.lift_snd _ _ _)
end Pull
section Tangent
variable {S' S : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G] {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
def pushOver (h : IsGrpPullback G' G f φ) {T : Over S'} (x : T ⟶ G') : Over.mk (T.hom ≫ f) ⟶ G :=
  Over.homMk (x.left ≫ φ) (by
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w x]
    rfl)
end Tangent
section Unique
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {L : LB G.left} {z : Sp ℂ ⟶ X} {v w : epsAt z ⟶ G} {c c' : ℂ}
end Unique
section Pull
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {L : LB G.left} {L' : LB G'.left}
  {z : Sp ℂ ⟶ X} {z' : Sp ℂ ⟶ X'} {v w : epsAt z ⟶ G} {v' w' : epsAt z' ⟶ G'} {c : ℂ}
end Pull
end GlobalTheory.CompanionTheory.Ar.HodgeUnique


