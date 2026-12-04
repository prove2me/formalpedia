-- Prove2me | solution 1 for GlobalTheory.Models.Inhab.exists_above_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:42.66543+00:00
-- url     : https://prove2.me/submissions/30890b26-5dc5-4738-a1d1-a0ac79afc66a

import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_Models_Inhab_exists_pull
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_ObjMaps_exists_sab_cancel
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_dc.hex_b1.Thm_GlobalTheory_isProjOver_comp_of_isFinite
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.Inhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.Models.Inhab
theorem _root_.solution {O F : Type} [CommRing O] [Field F] (β : O →+* F) {X X' : Scheme.{0}} (s : X ⟶ Sp O)
    (g : X' ⟶ X) [IsFinite g] (t : SAB H X) (hn : Geo.Tor.IsNormalScheme X) (hn' : Geo.Tor.IsNormalScheme X') (hp : IsProjOver s)
    (hf : Flat s) (hf' : Flat (g ≫ s)) (ha : IsProper t.G.hom) :
    ∃ (t₀ : SAB H (pullback s (spMap β))) (t₀' : SAB H (pullback (g ≫ s) (spMap β)))
      (C : Cpt (pullback.snd s (spMap β)) t₀ β) (C' : Cpt (pullback.snd (g ≫ s) (spMap β)) t₀' β)
      (r : pullback (g ≫ s) (spMap β) ⟶ pullback s (spMap β)) (ν : SABMap t₀' t₀ r)
      (a : C'.Above C (RingHom.id O) r ν), C.X = X ∧ C'.X = X' ∧ HEq a.π g ∧ HEq C.t t := by
  obtain ⟨t', ⟨mu⟩⟩ := exists_pull g t
  have ha' : IsProper t'.G.hom := MorphismProperty.of_isPullback (P := @IsProper) mu.cart.1 ha
  obtain ⟨t₀, ⟨m⟩⟩ := exists_pull (𝟙 _ ≫ pullback.fst s (spMap β)) t
  obtain ⟨t₀', ⟨m'⟩⟩ := exists_pull (𝟙 _ ≫ pullback.fst (g ≫ s) (spMap β)) t'
  let r : pullback (g ≫ s) (spMap β) ⟶ pullback s (spMap β) :=
    pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (by simpa using pullback.condition)
  have hr : (𝟙 _ ≫ pullback.fst (g ≫ s) (spMap β)) ≫ g = r ≫ (𝟙 _ ≫ pullback.fst s (spMap β)) := by
    rw [Category.id_comp, Category.id_comp]; exact (pullback.lift_fst _ _ _).symm
  obtain ⟨n, hn₁⟩ := ObjMaps.exists_sab_comp mu m'
  have key : ∀ (f : pullback (g ≫ s) (spMap β) ⟶ X) (n : SABMap t₀' t f),
      f = r ≫ (𝟙 _ ≫ pullback.fst s (spMap β)) → ∃ ν : SABMap t₀' t₀ r, n.φ = ν.φ ≫ m.φ := by
    rintro _ n rfl
    exact ObjMaps.exists_sab_cancel m n
  obtain ⟨ν, hν⟩ := key _ n hr
  have e : spMap (RingHom.id O) = 𝟙 _ := Spec.map_id _
  have w : g ≫ s = (g ≫ s) ≫ spMap (RingHom.id O) := by simp [e]
  have hfin : IsFinite (pullback.lift g (g ≫ s) w) := by
    have : IsIso (spMap (RingHom.id O)) := e ▸ inferInstance
    have h : pullback.lift g (g ≫ s) w = g ≫ inv (pullback.fst s (spMap (RingHom.id O))) := by
      rw [IsIso.eq_comp_inv]; exact pullback.lift_fst _ _ _
    rw [h]; infer_instance
  exact ⟨t₀, t₀', ofAbelian β s t hn hp hf ha t₀ m,
    ofAbelian β (g ≫ s) t' hn' (isProjOver_comp_of_isFinite g hp) hf' ha' t₀' m', r, ν,
    ⟨g, w, hfin, mu, hr, hn₁.symm.trans hν⟩, rfl, rfl, HEq.rfl, HEq.rfl⟩
end GlobalTheory.Models.Inhab
