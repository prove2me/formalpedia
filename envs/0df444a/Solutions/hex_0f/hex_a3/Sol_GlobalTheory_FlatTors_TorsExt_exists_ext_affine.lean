-- Prove2me | solution 1 for GlobalTheory.FlatTors.TorsExt.exists_ext_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:50.554485+00:00
-- url     : https://prove2.me/submissions/f1f72f71-3ff3-40db-9cd7-b0a116525210

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCover
import Theorems.hex_4e.hex_8f.Thm_GlobalTheory_FlatTors_TorsExt_mem_of_integral
import Theorems.hex_aa.hex_9e.Thm_GlobalTheory_FlatTors_TorsExt_ext_of_geom
import Theorems.hex_10.hex_39.Thm_GlobalTheory_FlatTors_TorsExt_spH_comp
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsExt
variable {X : Scheme.{0}} {S : Type} [CommRing S] (σ : Sp S ⟶ X)
namespace GlobalTheory.FlatTors.TorsExt
theorem _root_.solution (K B C : Type) [IsDomain S] [IsIntegrallyClosed S] [Field K] [Algebra S K]
    [IsFractionRing S K] [CommRing B] [Algebra S B] [Module.Finite S B] [Module.Projective S B]
    [Algebra.Etale K (K ⊗[S] B)] [Nontrivial (K ⊗[S] B)] [CommRing C] [Algebra S C] [Module.Finite S C]
    (G : Over X) [GrpObj G] [IsCommMonObj G] [IsSeparated G.hom] (k : ℕ) (n : spO σ C ⟶ G) (hn : n ^ k = 1)
    (univ : ∀ (A : Type) [CommRing A] [Algebra S A] (x : spO σ A ⟶ G), x ^ k = 1 →
      ∃! φ : C →ₐ[S] A, spH σ φ ≫ n = x)
    (u : spO σ (K ⊗[S] B) ⟶ G) (d : spO σ (B ⊗[S] B) ⟶ G) (hu : u ^ k = 1) (hd : d ^ k = 1)
    (H : ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra S F] [Algebra K F] [IsScalarTower S K F]
      (a b : K ⊗[S] B →ₐ[S] F), spH σ a ≫ u = (spH σ b ≫ u) *
        (spH σ (Algebra.TensorProduct.productMap (a.comp Algebra.TensorProduct.includeRight)
          (b.comp Algebra.TensorProduct.includeRight)) ≫ d)) :
    ∃ v : spO σ B ⟶ G, spH σ Algebra.TensorProduct.includeRight ≫ v = u := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[S] B)
  letI := Ideal.Quotient.field m
  let F := AlgebraicClosure ((K ⊗[S] B) ⧸ m)
  let b₀ : K ⊗[S] B →ₐ[S] F := IsScalarTower.toAlgHom S (K ⊗[S] B) F
  obtain ⟨μ₀, hμ, -⟩ := univ _ u hu
  let O := integralClosure S F
  let β : B →ₐ[S] O := (b₀.comp Algebra.TensorProduct.includeRight).codRestrict O fun x =>
    (Algebra.IsIntegral.isIntegral (R := S) x).map _
  let γ₀ : C →ₐ[S] O := (b₀.comp μ₀).codRestrict O fun x =>
    (Algebra.IsIntegral.isIntegral (R := S) x).map _
  let w : spO σ (O ⊗[S] B) ⟶ G := (spH σ (Algebra.TensorProduct.includeLeft.comp γ₀) ≫ n) *
    (spH σ (Algebra.TensorProduct.productMap Algebra.TensorProduct.includeRight
      (Algebra.TensorProduct.includeLeft.comp β)) ≫ d)
  have hw : w ^ k = 1 := by
    simp only [w]
    rw [mul_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hn, hd]
    simp
  obtain ⟨ω, hω, -⟩ := univ _ w hw
  let iK : K ⊗[S] B →ₐ[S] F ⊗[S] B := Algebra.TensorProduct.map (IsScalarTower.toAlgHom S K F) (AlgHom.id S B)
  let iO : O ⊗[S] B →ₐ[S] F ⊗[S] B := Algebra.TensorProduct.map O.val (AlgHom.id S B)
  have hred : _root_.IsReduced (F ⊗[S] B) := by
    have := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[K] (K ⊗[S] B))
    exact isReduced_of_injective _ (Algebra.TensorProduct.cancelBaseChange S K F F B).symm.injective
  have key : spH σ iK ≫ u = spH σ iO ≫ w := by
    ext1
    refine ext_of_geom G.hom _ _ (by rw [Over.w, Over.w]) fun F' _ _ φ => ?_
    letI : Algebra S F' := (φ.comp (algebraMap S (F ⊗[S] B))).toAlgebra
    letI : Algebra K F' := (φ.comp (algebraMap K (F ⊗[S] B))).toAlgebra
    have : IsScalarTower S K F' := IsScalarTower.of_algebraMap_eq fun x =>
      congrArg φ (IsScalarTower.algebraMap_apply S K (F ⊗[S] B) x)
    let φ' : F ⊗[S] B →ₐ[S] F' := ⟨φ, fun _ => rfl⟩
    have h := H F' (φ'.comp iK) (φ'.comp (Algebra.TensorProduct.includeLeft.comp b₀))
    suffices spH σ φ' ≫ spH σ iK ≫ u = spH σ φ' ≫ spH σ iO ≫ w from congrArg CommaMorphism.left this
    rw [← Category.assoc, ← spH_comp, h, ← Category.assoc, ← spH_comp]
    simp only [w]
    rw [MonObj.comp_mul, ← hμ]
    simp only [← Category.assoc, ← spH_comp]
    congr 3
    ext x
    · simp [iK, iO]
    · simp [iO, β, ← Algebra.TensorProduct.one_def]
      rfl
  have hμω : iK.comp μ₀ = iO.comp ω := by
    refine (univ _ (spH σ iK ≫ u) (by rw [← MonObj.comp_pow, hu]; simp)).unique ?_ ?_
    · rw [spH_comp, Category.assoc, hμ]
    · rw [spH_comp, Category.assoc, hω, key]
  have hB : ∀ z : C, μ₀ z ∈ (Algebra.TensorProduct.includeRight : B →ₐ[S] K ⊗[S] B).range := fun z => by
    obtain ⟨b, hb⟩ := mem_of_integral S K F B (μ₀ z) (ω z) (DFunLike.congr_fun hμω z)
    exact ⟨b, hb.symm⟩
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[S] K ⊗[S] B) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective S K)
  let e := AlgEquiv.ofInjective _ hinj
  refine ⟨spH σ (e.symm.toAlgHom.comp (μ₀.codRestrict _ hB)) ≫ n, ?_⟩
  rw [← Category.assoc, ← spH_comp, ← hμ]
  congr 2
  ext z
  exact congrArg Subtype.val (e.apply_symm_apply ⟨μ₀ z, hB z⟩)
end GlobalTheory.FlatTors.TorsExt
