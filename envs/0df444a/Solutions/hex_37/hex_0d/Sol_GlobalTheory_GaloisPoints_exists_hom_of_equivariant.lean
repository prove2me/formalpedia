-- Prove2me | solution 1 for GlobalTheory.GaloisPoints.exists_hom_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:40:22.715061+00:00
-- url     : https://prove2.me/submissions/ac7b9a64-2dcb-485a-b855-364f56fe0ecf

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
import Theorems.hex_2d.hex_8d.Thm_GlobalTheory_GaloisPoints_exists_factor_of_fixed
import Theorems.hex_fe.hex_cb.Thm_GlobalTheory_GaloisPoints_exists_sigma_iso
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.GaloisPoints
namespace GlobalTheory.GaloisPoints
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (X Y : Over (Sp K)), IsFinite X.hom → Etale X.hom → ∀ f : (Over.mk (spMap (algebraMap K (AlgebraicClosure K))) ⟶ X) → (Over.mk (spMap (algebraMap K (AlgebraicClosure K))) ⟶ Y), (∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x x', x'.left = spMap σ.toAlgHom.toRingHom ≫ x.left → (f x').left = spMap σ.toAlgHom.toRingHom ≫ (f x).left) → ∃ u : X ⟶ Y, ∀ x, x ≫ u = f x := by
  intro K _ _ X Y _ _ f hf
  obtain ⟨I, L, iF, iA, e, halg, he⟩ := exists_sigma_iso X
  let em : ∀ i, L i →ₐ[K] AlgebraicClosure K := fun i => IsAlgClosed.lift
  have hem : ∀ i (j : L i →ₐ[K] AlgebraicClosure K),
      spMap j.toRingHom ≫ spMap (algebraMap K (L i)) = spMap (algebraMap K (AlgebraicClosure K)) := by
    intro i j
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact j.commutes a
  let x₀ : ∀ i, (Over.mk (spMap (algebraMap K (AlgebraicClosure K))) ⟶ X) := fun i =>
    Over.homMk (spMap (em i).toRingHom ≫ Sigma.ι (fun i => Sp (L i)) i ≫ e.hom) (by
      simp only [Category.assoc, he]
      exact hem i _)
  have hx₀ : ∀ i, (x₀ i).left = spMap (em i).toRingHom ≫ Sigma.ι (fun i => Sp (L i)) i ≫ e.hom :=
    fun i => rfl
  have hz : ∀ i, ∃ z : Sp (L i) ⟶ Y.left, spMap (em i).toRingHom ≫ z = (f (x₀ i)).left := by
    intro i
    refine exists_factor_of_fixed (em i) _ fun σ hσ => (hf σ (x₀ i) (x₀ i) ?_).symm
    rw [hx₀]
    erw [← Category.assoc (spMap σ.toAlgHom.toRingHom), ← Spec.map_comp]
    congr 2
    ext a
    exact (hσ a).symm
  choose z hz using hz
  have hzw : ∀ i, z i ≫ Y.hom = spMap (algebraMap K (L i)) := by
    intro i
    have h1 : spMap (em i).toRingHom ≫ z i ≫ Y.hom =
        spMap (em i).toRingHom ≫ spMap (algebraMap K (L i)) := by
      rw [← Category.assoc, hz, hem]
      exact Over.w (f (x₀ i))
    rw [← Spec.map_preimage (z i ≫ Y.hom)] at h1 ⊢
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h1
    congr 1
    ext a
    exact (em i).toRingHom.injective (congrArg (fun ψ => ψ.hom a) h1)
  refine ⟨Over.homMk (e.inv ≫ Sigma.desc z) ?_, fun x => ?_⟩
  · rw [Category.assoc, Iso.inv_comp_eq]
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc_assoc]
    exact (hzw i).trans (he i).symm
  · let w : Sp (AlgebraicClosure K) ⟶ ∐ fun i => Sp (L i) := x.left ≫ e.inv
    obtain ⟨i, q, hq⟩ : ∃ (i : I) (q : Sp (L i)),
        Sigma.ι (fun i => Sp (L i)) i q = w (closedPoint (AlgebraicClosure K)) :=
      (sigmaOpenCover fun i => Sp (L i)).exists_eq _
    have hr : Set.range w ⊆ Set.range (Sigma.ι (fun i => Sp (L i)) i) := by
      rintro _ ⟨t, rfl⟩
      obtain rfl : t = closedPoint (AlgebraicClosure K) := Subsingleton.elim _ _
      exact ⟨q, hq⟩
    let v : Sp (AlgebraicClosure K) ⟶ Sp (L i) := IsOpenImmersion.lift _ w hr
    have hv : v ≫ Sigma.ι (fun i => Sp (L i)) i = w := IsOpenImmersion.lift_fac _ _ _
    have hv2 : v ≫ spMap (algebraMap K (L i)) = spMap (algebraMap K (AlgebraicClosure K)) := by
      rw [← he, ← Category.assoc, hv]
      simp only [w, Category.assoc, Iso.inv_hom_id_assoc]
      exact Over.w x
    obtain ⟨v', hv'⟩ := Spec.map_surjective v
    rw [← hv', ← Spec.map_comp, Spec.map_inj] at hv2
    let j : L i →ₐ[K] AlgebraicClosure K :=
      { v'.hom with commutes' := fun a => congrArg (fun ψ => ψ.hom a) hv2 }
    obtain ⟨σ, hσ⟩ : ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ a, σ (em i a) = j a := by
      letI : Algebra (L i) (AlgebraicClosure K) := (em i).toRingHom.toAlgebra
      haveI : IsScalarTower K (L i) (AlgebraicClosure K) :=
        IsScalarTower.of_algebraMap_eq fun a => ((em i).commutes a).symm
      refine ⟨AlgEquiv.ofBijective (j.liftNormal (AlgebraicClosure K)) (AlgHom.normal_bijective K _ _ _), fun a => ?_⟩
      exact j.liftNormal_commutes (AlgebraicClosure K) a
    have hvσ : v = spMap σ.toAlgHom.toRingHom ≫ spMap (em i).toRingHom := by
      rw [← hv', ← Spec.map_comp]
      congr 1
      ext a
      exact (hσ a).symm
    have hx : x.left = spMap σ.toAlgHom.toRingHom ≫ (x₀ i).left := by
      rw [hx₀]
      erw [← Category.assoc, ← hvσ, ← Category.assoc, hv]
      simp [w]
    ext1
    rw [hf σ _ _ hx, ← hz]
    have h1 : w ≫ Sigma.desc z =
        spMap σ.toAlgHom.toRingHom ≫ spMap (em i).toRingHom ≫ z i := by
      rw [← hv, Category.assoc, Sigma.ι_desc, hvσ, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans h1
end GlobalTheory.GaloisPoints
