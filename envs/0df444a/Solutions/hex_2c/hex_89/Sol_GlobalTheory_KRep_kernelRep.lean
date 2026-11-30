-- Prove2me | solution 1 for GlobalTheory.KRep.kernelRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:13:12.645587+00:00
-- url     : https://prove2.me/submissions/eed77c35-b01e-45df-84ec-c3abb4670959

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
import Theorems.hex_c2.hex_2e.Thm_GlobalTheory_KRep_mem_sol
import Theorems.hex_49.hex_fd.Thm_GlobalTheory_KRep_assemble
import Theorems.hex_5a.hex_b4.Thm_GlobalTheory_KRep_few_relations
import Theorems.hex_29.hex_0d.Thm_GlobalTheory_KRep_residue_kill
import Theorems.hex_92.hex_52.Thm_GlobalTheory_KRep_residue_simple
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_28.Thm_GlobalTheory_T_chain_le_iInf_sup_pow_smul_top_of_precomplete
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_T_exists_compatible_generators_tower_local_ring
import Theorems.hex_cc.hex_71.Thm_GlobalTheory_T_leftExact_functor_representable_torsion_modules
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
namespace GlobalTheory.KRep
theorem _root_.solution : KernelRep := by
  unfold KernelRep
  intro Λ _ _ _ _ _ F _ _ hlex hcol hobs
  classical
  have hres := residue_kill (Λ := Λ)
  have hsimple := residue_simple (Λ := Λ)
  have htors : ∀ (B : ModuleCat.{0} Λ) (n : ℕ), (∀ x ∈ maximalIdeal Λ ^ n, ∀ y : B, x • y = 0) → Tors Λ B :=
    fun B n h y => ⟨n, fun x hx => h x hx y⟩
  have hFk : Finite (F.obj (ModuleCat.of Λ (ResidueField Λ))) := by
    have hKt : Tors Λ (ModuleCat.of Λ (ResidueField Λ)) :=
      htors _ 1 (fun r hr y => by rw [pow_one] at hr; exact hres r hr y)
    exact (hobs (ModuleCat.of Λ (ResidueField Λ)) (ModuleCat.of Λ (ResidueField Λ)) (ModuleCat.of Λ PUnit.{1})
      hsimple hKt (𝟙 _) 0 (fun _ _ h => h) (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩)
      (fun _ => ⟨0, rfl⟩)).1
  choose M0 ξ0 hfin hkill hmin0 huniv0 using GlobalTheory.T.leftExact_functor_representable_torsion_modules Λ F hlex hFk
  have : ∀ n, Finite (M0 n) := hfin
  have htr : ∀ n, ∃ t : M0 (n + 1 + 1) ⟶ M0 (n + 1), (F.map t).hom (ξ0 (n + 1 + 1)) = ξ0 (n + 1) :=
    fun n => huniv0 (n + 1 + 1) (M0 (n + 1)) (hfin (n + 1))
      (fun x hx y => hkill (n + 1) x (Ideal.pow_le_pow_right (Nat.le_succ _) hx) y) (ξ0 (n + 1))
  choose t ht using htr
  have hkerT : ∀ n, LinearMap.ker (t n).hom ≤
      maximalIdeal Λ ^ (n + 1) • (⊤ : Submodule Λ (M0 (n + 1 + 1))) := by
    intro n
    let Q : ModuleCat.{0} Λ :=
      ModuleCat.of Λ (M0 (n + 1 + 1) ⧸ maximalIdeal Λ ^ (n + 1) • (⊤ : Submodule Λ (M0 (n + 1 + 1))))
    let q : M0 (n + 1 + 1) ⟶ Q := ModuleCat.ofHom (Submodule.mkQ _)
    have hQkill : ∀ x ∈ maximalIdeal Λ ^ (n + 1), ∀ y : Q, x • y = 0 := by
      intro x hx y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hx Submodule.mem_top
    have hQfin : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective
      (maximalIdeal Λ ^ (n + 1) • (⊤ : Submodule Λ (M0 (n + 1 + 1)))))
    obtain ⟨ψ, hψ⟩ := huniv0 (n + 1) Q hQfin hQkill ((F.map q).hom (ξ0 (n + 1 + 1)))
    have heq : t n ≫ ψ = q := by
      have := hmin0 (n + 1 + 1) Q (htors Q _ hQkill) (t n ≫ ψ - q) (by
        rw [F.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply, F.map_comp, ModuleCat.hom_comp,
          LinearMap.comp_apply, ht n, hψ, sub_self])
      exact sub_eq_zero.mp this
    intro y hy
    have h0 : (t n ≫ ψ).hom y = 0 := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hy, map_zero]
    rw [heq] at h0
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hsurjT : ∀ n, Function.Surjective (t n).hom := by
    intro n
    let C : ModuleCat.{0} Λ := ModuleCat.of Λ (M0 (n + 1) ⧸ LinearMap.range (t n).hom)
    let π : M0 (n + 1) ⟶ C := ModuleCat.ofHom (LinearMap.range (t n).hom).mkQ
    have hCkill : ∀ x ∈ maximalIdeal Λ ^ (n + 1), ∀ y : C, x • y = 0 := by
      intro x hx y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← map_smul, hkill (n + 1) x hx z, map_zero]
    have htπ : t n ≫ π = 0 := by
      ext z
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have hπ : π = 0 := hmin0 (n + 1) C (htors C _ hCkill) π (by
      rw [← ht n, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, htπ, F.map_zero]
      rfl)
    intro y
    have h0 : π.hom y = 0 := by rw [hπ]; rfl
    exact LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
  obtain ⟨a, p, hp, hpt, hp0⟩ := GlobalTheory.T.exists_compatible_generators_tower_local_ring Λ (fun n => M0 (n + 1)) (fun n => (t n).hom) hsurjT
    (fun n => (hkerT n).trans (Submodule.smul_mono_left (Ideal.pow_le_self (Nat.succ_ne_zero n))))
  let N : Submodule Λ (Fin a → Λ) := ⨅ n, LinearMap.ker (p n)
  have hN' : ∀ n, LinearMap.ker (p n) ≤ N ⊔ maximalIdeal Λ ^ (n + 1) • (⊤ : Submodule Λ (Fin a → Λ)) := by
    refine GlobalTheory.T.chain_le_iInf_sup_pow_smul_top_of_precomplete Λ (maximalIdeal Λ) a (fun n => LinearMap.ker (p n)) ?_ ?_ ?_
    · intro n c hc
      show p n c = 0
      rw [← hpt n, LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero]
    · intro n
      rw [Submodule.smul_le]
      intro r hr c _
      rw [LinearMap.mem_ker, map_smul]
      exact hkill (n + 1) r hr _
    · intro n c hc
      have h1 : (t n).hom (p (n + 1) c) = 0 := by
        rw [← LinearMap.comp_apply, hpt n]
        exact hc
      have h2 := hkerT n (LinearMap.mem_ker.mpr h1)
      have h3 : maximalIdeal Λ ^ (n + 1) • (⊤ : Submodule Λ (M0 (n + 1 + 1))) =
          (maximalIdeal Λ ^ (n + 1) • (⊤ : Submodule Λ (Fin a → Λ))).map (p (n + 1)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr (hp (n + 1))]
      rw [h3] at h2
      obtain ⟨d, hd, hdc⟩ := h2
      refine Submodule.mem_sup.mpr ⟨c - d, ?_, d, hd, sub_add_cancel c d⟩
      rw [LinearMap.mem_ker, map_sub, hdc, sub_self]
  obtain ⟨e, he⟩ := assemble (Λ := Λ) F hcol (fun n => M0 (n + 1)) (fun n => ξ0 (n + 1)) t ht
    (fun n => hmin0 (n + 1)) (fun n => huniv0 (n + 1)) p hp (fun n c => LinearMap.congr_fun (hpt n) c) N
    (fun n => iInf_le (fun n => LinearMap.ker (p n)) n) hN'
  have hNm : ∀ c ∈ N, ∀ i, c i ∈ maximalIdeal Λ := fun c hc i =>
    hp0 c (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hc 0)) i
  obtain ⟨v, hv⟩ := few_relations F hobs hsimple hres N hNm e he
  have hker : ∀ (B : ModuleCat.{0} Λ),
      LinearMap.ker (matAct (M := B) (fun b i => (v b : Fin a → Λ) i)) = sol N B := by
    intro B
    ext x
    rw [LinearMap.mem_ker, mem_sol]
    have hx : ∀ b, matAct (M := B) (fun b i => (v b : Fin a → Λ) i) x b = ∑ i, (v b : Fin a → Λ) i • x i :=
      fun b => by simp [matAct]
    constructor
    · intro h0 c hc
      have hc' : (⟨c, hc⟩ : N) ∈ Submodule.span Λ (Set.range v) := by
        rw [hv]
        exact Submodule.mem_top
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).mp hc'
      have hd' : ∑ b, d b • (v b : Fin a → Λ) = c := by
        have := congrArg Subtype.val hd
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
      have hb : ∀ b, ∑ i, (v b : Fin a → Λ) i • x i = 0 := fun b => by
        rw [← hx b, h0]
        rfl
      rw [← hd']
      calc ∑ i, (∑ b, d b • (v b : Fin a → Λ)) i • x i
          = ∑ b, d b • ∑ i, (v b : Fin a → Λ) i • x i := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul,
              Finset.smul_sum]
            exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun b _ => by rw [hb b, smul_zero]
    · intro h
      funext b
      rw [hx b]
      exact h _ (v b).2
  refine ⟨a, fun b i => (v b : Fin a → Λ) i, fun b i => (mem_maximalIdeal _).mp (hNm _ (v b).2 i),
    fun B hB => (LinearEquiv.ofEq _ _ (hker B)).trans (e B hB), fun B B' hB hB' f x x' hx => ?_⟩
  exact he B B' hB hB' f (LinearEquiv.ofEq _ _ (hker B) x) (LinearEquiv.ofEq _ _ (hker B') x') hx
end GlobalTheory.KRep
