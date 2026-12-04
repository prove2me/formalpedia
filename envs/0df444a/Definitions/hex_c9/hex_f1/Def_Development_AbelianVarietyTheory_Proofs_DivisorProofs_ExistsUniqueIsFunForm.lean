-- Prove2me | Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T06:23:52.686692+00:00
-- url     : https://prove2.me/theorems/c9f1ba25-904b-53f1-ad36-49135f2f43e5
-- title:
--   Exists Unique Is Fun Form
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Fun Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsFunForm.lean

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_cd.hex_28.Thm_GlobalTheory_ValCmp_Invol_cofRel_invol
import Theorems.hex_98.hex_17.Thm_GlobalTheory_ValCmp_dualIso_cofRel_zsmul
import Theorems.hex_cc.hex_c0.Thm_GlobalTheory_ValCmp_dualIso_det_genM_ne_zero
import Theorems.hex_e8.hex_38.Thm_GlobalTheory_ValCmp_dualIso_nuDual_antitone
import Theorems.hex_4c.hex_d5.Thm_GlobalTheory_ValCmp_dualIso_nuDual_last
import Theorems.hex_d0.hex_54.Thm_GlobalTheory_ValCmp_dualIso_nuDual_nuDual
import Theorems.hex_21.hex_5e.Thm_GlobalTheory_ValCmp_dualIso_units_smul_smul
import Theorems.hex_26.hex_df.Thm_GlobalTheory_ValCmp_exists_cofRel_dualWeyl
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
namespace GlobalTheory.FunObj
section OnePosition
variable {n : ℕ}
def funExp (l : DomWeight n) : ℕ := (∑ a, l.natW a) - (-l.dual.detShift - l.detShift).toNat
theorem funDetShift_succ {m : ℕ} (l : DomWeight (m + 1)) : l.detShift = l.w (Fin.last m) := by
  simp [DomWeight.detShift, Fin.last]
theorem funNat_antitone (l : DomWeight n) : Antitone l.natW := fun _ _ h =>
  Int.toNat_le_toNat (sub_le_sub_right (l.anti h) _)
theorem funNat_last {m : ℕ} (l : DomWeight (m + 1)) : l.natW (Fin.last m) = 0 := by
  simp [DomWeight.natW, funDetShift_succ]
theorem funDual_w (l : DomWeight n) (i : Fin n) : l.dual.w i = -l.w i.rev := rfl
theorem funNat_dual {m : ℕ} (l : DomWeight (m + 1)) : l.dual.natW = nuDual l.natW := by
  funext i
  have h1 : l.w (Fin.last m) ≤ l.w i.rev := l.anti (Fin.le_last _)
  have h2 : l.w i.rev ≤ l.w 0 := l.anti (Fin.zero_le _)
  simp only [nuDual, DomWeight.natW, funDetShift_succ, funDual_w, Fin.rev_last]
  omega
theorem funExpB_succ {m : ℕ} (l : DomWeight (m + 1)) : (-l.dual.detShift - l.detShift).toNat = l.natW 0 := by
  simp only [DomWeight.natW, funDetShift_succ, funDual_w, Fin.rev_last]
  omega
theorem funExp_succ {m : ℕ} (l : DomWeight (m + 1)) : funExp l = ∑ a, l.natW a - l.natW 0 := by
  rw [funExp, funExpB_succ]
theorem funDual_dual (l : DomWeight n) : l.dual.dual = l := by
  cases l
  simp [DomWeight.dual]
theorem funCof_zero (R : Type) [CommRing R] (f : MP R 0) : cofAct R 0 f = f := by
  have h : cofAct R 0 = AlgHom.id R _ := MvPolynomial.algHom_ext fun v => v.1.elim0
  rw [h]
  rfl
variable (R : Type) [CommRing R] [IsDomain R]
theorem funCof_rev {m : ℕ} {ν : Fin (m + 1) → ℕ} (hν : Antitone ν) (hl : ν (Fin.last m) = 0) {g f : MP R (m + 1)}
    (hg : g ∈ dualWeyl R (m + 1) (m + 1) (nuDual ν)) (h : CofRel R m (nuDual ν) g f) :
    ∃ ε : ℤˣ, CofRel R m ν ((ε : ℤ) • f) g := by
  obtain ⟨ε, hε⟩ := Invol.cofRel_invol R m (nuDual ν) (dualIso_nuDual_antitone hν) (dualIso_nuDual_last ν)
  have h1 := hε g hg f h
  rw [dualIso_nuDual_nuDual hν hl] at h1
  have h2 := dualIso_cofRel_zsmul (ε : ℤ) h1
  rw [dualIso_units_smul_smul] at h2
  exact ⟨ε, h2⟩
theorem funPos_nabla (l : DomWeight n) : ∀ f ∈ dualWeyl R n n l.natW, ∃ g ∈ dualWeyl R n n l.dual.natW,
    (genM R n).det ^ funExp l * g = cofAct R n f := by
  cases n with
  | zero =>
    intro f hf
    refine ⟨f, ?_, ?_⟩
    · rwa [show l.dual.natW = l.natW from Subsingleton.elim _ _]
    · simp [funCof_zero]
  | succ m =>
    intro f hf
    obtain ⟨g, hg, h⟩ := exists_cofRel_dualWeyl R m _ (funNat_antitone l) (funNat_last l) f hf
    rw [funNat_dual]
    exact ⟨g, hg, by rw [funExp_succ]; exact h⟩
theorem funPos_nabla_rev (l : DomWeight n) : ∀ g ∈ dualWeyl R n n l.dual.natW, ∃ f ∈ dualWeyl R n n l.natW,
    (genM R n).det ^ funExp l * g = cofAct R n f := by
  cases n with
  | zero =>
    intro f hf
    refine ⟨f, ?_, ?_⟩
    · rwa [show l.natW = l.dual.natW from Subsingleton.elim _ _]
    · simp [funCof_zero]
  | succ m =>
    intro g hg
    rw [funNat_dual] at hg
    have hν := funNat_antitone l
    have hl := funNat_last l
    obtain ⟨f, hf, h⟩ := exists_cofRel_dualWeyl R m _ (dualIso_nuDual_antitone hν) (dualIso_nuDual_last _) g hg
    rw [dualIso_nuDual_nuDual hν hl] at hf
    obtain ⟨ε, h2⟩ := funCof_rev R hν hl hg h
    exact ⟨(ε : ℤ) • f, zsmul_mem hf _, by rw [funExp_succ]; exact h2⟩
end OnePosition
section Map
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {n e : ℕ}
end Map
section Tensor
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
def FunRel (a : ι → ℕ) (F G : Pol K ι n) : Prop := (∏ τ, frDet K n τ ^ a τ) * G = dualSubst K ι n F
omit [Fintype ι] in
theorem funFrDet_eq (τ : ι) : frDet K n τ = blockEmb K τ (genM K n).det := by
  rw [AlgHom.map_det]
  unfold frDet
  congr 1
  ext a s
  simp [genM, blockEmb]
omit [Fintype ι] in
theorem funFrDet_ne_zero (τ : ι) : frDet K n τ ≠ 0 := by
  rw [funFrDet_eq]
  intro h
  refine dualIso_det_genM_ne_zero K n (rename_injective (fun v => (τ, v)) (fun _ _ h => (Prod.mk.inj h).2) ?_)
  rw [map_zero]
  exact h
omit [Fintype ι] in
theorem funSubst_blockEmb (τ : ι) (f : MP K n) :
    dualSubst K ι n (blockEmb K τ f) = blockEmb K τ (cofAct K n f) := by
  have h : (dualSubst K ι n).comp (blockEmb K τ) = (blockEmb K τ).comp (cofAct K n) := by
    apply MvPolynomial.algHom_ext
    intro v
    have hm : (Matrix.of fun a s : Fin n => (X (τ, a, s) : Pol K ι n)) =
        ((blockEmb K τ : MP K n →ₐ[K] Pol K ι n) : MP K n →+* Pol K ι n).mapMatrix (genM K n) := by
      ext a s
      simp [genM, blockEmb]
    simp only [AlgHom.comp_apply, dualSubst, cofAct, aeval_X, blockEmb, rename_X]
    simp only [blockEmb] at hm
    rw [hm, ← RingHom.map_adjugate]
    rfl
  exact DFunLike.congr_fun h f
theorem funRel_ten {a : ι → ℕ} {f g : ι → MP K n} (h : ∀ τ, (genM K n).det ^ a τ * g τ = cofAct K n (f τ)) :
    FunRel a (ten f) (ten g) := by
  unfold FunRel ten
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [funSubst_blockEmb, ← h, map_mul, map_pow, funFrDet_eq]
theorem FunRel.add {a : ι → ℕ} {F F' G G' : Pol K ι n} (h : FunRel a F G) (h' : FunRel a F' G') :
    FunRel a (F + F') (G + G') := by
  unfold FunRel at *
  rw [mul_add, map_add, h, h']
theorem FunRel.smul {a : ι → ℕ} {F G : Pol K ι n} (c : K) (h : FunRel a F G) : FunRel a (c • F) (c • G) := by
  unfold FunRel at *
  rw [mul_smul_comm, map_smul, h]
theorem FunRel.smulOver {O : Type} [CommRing O] [Algebra O K] {a : ι → ℕ} {F G : Pol K ι n} (c : O) (h : FunRel a F G) :
    FunRel a (c • F) (c • G) := by
  rw [← algebraMap_smul K c F, ← algebraMap_smul K c G]
  exact h.smul _
theorem funRel_zero (a : ι → ℕ) : FunRel (K := K) (n := n) a 0 0 := by
  simp [FunRel]
theorem funRel_unique {a : ι → ℕ} {F G G' : Pol K ι n} (h : FunRel a F G) (h' : FunRel a F G') : G = G' :=
  mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (funFrDet_ne_zero τ)) (h.trans h'.symm)
variable {O : Type} [CommRing O] [Algebra O K]
theorem funRel_exists (M M' : ι → Submodule O (MP K n)) (a : ι → ℕ)
    (h : ∀ τ, ∀ f ∈ M τ, ∃ g ∈ M' τ, (genM K n).det ^ a τ * g = cofAct K n f) :
    ∀ F ∈ tensorLat O K M, ∃ G ∈ tensorLat O K M', FunRel a F G := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    choose g hg hg' using fun τ => h τ (f τ) (hf τ)
    exact ⟨ten g, Submodule.subset_span ⟨g, hg, rfl⟩, funRel_ten hg'⟩
  | zero => exact ⟨0, zero_mem _, funRel_zero a⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, e⟩ := hx
    obtain ⟨G', hG', e'⟩ := hy
    exact ⟨G + G', add_mem hG hG', e.add e'⟩
  | smul c x _ hx =>
    obtain ⟨G, hG, e⟩ := hx
    exact ⟨c • G, Submodule.smul_mem _ c hG, e.smulOver c⟩
theorem funRel_exists_rev (M M' : ι → Submodule O (MP K n)) (a : ι → ℕ)
    (h : ∀ τ, ∀ g ∈ M' τ, ∃ f ∈ M τ, (genM K n).det ^ a τ * g = cofAct K n f) :
    ∀ G ∈ tensorLat O K M', ∃ F ∈ tensorLat O K M, FunRel a F G := by
  intro G hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    choose f hf hf' using fun τ => h τ (g τ) (hg τ)
    exact ⟨ten f, Submodule.subset_span ⟨f, hf, rfl⟩, funRel_ten hf'⟩
  | zero => exact ⟨0, zero_mem _, funRel_zero a⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, e⟩ := hx
    obtain ⟨F', hF', e'⟩ := hy
    exact ⟨F + F', add_mem hF hF', e.add e'⟩
  | smul c x _ hx =>
    obtain ⟨F, hF, e⟩ := hx
    exact ⟨c • F, Submodule.smul_mem _ c hF, e.smulOver c⟩
end Tensor
section ActOne
variable {K : Type} [Field K] {n : ℕ}
end ActOne
section Main
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
theorem funRel_exists_VV (F : VV K σ) :
    ∃ f : VV K (fun τ => (σ τ).dual), FunRel (fun τ => funExp (σ τ)) F.1 f.1 := by
  obtain ⟨G, hG, h⟩ := funRel_exists (O := K) (fun τ => nablaSq K n (σ τ)) (fun τ => nablaSq K n (σ τ).dual) _
    (fun τ => funPos_nabla K (σ τ)) F.1 F.2
  exact ⟨⟨G, hG⟩, h⟩
def funLin : VV K σ →ₗ[K] VV K (fun τ => (σ τ).dual) where
  toFun F := (funRel_exists_VV σ F).choose
  map_add' F F' := Subtype.ext (funRel_unique (funRel_exists_VV σ _).choose_spec
    ((funRel_exists_VV σ F).choose_spec.add (funRel_exists_VV σ F').choose_spec))
  map_smul' c F := Subtype.ext (funRel_unique (funRel_exists_VV σ _).choose_spec
    ((funRel_exists_VV σ F).choose_spec.smul c))
theorem funLin_rel (F : VV K σ) : FunRel (fun τ => funExp (σ τ)) F.1 (funLin σ F).1 :=
  (funRel_exists_VV σ F).choose_spec
theorem funLin_surjective : Function.Surjective (funLin (K := K) σ) := by
  intro f
  obtain ⟨F, hF, h⟩ := funRel_exists_rev (O := K) (fun τ => nablaSq K n (σ τ)) (fun τ => nablaSq K n (σ τ).dual) _
    (fun τ => funPos_nabla_rev K (σ τ)) f.1 f.2
  exact ⟨⟨F, hF⟩, Subtype.ext (funRel_unique (funLin_rel σ _) h)⟩
theorem funVV_finite (lam : ι → DomWeight n) : Module.Finite K (VV K lam) := Module.Finite.of_basis (bVV K lam)
theorem funFinrank_le : Module.finrank K (VV K fun τ => (σ τ).dual) ≤ Module.finrank K (VV K σ) := by
  have := funVV_finite (K := K) σ
  have := funVV_finite (K := K) fun τ => (σ τ).dual
  have h := LinearMap.finrank_range_le (funLin (K := K) σ)
  rwa [LinearMap.range_eq_top.2 (funLin_surjective σ), finrank_top] at h
theorem funLin_injective : Function.Injective (funLin (K := K) σ) := by
  have := funVV_finite (K := K) σ
  have := funVV_finite (K := K) fun τ => (σ τ).dual
  have dd : (fun τ => (σ τ).dual.dual) = σ := funext fun τ => funDual_dual (σ τ)
  have h2 : Module.finrank K (VV K fun τ => (σ τ).dual.dual) ≤ Module.finrank K (VV K fun τ => (σ τ).dual) :=
    funFinrank_le fun τ => (σ τ).dual
  rw [dd] at h2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (funFinrank_le σ) h2).symm).2
    (funLin_surjective σ)
def funEquiv : VV K σ ≃ₗ[K] VV K (fun τ => (σ τ).dual) :=
  LinearEquiv.ofBijective (funLin σ) ⟨funLin_injective σ, funLin_surjective σ⟩
variable [NumberField K]
end Main
end GlobalTheory.FunObj


