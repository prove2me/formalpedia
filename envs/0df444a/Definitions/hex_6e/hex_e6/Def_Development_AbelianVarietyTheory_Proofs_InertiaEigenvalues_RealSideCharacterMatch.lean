-- Prove2me | Definitions.hex_6e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealSideCharacterMatch
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealSideCharacterMatch
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:21:09.515876+00:00
-- url     : https://prove2.me/theorems/6ee6ad4b-8d29-5858-b2ab-bd496119b0c2
-- title:
--   Real Side Character Match
-- statement:
--   Definitions and structural lemmas for Real Side Character Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealSideCharacterMatch.lean

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_7b.Thm_Formalism_IndefR_Bridge_ClassPres_adForms_ext
import Theorems.hex_3b.hex_80.Thm_Formalism_IndefR_Bridge_ClassPres_adForms_fixed
import Theorems.hex_05.hex_6e.Thm_Formalism_IndefR_Bridge_ClassPres_coef_inj
import Theorems.hex_26.hex_61.Thm_Formalism_IndefR_Bridge_ClassPres_extMem_holds
import Theorems.hex_22.hex_de.Thm_Formalism_IndefR_Bridge_ClassPres_ext_rep
import Theorems.hex_4d.hex_cb.Thm_Formalism_IndefR_Bridge_adForms_ext
import Theorems.hex_bd.hex_8f.Thm_Formalism_IndefR_Bridge_lift_independent_action_holds
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_e3.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_pick_spec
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CharChange
open Formalism.IndefR.Bridge
section Gen
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
def InRg (P : ClassPres ι S σ ρ J χ) (w : W) : Prop := ∃ x, P.coef x = w
theorem coef_injective (P : ClassPres ι S σ ρ J χ) : Function.Injective P.coef := by
  intro x x' h
  have : P.coef (x - x') = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.1 (P.coef_inj this)
def cinv (P : ClassPres ι S σ ρ J χ) : W → S.V := Function.invFun P.coef
theorem coef_cinv (P : ClassPres ι S σ ρ J χ) {w : W} (hw : InRg P w) : P.coef (cinv P w) = w :=
  Function.invFun_eq hw
theorem InRg.add {P : ClassPres ι S σ ρ J χ} {w w' : W} (h : InRg P w) (h' : InRg P w') : InRg P (w + w') := by
  obtain ⟨x, rfl⟩ := h; obtain ⟨x', rfl⟩ := h'; exact ⟨x + x', map_add _ _ _⟩
theorem InRg.zero (P : ClassPres ι S σ ρ J χ) : InRg P 0 := ⟨0, map_zero _⟩
theorem InRg.smul {P : ClassPres ι S σ ρ J χ} {w : W} {z : ℂ} (hz : ∃ b : K, σ b = z) (h : InRg P w) :
    InRg P (z • w) := by
  obtain ⟨x, rfl⟩ := h; obtain ⟨b, rfl⟩ := hz; exact ⟨b • x, map_smulₛₗ _ _ _⟩
theorem InRg.sum {P : ClassPres ι S σ ρ J χ} {α : Type} (s : Finset α) (w : α → W) (h : ∀ a ∈ s, InRg P (w a)) :
    InRg P (∑ a ∈ s, w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InRg.zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
theorem stabK_one' {y : G} : stabK ι (1 : stab ι J y) = 1 := by
  apply Subtype.ext; simp [stabK]
theorem stabK_mul' {y : G} (a b : stab ι J y) : stabK ι (a * b) = stabK ι b * stabK ι a := by
  apply Subtype.ext
  simp only [stabK, Subgroup.coe_mul, map_mul, Subgroup.coe_inv, InvMemClass.coe_inv]
  group
variable (P : ClassPres ι S σ ρ J χ) (χ' : J →* ℂˣ) (hχ' : ∀ k, ∃ b : K, σ b = (χ' k : ℂ))
  (hρ : ∀ γ x, ∃ x', P.coef x' = ρ γ (P.coef x))
def rhoF (c : S.Cl) (g : S.Gam c) (x : S.V) : W :=
  (χ' (stabK ι (P.stabI c g)) : ℂ) • ρ (P.stabI c g : Γ) (P.coef x)
include hχ' hρ in
theorem rhoF_rg (c : S.Cl) (g : S.Gam c) (x : S.V) : InRg P (rhoF P χ' c g x) := by
  obtain ⟨x', hx'⟩ := hρ (P.stabI c g : Γ) x
  exact InRg.smul (hχ' _) ⟨x', hx'⟩
def rhoE (c : S.Cl) (g : S.Gam c) : Module.End K S.V where
  toFun x := cinv P (rhoF P χ' c g x)
  map_add' x x' := by
    apply coef_injective P
    rw [map_add, coef_cinv P (rhoF_rg P χ' hχ' hρ _ _ _), coef_cinv P (rhoF_rg P χ' hχ' hρ _ _ _),
      coef_cinv P (rhoF_rg P χ' hχ' hρ _ _ _)]
    simp only [rhoF, map_add, smul_add]
  map_smul' b x := by
    apply coef_injective P
    rw [map_smulₛₗ, coef_cinv P (rhoF_rg P χ' hχ' hρ _ _ _), coef_cinv P (rhoF_rg P χ' hχ' hρ _ _ _)]
    simp only [rhoF, map_smulₛₗ, RingHom.id_apply, map_smul]
    rw [smul_comm]
theorem coef_rhoE (c : S.Cl) (g : S.Gam c) (x : S.V) :
    P.coef (rhoE P χ' hχ' hρ c g x) = rhoF P χ' c g x :=
  coef_cinv P (rhoF_rg P χ' hχ' hρ _ _ _)
def rhoNew (c : S.Cl) : S.Gam c →* Module.End K S.V where
  toFun := rhoE P χ' hχ' hρ c
  map_one' := by
    apply LinearMap.ext; intro x
    apply coef_injective P
    rw [coef_rhoE]
    simp [rhoF, stabK_one']
  map_mul' g g' := by
    apply LinearMap.ext; intro x
    apply coef_injective P
    rw [Module.End.mul_apply, coef_rhoE, coef_rhoE]
    simp only [rhoF, coef_rhoE, map_mul, stabK_mul', Subgroup.coe_mul, Units.val_mul, Module.End.mul_apply, map_smul,
      smul_smul, mul_comm]
def presNew : ClassPres ι ({ S with ρ := rhoNew P χ' hχ' hρ } : CSD K) σ ρ J χ' where
  y := P.y
  reps := P.reps
  stabI := P.stabI
  coef := P.coef
  coef_li := P.coef_li
  coef_span := P.coef_span
  coef_pair := P.coef_pair
  coef_act c g x := coef_rhoE P χ' hχ' hρ c g x
end Gen
section Tr
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable (P : ClassPres ι S σ ρ J χ)
theorem ext_add (f f' : S.Forms) :
    P.ext ((f + f' : S.Forms) : S.Cl → S.V) = P.ext (f : S.Cl → S.V) + P.ext (f' : S.Cl → S.V) :=
  P.extL.map_add f f'
theorem ext_smul (b : K) (f : S.Forms) :
    P.ext ((b • f : S.Forms) : S.Cl → S.V) = σ b • P.ext (f : S.Cl → S.V) :=
  P.extL.map_smulₛₗ b f
theorem ext_inj {f f' : S.Forms} (h : P.ext (f : S.Cl → S.V) = P.ext (f' : S.Cl → S.V)) : f = f' := by
  apply Subtype.ext; funext c
  apply coef_injective P
  rw [← P.ext_rep, ← P.ext_rep, h]
theorem ext_rg (hχ : ∀ k, ∃ b : K, σ b = (χ k : ℂ)) (hρ : ∀ γ x, ∃ x', P.coef x' = ρ γ (P.coef x))
    (f : S.Cl → S.V) (h : G) : InRg P (P.ext f h) := by
  obtain ⟨x', hx'⟩ := hρ (P.decG h) (f (P.decC h))
  exact InRg.smul (hχ _) ⟨x', hx'⟩
def Keeps (T : (G → W) →ₗ[ℂ] (G → W)) : Prop :=
  ∀ F ∈ AdForms ι ρ J χ, (∀ h, InRg P (F h)) → T F ∈ AdForms ι ρ J χ ∧ ∀ h, InRg P (T F h)
variable (hχ : ∀ k, ∃ b : K, σ b = (χ k : ℂ)) (hρ : ∀ γ x, ∃ x', P.coef x' = ρ γ (P.coef x))
  {T : (G → W) →ₗ[ℂ] (G → W)} (hT : Keeps P T)
include hχ hρ hT in
theorem keeps_ext (f : S.Forms) :
    T (P.ext (f : S.Cl → S.V)) ∈ AdForms ι ρ J χ ∧ ∀ h, InRg P (T (P.ext (f : S.Cl → S.V)) h) :=
  hT _ (ClassPres.extMem_holds P f) (ext_rg P hχ hρ _)
def trForm (f : S.Forms) : S.Forms :=
  ⟨fun c => cinv P (T (P.ext (f : S.Cl → S.V)) (P.y c)), by
    intro c g
    apply coef_injective P
    rw [P.coef_act, coef_cinv P ((keeps_ext P hχ hρ hT f).2 _)]
    exact P.adForms_fixed (keeps_ext P hχ hρ hT f).1 c g⟩
theorem ext_trForm (f : S.Forms) :
    P.ext ((trForm P hχ hρ hT f : S.Forms) : S.Cl → S.V) = T (P.ext (f : S.Cl → S.V)) :=
  P.adForms_ext (ClassPres.extMem_holds P _) (keeps_ext P hχ hρ hT f).1 fun c => by
    rw [P.ext_rep]; exact coef_cinv P ((keeps_ext P hχ hρ hT f).2 _)
def trE : Module.End K S.Forms where
  toFun := trForm P hχ hρ hT
  map_add' f f' := ext_inj P (by rw [ext_add, ext_trForm, ext_trForm, ext_trForm, ext_add, map_add])
  map_smul' b f := ext_inj P (by
    rw [ext_smul, ext_trForm, ext_trForm, ext_smul, RingHom.id_apply, map_smul])
theorem ext_trE (f : S.Forms) :
    P.ext ((trE P hχ hρ hT f : S.Forms) : S.Cl → S.V) = T (P.ext (f : S.Cl → S.V)) :=
  ext_trForm P hχ hρ hT f
end Tr
section Ops
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
def g0L {Q : Subgroup G} (ch : Q →* ℂˣ) (κ : Q) : (G → W) →ₗ[ℂ] (G → W) where
  toFun := g0Act ch κ
  map_add' F F' := by funext h; simp [g0Act, smul_add]
  map_smul' a F := by funext h; simp only [g0Act, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]
theorem reductionGroupAction_mul {Q : Subgroup G} (ch : Q →* ℂˣ) (κ κ' : Q) (F : G → W) :
    g0Act ch κ (g0Act ch κ' F) = g0Act ch (κ * κ') F := by
  funext h
  simp only [g0Act, Subgroup.coe_mul, mul_assoc, smul_smul, map_mul, _root_.mul_inv_rev, Units.val_mul, mul_comm]
theorem reductionGroupAction_one {Q : Subgroup G} (ch : Q →* ℂˣ) (F : G → W) : g0Act ch (1 : Q) F = F := by
  funext h; simp [g0Act]
theorem reductionGroupAction_mem_adelicForms {Q : Subgroup G} {G0 : Type} [Group G0] (red : Q →* G0) (hJ : J ≤ Q)
    (hker : ∀ q : Q, red q = 1 ↔ (q : G) ∈ J) (ch : Q →* ℂˣ) (hch : ∀ k : J, ch ⟨k, hJ k.2⟩ = χ k)
    (κ : Q) {F : G → W} (hF : F ∈ AdForms ι ρ J χ) : g0Act ch κ F ∈ AdForms ι ρ J χ := by
  have hF' : ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h) := hF
  intro γ h k
  let q : Q := κ⁻¹ * ⟨k, hJ k.2⟩ * κ
  have hq : (q : G) ∈ J := by
    rw [← hker]
    have : red ⟨k, hJ k.2⟩ = 1 := (hker _).2 k.2
    simp [q, map_mul, this]
  let k' : J := ⟨q, hq⟩
  have e : ι γ * h * (k : G) * (κ : G) = ι γ * (h * κ) * (k' : G) := by
    simp only [k', q, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hc : χ k' = χ k := by
    rw [← hch k', ← hch k]
    have : (⟨(k' : G), hJ k'.2⟩ : Q) = q := rfl
    rw [this]
    simp only [q, map_mul, map_inv]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  show (((ch κ)⁻¹ : ℂˣ) : ℂ) • F (ι γ * h * k * κ) = (χ k : ℂ) • ρ γ ((((ch κ)⁻¹ : ℂˣ) : ℂ) • F (h * κ))
  rw [e, hF', hc, map_smul, smul_comm]
theorem reductionGroupAction_eq_of_same_reduction {Q : Subgroup G} {G0 : Type} [Group G0] (red : Q →* G0) (hJ : J ≤ Q)
    (hker : ∀ q : Q, red q = 1 ↔ (q : G) ∈ J) (ch : Q →* ℂˣ) (hch : ∀ k : J, ch ⟨k, hJ k.2⟩ = χ k)
    {κ κ' : Q} (hκ : red κ = red κ') {F : G → W} (hF : F ∈ AdForms ι ρ J χ) :
    g0Act ch κ F = g0Act ch κ' F := by
  funext h
  exact lift_independent_action_holds ι ρ J χ red ch hJ hker hch κ κ' hκ F hF h
def dcL (A : Finset G) : (G → W) →ₗ[ℂ] (G → W) where
  toFun := dcOp A
  map_add' F F' := by funext h; simp [dcOp, Finset.sum_add_distrib]
  map_smul' a F := by funext h; simp [dcOp, Finset.smul_sum]
end Ops
section DC
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {J : Subgroup G} {x : G} {A : Finset G}
theorem mul_mem_dc (hDC : IsDC J x A) {u : G} (hu : u ∈ J) {a : G} (ha : a ∈ A) :
    ∃ k₁ k₂ : J, u * a = (k₁ : G) * x * k₂ := by
  obtain ⟨j₁, j₂, e⟩ := hDC.1 a ha
  exact ⟨⟨u, hu⟩ * j₁, j₂, by rw [e]; simp [mul_assoc]⟩
open Classical in

def pick (hDC : IsDC J x A) {u : G} (hu : u ∈ J) (a : G) : G :=
  if ha : a ∈ A then (hDC.2 (u * a) (mul_mem_dc hDC hu ha)).exists.choose else a
theorem pick_spec (hDC : IsDC J x A) {u : G} (hu : u ∈ J) {a : G} (ha : a ∈ A) :
    pick hDC hu a ∈ A ∧ (pick hDC hu a)⁻¹ * (u * a) ∈ J := by
  unfold pick; rw [dif_pos ha]
  exact (hDC.2 (u * a) (mul_mem_dc hDC hu ha)).exists.choose_spec
theorem pick_unique (hDC : IsDC J x A) {u : G} (hu : u ∈ J) {a b : G} (ha : a ∈ A) (hb : b ∈ A)
    (hab : b⁻¹ * (u * a) ∈ J) : pick hDC hu a = b :=
  (hDC.2 (u * a) (mul_mem_dc hDC hu ha)).unique (pick_spec hDC hu ha) ⟨hb, hab⟩
theorem pick_inv (hDC : IsDC J x A) {u : G} (hu : u ∈ J) {a : G} (ha : a ∈ A) :
    pick hDC (J.inv_mem hu) (pick hDC hu a) = a := by
  obtain ⟨h1, h2⟩ := pick_spec hDC hu ha
  refine pick_unique hDC _ h1 ha ?_
  have : a⁻¹ * (u⁻¹ * pick hDC hu a) = ((pick hDC hu a)⁻¹ * (u * a))⁻¹ := by group
  rw [this]; exact J.inv_mem h2
variable {χ : J →* ℂˣ} {ρ : Γ →* Module.End ℂ W}
theorem dcOp_mem (hDC : IsDC J x A) (Lc : Subgroup G) (hAL : ∀ a ∈ A, a ∈ Lc)
    (hsplit : ∀ k ∈ J, ∃ k₁ ∈ J, ∃ k₂ ∈ J, k₁ ∈ Lc ∧ k = k₁ * k₂ ∧ ∀ x ∈ Lc, Commute k₂ x)
    (hχL : ∀ k : J, (k : G) ∈ Lc → χ k = 1) {F : G → W} (hF : F ∈ AdForms ι ρ J χ) :
    dcOp A F ∈ AdForms ι ρ J χ := by
  have hF' : ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h) := hF
  intro γ h k
  obtain ⟨k₁, hk₁, k₂, hk₂, hk₁L, hk, hcomm⟩ := hsplit k k.2
  have hχk : χ k = χ ⟨k₂, hk₂⟩ := by
    have e : k = ⟨k₁, hk₁⟩ * ⟨k₂, hk₂⟩ := Subtype.ext hk
    rw [e, map_mul, hχL ⟨k₁, hk₁⟩ hk₁L, one_mul]
  have term : ∀ a ∈ A, F (ι γ * h * k * a) = (χ k : ℂ) • ρ γ (F (h * pick hDC hk₁ a)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := pick_spec hDC hk₁ ha
    set a' := pick hDC hk₁ a
    have hjL : a'⁻¹ * (k₁ * a) ∈ Lc :=
      Lc.mul_mem (Lc.inv_mem (hAL _ h1)) (Lc.mul_mem hk₁L (hAL _ ha))
    let j : J := ⟨a'⁻¹ * (k₁ * a), h2⟩
    have e : ι γ * h * (k : G) * a = ι γ * (h * a') * ((j * ⟨k₂, hk₂⟩ : J) : G) := by
      have hc : k₂ * a = a * k₂ := hcomm a (hAL a ha)
      simp only [j, Subgroup.coe_mul]
      rw [hk]
      calc ι γ * h * (k₁ * k₂) * a = ι γ * h * k₁ * (k₂ * a) := by group
        _ = ι γ * h * k₁ * (a * k₂) := by rw [hc]
        _ = _ := by group
    rw [e, hF', map_mul, hχL j hjL, one_mul, hχk]
  show ∑ a ∈ A, F (ι γ * h * k * a) = (χ k : ℂ) • ρ γ (∑ a ∈ A, F (h * a))
  rw [Finset.sum_congr rfl term, map_sum, Finset.smul_sum]
  exact Finset.sum_nbij' (pick hDC hk₁) (pick hDC (J.inv_mem hk₁))
    (fun a ha => (pick_spec hDC hk₁ ha).1) (fun a ha => (pick_spec hDC _ ha).1)
    (fun a ha => pick_inv hDC hk₁ ha)
    (fun a ha => by
      have := pick_inv hDC (J.inv_mem hk₁) ha
      simpa only [inv_inv] using this)
    (fun a ha => rfl)
end DC
section Main
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable (P : ClassPres ι S σ ρ J χ) (hχ : ∀ k, ∃ b : K, σ b = (χ k : ℂ))
  (hρ : ∀ γ x, ∃ x', P.coef x' = ρ γ (P.coef x))
  {Q : Subgroup G} {G0 : Type} [Group G0] (red : Q →* G0) (hsurj : Function.Surjective red) (hJ : J ≤ Q)
  (hker : ∀ q : Q, red q = 1 ↔ (q : G) ∈ J) (ch : Q →* ℂˣ) (hch : ∀ k : J, ch ⟨k, hJ k.2⟩ = χ k)
  (hchK : ∀ q, ∃ b : K, σ b = (ch q : ℂ))
include hker hch hchK in
theorem classPresentation_reductionAction_preserved (κ : Q) : Keeps P (g0L (W := W) ch κ) := by
  intro F hF hv
  refine ⟨reductionGroupAction_mem_adelicForms red hJ hker ch hch κ hF, fun h => ?_⟩
  show InRg P ((((ch κ)⁻¹ : ℂˣ) : ℂ) • F (h * κ))
  refine InRg.smul ?_ (hv _)
  rw [← map_inv]; exact hchK _
def actNew : Representation K G0 S.Forms where
  toFun g := trE P hχ hρ (classPresentation_reductionAction_preserved P red hJ hker ch hch hchK (hsurj g).choose)
  map_one' := by
    apply LinearMap.ext; intro f
    apply ext_inj P
    rw [ext_trE, Module.End.one_apply]
    show g0Act ch _ _ = _
    rw [reductionGroupAction_eq_of_same_reduction red hJ hker ch hch (κ' := 1) (by rw [(hsurj 1).choose_spec, map_one])
      (ClassPres.extMem_holds P f), reductionGroupAction_one]
  map_mul' g g' := by
    apply LinearMap.ext; intro f
    apply ext_inj P
    rw [Module.End.mul_apply, ext_trE, ext_trE, ext_trE]
    show g0Act ch _ _ = g0Act ch _ (g0Act ch _ _)
    rw [reductionGroupAction_mul, reductionGroupAction_eq_of_same_reduction red hJ hker ch hch (κ' := (hsurj g).choose * (hsurj g').choose)
      (by rw [map_mul, (hsurj g).choose_spec, (hsurj g').choose_spec, (hsurj (g * g')).choose_spec])
      (ClassPres.extMem_holds P f)]
theorem actNew_eq (g : G0) (κ : Q) (hκ : red κ = g) (f : S.Forms) :
    P.ext ((actNew P hχ hρ red hsurj hJ hker ch hch hchK g f : S.Forms) : S.Cl → S.V) =
      g0Act ch κ (P.ext (f : S.Cl → S.V)) := by
  show P.ext ((trE P hχ hρ _ f : S.Forms) : S.Cl → S.V) = _
  rw [ext_trE]
  show g0Act ch _ _ = _
  exact reductionGroupAction_eq_of_same_reduction red hJ hker ch hch (by rw [(hsurj g).choose_spec, hκ]) (ClassPres.extMem_holds P f)
def actTieNew : ActTie ι P Q ch (actNew P hχ hρ red hsurj hJ hker ch hch hchK) where
  red := red
  red_surj := hsurj
  red_ker := hker
  act_eq g κ hκ f := actNew_eq P hχ hρ red hsurj hJ hker ch hch hchK g κ hκ f
end Main
section Hecke
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable (P : ClassPres ι S σ ρ J χ) (hχ : ∀ k, ∃ b : K, σ b = (χ k : ℂ))
  (hρ : ∀ γ x, ∃ x', P.coef x' = ρ γ (P.coef x))
  {S₀ : CSD K} {χ₀ : J →* ℂˣ} {P₀ : ClassPres ι S₀ σ ρ J χ₀} {I : Type} {op : I → Module.End K S₀.Forms}
  {inR : I → Prop} {isT isLoc : I → G → Prop} (H : HeckeTie ι P₀ op inR isT isLoc)
  (hloc : ∀ i, inR i → ∃ Lc : Subgroup G, (∀ x, isLoc i x → x ∈ Lc) ∧
    (∀ k ∈ J, ∃ k₁ ∈ J, ∃ k₂ ∈ J, k₁ ∈ Lc ∧ k = k₁ * k₂ ∧ ∀ x ∈ Lc, Commute k₂ x) ∧
    ∀ k : J, (k : G) ∈ Lc → χ k = 1)
include hloc in
theorem keeps_dc (i : I) (hi : inR i) : Keeps P (dcL (W := W) (H.hA i)) := by
  obtain ⟨Lc, hL1, hL2, hL3⟩ := hloc i hi
  intro F hF hv
  refine ⟨dcOp_mem (H.hDC i hi) Lc (fun a ha => hL1 _ (H.hA_loc i hi a ha)) hL2 hL3 hF, fun h => ?_⟩
  exact InRg.sum _ _ fun a _ => hv _
open Classical in

def opNew (one : I → Prop) (i : I) : Module.End K S.Forms :=
  if hi : inR i then trE P hχ hρ (keeps_dc P H hloc i hi) else if one i then 1 else 0
def heckeNew (one : I → Prop) : HeckeTie ι P (opNew P hχ hρ H hloc one) inR isT isLoc where
  hx := H.hx
  hA := H.hA
  hx_ok := H.hx_ok
  hA_loc := H.hA_loc
  chi_loc i hi k hk := by
    obtain ⟨Lc, hL1, _, hL3⟩ := hloc i hi
    exact hL3 k (hL1 _ hk)
  hDC := H.hDC
  op_eq i hi f := by
    unfold opNew
    rw [dif_pos hi, ext_trE]
    rfl
end Hecke
end GlobalTheory.CharChange
namespace GlobalTheory
open Formalism.IndefR.Bridge GlobalTheory.CharChange
end GlobalTheory


