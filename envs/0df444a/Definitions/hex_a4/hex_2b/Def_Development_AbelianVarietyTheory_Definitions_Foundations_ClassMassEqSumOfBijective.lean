-- Prove2me | Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:01:16.868474+00:00
-- url     : https://prove2.me/theorems/a42b01d3-d0f0-5bf8-8de2-c20aacbb8421
-- title:
--   Class Mass Eq Sum Of Bijective
-- statement:
--   Definitions and structural lemmas for Class Mass Eq Sum Of Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_fc.hex_60.Thm_Formalism_UG_Final_UJTransport
import Theorems.hex_67.hex_fa.Thm_Formalism_UG_P_card_stabAt_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.UG
namespace GlobalTheory.Mass
section Abstract
variable {G : Type} [Group G]
def stabOrder (Γ K : Subgroup G) : ClassSet Γ K → ℕ :=
  Quotient.lift (fun g => Nat.card (stabAt Γ K g)) fun a b h => by
    obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.rel_iff.1 h
    exact (Formalism.UG.P.card_stabAt_mul Γ K a ⟨γ, hγ⟩ ⟨k, hk⟩).symm
@[simp] theorem stabOrder_mk (Γ K : Subgroup G) (g : G) :
    stabOrder Γ K (DoubleCoset.mk Γ K g) = Nat.card (stabAt Γ K g) := rfl
def FiniteClasses (Γ K : Subgroup G) : Prop :=
  Finite (ClassSet Γ K) ∧ ∀ g : G, Finite (stabAt Γ K g)
def classMass (Γ K : Subgroup G) : ℝ := ∑ᶠ c : ClassSet Γ K, ((stabOrder Γ K c : ℝ))⁻¹
variable {Γ K K' : Subgroup G}
theorem one_mem_stabAt (Γ K : Subgroup G) (g : G) : (1 : Γ) ∈ stabAt Γ K g := by simp [stabAt]
theorem classMass_eq_sum [Fintype (ClassSet Γ K)] :
    classMass Γ K = ∑ c : ClassSet Γ K, ((stabOrder Γ K c : ℝ))⁻¹ := finsum_eq_sum_of_fintype _
theorem classMass_eq_sum_of_bijective {ι : Type*} [Fintype ι] (g : ι → G)
    (hg : Function.Bijective fun i => (DoubleCoset.mk Γ K (g i) : ClassSet Γ K)) :
    classMass Γ K = ∑ i, ((Nat.card (stabAt Γ K (g i)) : ℝ))⁻¹ := by
  rw [classMass, ← finsum_comp _ hg, finsum_eq_sum_of_fintype]
  rfl
theorem classMass_of_isNeat [Finite (ClassSet Γ K)] (h : IsNeat Γ K) :
    classMass Γ K = Nat.card (ClassSet Γ K) := by
  haveI := Fintype.ofFinite (ClassSet Γ K)
  have : ∀ c, stabOrder Γ K c = 1 := fun c => by
    induction c using Quotient.inductionOn' with
    | h g => change Nat.card (stabAt Γ K g) = 1; rw [h g]; simp
  simp [classMass_eq_sum, this]
section Transport
variable {G' : Type} [Group G'] (π : G →* G') (Γ : Subgroup G) (L : Subgroup G')
end Transport
end Abstract
section Unitary
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
section Swap
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
def ratIn : Subgroup (HA R σ J) := HFinIn R σ J
def swapTens (F E R : Type) [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] : R ⊗[F] E ≃+* E ⊗[F] R := (Algebra.TensorProduct.comm F R E).toRingEquiv
theorem swapTens_sig (x : R ⊗[F] E) :
    swapTens F E R (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ x) = Formalism.UG.sigR σ R (swapTens F E R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a x => rfl
theorem exists_swapPts : ∃ e : HA R σ J ≃* UPts σ J R,
    ∀ g, (e g : GL (Fin M) (E ⊗[F] R)) = bc (swapTens F E R : R ⊗[F] E →+* E ⊗[F] R) (HA.mat R σ J g) :=
  Formalism.UG.Final.UJTransport _ _ (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ) (Formalism.UG.sigR σ R) (swapTens F E R)
    (RingHom.ext (swapTens_sig R σ)) (JR R J)
def swapPts : HA R σ J ≃* UPts σ J R := (exists_swapPts R σ J).choose
end Swap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
def unitaryMass (K : Subgroup (HA (Af F) σ J)) : ℝ :=
  classMass (ratIn (Af F) σ J) K
def intTens (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    Subring (Af F ⊗[F] E) :=
  (tensInt (F := F) (Af F) (intOE E) (intAd F)).comap (swapTens F E (Af F) : Af F ⊗[F] E →+* E ⊗[F] Af F)
def stdLevel : Subgroup (HA (Af F) σ J) :=
  ((levelAf σ J).subgroupOf (UPts σ J (Af F))).comap (swapPts (Af F) σ J : HA (Af F) σ J →* UPts σ J (Af F))
variable {σ J}
end Unitary
section Adelic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
def IsFinProj (π : HA (AF F) σ J →* HA (Af F) σ J) : Prop :=
  ∀ g, HA.mat (Af F) σ J (π g) =
    bc (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)).toRingHom (HA.mat (AF F) σ J g)
variable {σ J} {π : HA (AF F) σ J →* HA (Af F) σ J}
end Adelic
theorem classMass_top_top (G : Type) [Group G] :
    classMass (⊤ : Subgroup G) ⊤ = ((Nat.card G : ℝ))⁻¹ := by
  rw [classMass_eq_sum_of_bijective (ι := Unit) (fun _ => 1) ⟨fun _ _ _ => rfl, fun c => ?_⟩]
  · have : stabAt (⊤ : Subgroup G) ⊤ 1 = Set.univ := Set.eq_univ_of_forall fun _ => Subgroup.mem_top _
    simp [this]
  · induction c using Quotient.inductionOn' with
    | h g => exact ⟨(), (DoubleCoset.eq ⊤ ⊤ _ _).2 ⟨g, trivial, 1, trivial, by simp⟩⟩
theorem classMass_bot {G : Type} [Group G] (K : Subgroup G) [K.FiniteIndex] :
    classMass (⊥ : Subgroup G) K = K.index := by
  have e : ClassSet (⊥ : Subgroup G) K = (G ⧸ K) := DoubleCoset.left_bot_eq_left_quot K
  haveI : Finite (ClassSet (⊥ : Subgroup G) K) := by rw [e]; infer_instance
  rw [classMass_of_isNeat fun g => Set.eq_singleton_iff_unique_mem.2
    ⟨one_mem_stabAt _ _ _, fun _ _ => Subsingleton.elim _ _⟩, e]
  rfl
example : classMass (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊤ = 1 / 6 := by
  rw [classMass_top_top, Nat.card_eq_fintype_card, Fintype.card_perm]
  norm_num [Nat.factorial]
example : classMass (⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊥ = 6 := by
  rw [classMass_bot, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm]
  norm_num [Nat.factorial]
example : ¬ FiniteClasses (⊤ : Subgroup (Multiplicative ℤ)) ⊤ := fun h => by
  haveI := h.2 1
  exact not_finite_iff_infinite.2 inferInstance (Finite.of_injective
    (fun n : Multiplicative ℤ => (⟨⟨n, trivial⟩, Subgroup.mem_top _⟩ : stabAt (⊤ : Subgroup (Multiplicative ℤ)) ⊤ 1))
    fun x y e => congrArg (fun z => z.1.1) e)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes in

example {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (J : Matrix (Fin 0) (Fin 0) E) : unitaryMass σ J ⊤ = 1 := by
  haveI : Subsingleton (HA (Af F) σ J) := ⟨fun x y => Subtype.ext (Units.ext (Subsingleton.elim _ _))⟩
  rw [unitaryMass, Subsingleton.elim (ratIn (Af F) σ J) ⊥, classMass_bot]
  simp
end GlobalTheory.Mass


