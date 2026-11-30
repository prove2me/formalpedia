-- Prove2me | Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:51:03.145865+00:00
-- url     : https://prove2.me/theorems/bca965d6-3166-5dd0-9c26-67fc980fbb0b
-- title:
--   Family Mass Volume Identity Of Class Decomp
-- statement:
--   Definitions and structural lemmas for Family Mass Volume Identity Of Class Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
def stab (Γ K : Subgroup G) (g : G) : Set Γ := {γ | g⁻¹ * ((γ : G) * g) ∈ K}
def hit (Γ K : Subgroup G) (g x : G) : Set Γ := {γ | g⁻¹ * ((γ : G) * x) ∈ K}
def hitEquiv {Γ K : Subgroup G} (gj : G) (δ : Γ) (k : K) :
    hit Γ K gj ((δ : G) * gj * k) ≃ stab Γ K gj where
  toFun γ := ⟨γ.1 * δ, by
    have h := K.mul_mem γ.2 (K.inv_mem k.2)
    simp only [stab, Set.mem_ofPred_eq, Subgroup.coe_mul]
    convert h using 1; group⟩
  invFun γ := ⟨γ.1 * δ⁻¹, by
    have h := K.mul_mem γ.2 k.2
    simp only [hit, Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv]
    convert h using 1; group⟩
  left_inv γ := by ext; simp
  right_inv γ := by ext; simp
section Inst
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Inst
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem mapAlg_mul {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) {n : ℕ} (X Y : Matrix (Fin n) (Fin n) A) : (X * Y).map φ = X.map φ * Y.map φ := by
  ext i j
  simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
theorem mapAlg_one {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) {n : ℕ} : (1 : Matrix (Fin n) (Fin n) A).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
section Mats
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
theorem HA_mat_mul (h h' : HA (AF F) σ J) : HA.mat (AF F) σ J (h * h') = HA.mat (AF F) σ J h * HA.mat (AF F) σ J h' :=
  rfl
theorem HA_mat_one : HA.mat (AF F) σ J 1 = 1 := rfl
theorem finMat_mul (h h' : HA (AF F) σ J) : finMat σ J (h * h') = finMat σ J h * finMat σ J h' := by
  first
    | simp [finMat, HA_mat_mul, Units.val_mul, mapAlg_mul, Matrix.map_mul]
    | (unfold finMat; rw [HA_mat_mul]; done)
theorem finMat_one : finMat σ J (1 : HA (AF F) σ J) = 1 := by
  first
    | simp [finMat, HA_mat_one, mapAlg_one, Matrix.map_one]
    | (unfold finMat; rw [HA_mat_one]; done)
theorem infMat_mul (θ : Ainf F ⊗[F] E →+* ℂ) (h h' : HA (AF F) σ J) :
    infMat σ J θ (h * h') = infMat σ J θ h * infMat σ J θ h' := by
  first
    | simp [infMat, HA_mat_mul, Units.val_mul, mapAlg_mul, Matrix.map_mul]
    | (unfold infMat; rw [HA_mat_mul]; done)
theorem infMat_one (θ : Ainf F ⊗[F] E →+* ℂ) : infMat σ J θ (1 : HA (AF F) σ J) = 1 := by
  first
    | simp [infMat, HA_mat_one, mapAlg_one, Matrix.map_one]
    | (unfold infMat; rw [HA_mat_one]; done)
end Mats
theorem UpqT_mat_mul {P Q : ℕ} (b c : UpqT P Q) : UpqT.mat (b * c) = UpqT.mat b * UpqT.mat c := rfl
theorem UpqT_mat_one {P Q : ℕ} : UpqT.mat (1 : UpqT P Q) = 1 := rfl
def KSet (D : D7) (W : HSpace D.host.E) (P Q : ℕ)
    (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin W.rank) ℂ) : Set (HA (AF D.host.F) D.sp.cm.sig W.gram) :=
  {h | (∀ y, y ∈ latHat D.host.F D.host.E (L0c D W) ↔
          (finMat D.sp.cm.sig W.gram h).mulVec y ∈ latHat D.host.F D.host.E (L0c D W)) ∧
        ∀ ρ, ∃ b ∈ (Set.univ : Set (UpqT P Q)), UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig W.gram (θ ρ) h}
def KSub (D : D7) (W : HSpace D.host.E) (P Q : ℕ)
    (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin W.rank) ℂ) : Subgroup (HA (AF D.host.F) D.sp.cm.sig W.gram) where
  carrier := KSet D W P Q θ A
  mul_mem' := by
    intro h h' hh hh'
    refine ⟨fun y => ?_, fun ρ => ?_⟩
    · rw [finMat_mul, ← Matrix.mulVec_mulVec, hh'.1 y]
      exact hh.1 _
    · obtain ⟨b, -, hb⟩ := hh.2 ρ
      obtain ⟨b', -, hb'⟩ := hh'.2 ρ
      refine ⟨b * b', Set.mem_univ _, ?_⟩
      rw [UpqT_mat_mul, infMat_mul, Matrix.mul_assoc, hb', ← Matrix.mul_assoc, hb, Matrix.mul_assoc]
  one_mem' := by
    refine ⟨fun y => ?_, fun ρ => ⟨1, Set.mem_univ _, ?_⟩⟩
    · rw [finMat_one, Matrix.one_mulVec]
    · rw [UpqT_mat_one, infMat_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := by
    intro h hh
    refine ⟨fun y => ?_, fun ρ => ?_⟩
    · have e : (finMat D.sp.cm.sig W.gram h).mulVec ((finMat D.sp.cm.sig W.gram h⁻¹).mulVec y) = y := by
        rw [Matrix.mulVec_mulVec, ← finMat_mul, mul_inv_cancel, finMat_one, Matrix.one_mulVec]
      have := hh.1 ((finMat D.sp.cm.sig W.gram h⁻¹).mulVec y)
      rw [e] at this
      exact this.symm
    · obtain ⟨b, -, hb⟩ := hh.2 ρ
      refine ⟨b⁻¹, Set.mem_univ _, ?_⟩
      have e1 : infMat D.sp.cm.sig W.gram (θ ρ) h * infMat D.sp.cm.sig W.gram (θ ρ) h⁻¹ = 1 := by
        rw [← infMat_mul, mul_inv_cancel, infMat_one]
      have e2 : UpqT.mat b⁻¹ * UpqT.mat b = 1 := by
        rw [← UpqT_mat_mul, inv_mul_cancel, UpqT_mat_one]
      calc UpqT.mat b⁻¹ * A ρ
          = UpqT.mat b⁻¹ * (A ρ * (infMat D.sp.cm.sig W.gram (θ ρ) h * infMat D.sp.cm.sig W.gram (θ ρ) h⁻¹)) := by
            rw [e1, Matrix.mul_one]
        _ = (UpqT.mat b⁻¹ * UpqT.mat b) * A ρ * infMat D.sp.cm.sig W.gram (θ ρ) h⁻¹ := by
            rw [← Matrix.mul_assoc (A ρ), ← hb]; simp only [Matrix.mul_assoc]
        _ = A ρ * infMat D.sp.cm.sig W.gram (θ ρ) h⁻¹ := by rw [e2, Matrix.one_mul]
abbrev GamA (D : D7) (W : HSpace D.host.E) : Subgroup (HA (AF D.host.F) D.sp.cm.sig W.gram) :=
  HFinIn (AF D.host.F) D.sp.cm.sig W.gram
def DefClassDecomp (D : D7) : Prop :=
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) →
  ∀ θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ), (∀ ρ, IsInfEmb (embOf D ρ) (θ ρ)) →
  ∀ A : D.what₂.Tau → Matrix (Fin W.rank ⊕ Fin 0) (Fin W.rank) ℂ,
    (∀ ρ, (A ρ).conjTranspose * Formalism.UG.Jpq W.rank 0 * A ρ = W.gram.map (embOf D ρ)) →
    MeasurableSet (KSub D W W.rank 0 θ A : Set (HA (AF D.host.F) D.sp.cm.sig W.gram)) ∧
    ∃ (n : ℕ) (g : Fin n → HA (AF D.host.F) D.sp.cm.sig W.gram),
      (∀ x, ∃ i, ∃ γ : GamA D W, ∃ k : KSub D W W.rank 0 θ A, x = (γ : HA (AF D.host.F) D.sp.cm.sig W.gram) * g i * k) ∧
      (∀ i j (γ γ' : GamA D W) (k k' : KSub D W W.rank 0 θ A),
        (γ : HA (AF D.host.F) D.sp.cm.sig W.gram) * g i * k = (γ' : HA (AF D.host.F) D.sp.cm.sig W.gram) * g j * k' →
          i = j) ∧
      (∀ i, (Unfold.stab (GamA D W) (KSub D W W.rank 0 θ A) (g i)).Finite) ∧
      ∑ i, ((Nat.card (Unfold.stab (GamA D W) (KSub D W W.rank 0 θ A) (g i)) : ℝ))⁻¹ = Formalism.HermitianLatticesTheory.mass W.hT W.L0
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes


