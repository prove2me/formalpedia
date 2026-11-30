-- Prove2me | Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:32.247684+00:00
-- url     : https://prove2.me/theorems/a3fd5d12-d3e3-5b63-8c85-d04582ec098f
-- title:
--   Phi Pg Rank Zero Holds
-- statement:
--   Definitions and structural lemmas for Phi Pg Rank Zero Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d1.hex_3d.Thm_GlobalTheory_CompanionTheory_MirLevi_decomp
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_CompanionTheory_MirLevi_uv_zero
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
namespace GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
theorem uv_mem (N : ℕ) (a : Fin N → k) : uv N a ∈ MirUin k N := by
  show ((uv N a : Mir k N) : GL (Fin (N + 1)) k) ∈ MirU k N
  exact ⟨_, rfl⟩
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
theorem mem_HPG_zero_iff (n : ℕ) (g : Mir k (0 + n)) :
    g ∈ HPG k 0 n ↔ ∀ b : Fin n, ((g : GL (Fin (0 + n + 1)) k) : Matrix (Fin (0 + n + 1)) (Fin (0 + n + 1)) k)
      (ePG 0 n ⟨true, b⟩) (Fin.last (0 + n)) = 0 := by
  show (g : GL (Fin (0 + n + 1)) k) ∈ parab k (ePG 0 n) ↔ _
  rw [mem_parab_iff]
  constructor
  · intro h b
    have := h true false b (Fin.last 0) (by decide)
    rwa [ePG_false_last] at this
  · intro h a c i j hac
    obtain ⟨rfl, rfl⟩ : a = true ∧ c = false := by
      revert hac; cases a <;> cases c <;> decide
    have hj : j = Fin.last 0 := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    subst hj
    rw [ePG_false_last]
    exact h i
theorem HPG_zero (n : ℕ) : HPG k 0 n = LH k (0 + n) := by
  ext g
  rw [mem_HPG_zero_iff]
  constructor
  · intro h
    have hc : colv g = 0 := by
      funext i
      have hne : Fin.castSucc i ≠ Fin.last (0 + n) := Fin.castSucc_ne_last i
      obtain ⟨⟨a, b⟩, hab⟩ := (ePG 0 n).surjective (Fin.castSucc i)
      cases a with
      | false =>
        exfalso
        apply hne
        rw [← hab]
        exact (ePG_false_eq_last_iff 0 n b).2 (Fin.ext (by have := b.2; simp only [Fin.val_last]; omega))
      | true =>
        have := h b
        rw [hab] at this
        exact this
    have hv : mvec g = 0 := by simp [mvec, hc]
    refine ⟨mirabolicProjection k _ g, ?_⟩
    conv_rhs => rw [decomp g, hv, uv_zero, mul_one]
  · rintro ⟨m, rfl⟩ b
    have hne : ePG 0 n ⟨true, b⟩ ≠ Fin.last (0 + n) := by
      intro e
      have := (ePG 0 n).injective (e.trans (ePG_false_last 0 n).symm)
      simp at this
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 hne
    rw [← hi]
    show glEmbMat k _ (m : Matrix _ _ k) (Fin.castSucc i) (Fin.last _) = 0
    simp [glEmbMat]
theorem mirabolicParabolic_zero_left_eq_top (t : ℕ) : MirabolicParabolic k 0 t = ⊤ := by
  rw [eq_top_iff]
  intro g _
  show (g : GL (Fin (0 + t + 1)) k) ∈ parab k (eGP 0 t)
  rw [mem_parab_iff]
  intro a c i j hac
  obtain ⟨rfl, rfl⟩ : a = true ∧ c = false := by
    revert hac; cases a <;> cases c <;> decide
  exact j.elim0
instance subsingleton_Mir0 : Subsingleton (Mir k 0) := by
  refine ⟨fun a b => Subtype.ext (Units.ext ?_)⟩
  ext i j
  have ha := congrFun ((mem_Mir_iff k _).1 a.2) (Fin.last 0)
  have hb := congrFun ((mem_Mir_iff k _).1 b.2) (Fin.last 0)
  have hi : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
  have hj : j = Fin.last 0 := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
  subst hi hj
  exact (ha.trans hb.symm)
instance subsingleton_GL0 : Subsingleton (GL (Fin 0) k) :=
  ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
theorem twKer_zero (τ : MRep k 0) : twKer τ.ρ (MirUin k 0) 1 = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, rfl⟩
  have : (u : Mir k 0) = 1 := Subsingleton.elim _ _
  simp [this]
def eMk (τ : MRep k 0) : τ.V ≃ₗ[ℂ] (psiN τ).V :=
  (Submodule.quotEquivOfEqBot _ (twKer_zero τ)).symm
section Final
variable {t : ℕ} (τ : MRep k 0) (σ : GRep k (t + 1))
abbrev rho0 : Representation ℂ (HPG k 0 (t + 1)) (τ.V ⊗[ℂ] σ.V) :=
  (extTensor (mtw τ (((t + 1 : ℕ) : ℝ) / 2)).ρ (σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).ρ).comp (pgProj k 0 (t + 1))
abbrev rhoR : Representation ℂ (MirabolicParabolic k 0 t) ((psiN τ).V ⊗[ℂ] σ.V) :=
  (extTensor ((psiN τ).tw (((t + 1 : ℕ) : ℝ) / 2)).ρ (mtw (gres σ) (-((0 : ℕ) : ℝ) / 2)).ρ).comp (gpProj k 0 t)
theorem hlv (t : ℕ) (m : Mir k (0 + t)) : levi k (0 + t + 1) (m : GL (Fin (0 + t + 1)) k) ∈ HPG k 0 (t + 1) := by
  have h : HPG k 0 (t + 1) = LH k (0 + t + 1) := HPG_zero (t + 1)
  rw [h]
  exact ⟨_, rfl⟩
def iotaH (t : ℕ) : Mir k (0 + t) →* HPG k 0 (t + 1) :=
  ((levi k (0 + t + 1)).comp (Mir k (0 + t)).subtype).codRestrict _ (hlv t)
def iotaG (t : ℕ) : Mir k (0 + t) →* MirabolicParabolic k 0 t :=
  (MonoidHom.id _).codRestrict _ (fun m => by rw [mirabolicParabolic_zero_left_eq_top]; trivial)
end Final
end GlobalTheory.CompanionTheory.MirLevi


