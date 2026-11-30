-- Prove2me | solution 1 for GlobalTheory.GaugeEx.stepRel_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:15.571804+00:00
-- url     : https://prove2.me/submissions/a54ed4a5-3f40-453d-b9af-c4ede67f16e8

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis
import Theorems.hex_68.hex_5e.Thm_GlobalTheory_GaugeEx_StepTr_stepData_basis
import Theorems.hex_01.hex_bd.Thm_GlobalTheory_GaugeEx_StepTr_lrAct_one
import Theorems.hex_b8.hex_36.Thm_GlobalTheory_GaugeEx_StepTr_map_frame
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_GaugeEx_StepTr_frame_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c9.hex_49.Thm_GlobalTheory_T_stdHermitianFibreProduct_change_of_basis
import Theorems.hex_26.hex_7e.Thm_GlobalTheory_T_unitary_group_points_equiv_of_change_of_basis
import Theorems.hex_3b.hex_d8.Thm_GlobalTheory_T_unitary_stabilizer_anisotropic_vector_equiv_complement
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory.GaugeEx.StepTr
namespace GlobalTheory.GaugeEx
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ) (J J₂ : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (x : Fin 1 → Fin (M + 1) → E) (a : F) (B : Matrix (Fin (M + 1)) (Fin M) E) (J' : Matrix (Fin M) (Fin M) E) (x₂ : Fin 1 → Fin (M + 1) → E) (B₂ : Matrix (Fin (M + 1)) (Fin M) E) (J₂' : Matrix (Fin M) (Fin M) E) (P : GL (Fin (M + 1)) E) (Q : GL (Fin M) E) (eP : HA (AF F) σ J ≃* HA (AF F) σ J₂) (eQ : HA (AF F) σ J' ≃* HA (AF F) σ J₂') (μ : Measure (HA (AF F) σ J)) (μ' : Measure (HA (AF F) σ J')), StepData σ J x a B J' → J₂ = Formalism.UG.cT (σ : E →+* E) (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E) * J * (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E) → J₂' = Formalism.UG.cT (σ : E →+* E) (Q : Matrix (Fin M) (Fin M) E) * J' * (Q : Matrix (Fin M) (Fin M) E) → (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E).mulVec (x₂ 0) = x 0 → (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E) * B₂ = B * (Q : Matrix (Fin M) (Fin M) E) → (∀ g, FrameRel J J₂ (P : Matrix (Fin (M + 1)) (Fin (M + 1)) E) g (eP g)) → (∀ g, FrameRel J' J₂' (Q : Matrix (Fin M) (Fin M) E) g (eQ g)) → StepRel s σ J x a B J' μ μ' → StepData σ J₂ x₂ a B₂ J₂' ∧ StepRel s σ J₂ x₂ a B₂ J₂' (μ.map eP) (μ'.map eQ) := by
  intro F E iF nF iE nE iA σ hCM d b s M J J₂ x a B J' x₂ B₂ J₂' P Q eP eQ μ μ' hSD hJ₂ hJ₂' hx hB
    hePF heQF hR
  have hσ : ∀ z, σ (σ z) = z := by
    intro z
    let τ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
    apply τ.injective
    rw [hCM.2.2.2 τ, hCM.2.2.2 τ, star_star]
  haveI : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hCM.2.2.1
  have hSD₂ : StepData σ J₂ x₂ a B₂ J₂' := by
    subst hJ₂ hJ₂'
    exact stepData_basis σ hσ P Q hSD hx hB
  refine ⟨hSD₂, ?_⟩
  intro ν₂ hν₂ e₂ he₂
  let PA : GL (Fin (M + 1)) (AF F ⊗[F] E) := Matrix.GeneralLinearGroup.map (inclR (AF F)) P
  let QA : GL (Fin M) (AF F ⊗[F] E) := Matrix.GeneralLinearGroup.map (inclR (AF F)) Q
  let L := tupHomeo (n := 1) PA
  have hL : lrAct ((P : Matrix (Fin (M + 1)) (Fin (M + 1)) E).map (inclR (AF F)))
      (1 : Matrix (Fin 1) (Fin 1) (AF F ⊗[F] E)) = ⇑L := lrAct_one PA
  have hν : IsStdX s σ J a (ν₂.map L) := by
    have h := GlobalTheory.T.stdHermitianFibreProduct_change_of_basis F E σ hCM d b s (M + 1) J J₂ P a ν₂ hJ₂ hν₂
    rwa [hL] at h
  have hcP := (GlobalTheory.T.unitary_group_points_equiv_of_change_of_basis F E σ (AF F) (M + 1) J J₂ P hJ₂).2 eP (fun g => hePF g)
  have hcQ := (GlobalTheory.T.unitary_group_points_equiv_of_change_of_basis F E σ (AF F) M J' J₂' Q hJ₂').2 eQ (fun g => heQF g)
  have hc₂ := (GlobalTheory.T.unitary_stabilizer_anisotropic_vector_equiv_complement F E σ hCM (AF F) M J₂ x₂ a B₂ J₂' hSD₂).2.2 e₂ (fun g => he₂ g)
  have hF : ∀ g : HA (AF F) σ J,
      (↑(HA.mat (AF F) σ J g) : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) *
          (PA : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) =
        (PA : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) *
          (↑(HA.mat (AF F) σ J₂ (eP g)) : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) :=
    fun g => hePF g
  have hsm1 : ∀ (g : HA (AF F) σ J) (Z : Fin 1 → Fin (M + 1) → AF F ⊗[F] E) (i : Fin 1),
      (g • Z) i = Matrix.mulVec (↑(HA.mat (AF F) σ J g) : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) (Z i) :=
    fun _ _ _ => rfl
  have hsm2 : ∀ (g : HA (AF F) σ J₂) (Z : Fin 1 → Fin (M + 1) → AF F ⊗[F] E) (i : Fin 1),
      (g • Z) i = Matrix.mulVec (↑(HA.mat (AF F) σ J₂ g) : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) (Z i) :=
    fun _ _ _ => rfl
  have hLa : ∀ (Z : Fin 1 → Fin (M + 1) → AF F ⊗[F] E) (i : Fin 1),
      L Z i = Matrix.mulVec (PA : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) (Z i) := fun _ _ => rfl
  have hX : ∀ i, Matrix.mulVec (PA : Matrix (Fin (M + 1)) (Fin (M + 1)) (AF F ⊗[F] E)) (ratTup (AF F) x₂ i) =
      ratTup (AF F) x i := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    funext k
    change (Matrix.mulVec ((P : Matrix (Fin (M + 1)) (Fin (M + 1)) E).map (inclR (AF F)))
      (fun j => inclR (AF F) (x₂ 0 j))) k = inclR (AF F) (x 0 k)
    rw [← hx, RingHom.map_mulVec]
    rfl
  have hLX : L (ratTup (AF F) x₂) = ratTup (AF F) x := funext fun i => (hLa _ i).trans (hX i)
  have hint : ∀ (g : HA (AF F) σ J) (Z : Fin 1 → Fin (M + 1) → AF F ⊗[F] E),
      L (eP g • Z) = g • L Z := by
    intro g Z
    funext i
    rw [hLa, hsm2, hsm1, hLa, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hF g]
  have hmem : ∀ g : HA (AF F) σ J, g ∈ Hstab (AF F) σ J x ↔ eP g ∈ Hstab (AF F) σ J₂ x₂ := by
    intro g
    simp only [Hstab, MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      apply L.injective
      rw [hint, hLX, h]
    · intro h
      rw [← hLX, ← hint, h]
  let ePr : Hstab (AF F) σ J x ≃* Hstab (AF F) σ J₂ x₂ :=
    { toFun := fun g => ⟨eP g, (hmem g).1 g.2⟩
      invFun := fun g => ⟨eP.symm g, (hmem _).2 (by rw [MulEquiv.apply_symm_apply]; exact g.2)⟩
      left_inv := fun g => Subtype.ext (eP.symm_apply_apply _)
      right_inv := fun g => Subtype.ext (eP.apply_symm_apply _)
      map_mul' := fun g h => Subtype.ext (map_mul eP _ _) }
  let e : Hstab (AF F) σ J x ≃* HA (AF F) σ J' := ePr.trans (e₂.trans eQ.symm)
  have he : ∀ g : Hstab (AF F) σ J x, FrameRel J J' B (g : HA (AF F) σ J) (e g) := by
    intro g
    have h3 : FrameRel J' J₂' (Q : Matrix (Fin M) (Fin M) E) (e g) (e₂ (ePr g)) := by
      have h := heQF (e g)
      rwa [show eQ (e g) = e₂ (ePr g) from eQ.apply_symm_apply _] at h
    exact frame_alg (Q := QA) (map_frame (inclR (AF F)) hB) (hePF g) (he₂ (ePr g)) h3
  intro f hf s₂ hs₂
  have hsec : ∀ y, (∃ g : HA (AF F) σ J, g • ratTup (AF F) x = y) →
      eP.symm (s₂ (L.symm y)) • ratTup (AF F) x = y := by
    rintro y ⟨g, rfl⟩
    have h2 : eP g • ratTup (AF F) x₂ = L.symm (g • ratTup (AF F) x) := by
      rw [← hLX, ← hint, Homeomorph.symm_apply_apply]
    have h3 := hs₂ _ ⟨eP g, h2⟩
    generalize hY : L.symm (g • ratTup (AF F) x) = Y at h3 ⊢
    rw [← hLX, ← hint (eP.symm (s₂ Y)), MulEquiv.apply_symm_apply, h3, ← hY,
      Homeomorph.apply_symm_apply, hLX]
  have hPm : Measurable eP := hcP.1.measurable
  have hQm : Measurable eQ := hcQ.1.measurable
  have h2m : Measurable e₂.symm := by
    have hm : Measurable fun k : HA (AF F) σ J₂' => ((e₂.symm k : Hstab (AF F) σ J₂ x₂) : HA (AF F) σ J₂) :=
      (continuous_subtype_val.comp hc₂.2).measurable
    exact hm.subtype_mk
  have hesm : Measurable e.symm := by
    have hm : Measurable fun k : HA (AF F) σ J' => ((e.symm k : Hstab (AF F) σ J x) : HA (AF F) σ J) :=
      (hcP.2.comp (continuous_subtype_val.comp (hc₂.2.comp hcQ.1))).measurable
    exact hm.subtype_mk
  have hin : ∀ c : HA (AF F) σ J₂,
      Measurable fun h' : Hstab (AF F) σ J₂ x₂ => f (c * (h' : HA (AF F) σ J₂)) :=
    fun c => hf.comp ((continuous_mul_left c).measurable.comp measurable_subtype_coe)
  have hin1 : ∀ c : HA (AF F) σ J,
      Measurable fun h' : Hstab (AF F) σ J x => f (eP (c * (h' : HA (AF F) σ J))) :=
    fun c => hf.comp (hPm.comp ((continuous_mul_left c).measurable.comp measurable_subtype_coe))
  have hin2 : ∀ c : HA (AF F) σ J₂,
      Measurable fun k : HA (AF F) σ J₂' => f (c * ((e₂.symm k : Hstab (AF F) σ J₂ x₂) : HA (AF F) σ J₂)) :=
    fun c => (hin c).comp h2m
  have hmapL : ∀ G : (Fin 1 → Fin (M + 1) → AF F ⊗[F] E) → ℝ≥0∞,
      ∫⁻ y, G y ∂(ν₂.map ⇑L) = ∫⁻ y₂, G (L y₂) ∂ν₂ :=
    fun G => lintegral_map_equiv G L.toMeasurableEquiv
  have hC := hR (ν₂.map L) hν e he (fun g => f (eP g)) (hf.comp hPm)
    (fun y => eP.symm (s₂ (L.symm y))) hsec
  refine (lintegral_map hf hPm).trans (hC.trans ?_)
  rw [hmapL]
  refine lintegral_congr fun y₂ => ?_
  simp only [Homeomorph.symm_apply_apply]
  rw [lintegral_map (hin1 _) hesm, lintegral_map (hin _) h2m, lintegral_map (hin2 _) hQm]
  refine lintegral_congr fun k => congrArg f ?_
  rw [map_mul, MulEquiv.apply_symm_apply]
  exact congrArg (s₂ y₂ * ·) (eP.apply_symm_apply _)
end GlobalTheory.GaugeEx
