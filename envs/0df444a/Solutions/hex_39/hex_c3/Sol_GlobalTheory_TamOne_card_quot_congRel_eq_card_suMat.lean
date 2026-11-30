-- Prove2me | solution 1 for GlobalTheory.TamOne.card_quot_congRel_eq_card_suMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:32.861466+00:00
-- url     : https://prove2.me/submissions/9bdd60c4-2922-40ba-80c9-8937f1de0206

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
import Theorems.hex_cf.hex_44.Thm_GlobalTheory_TamOne_cT_conj_mul_self
import Theorems.hex_3a.hex_49.Thm_GlobalTheory_TamOne_cT_mul_conj_eq
import Theorems.hex_93.hex_2f.Thm_GlobalTheory_TamOne_frame_entries
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_TamOne_frame_rel_fwd
import Theorems.hex_a6.hex_18.Thm_GlobalTheory_TamOne_frame_rel_bwd
import Theorems.hex_b8.hex_99.Thm_GlobalTheory_TamOne_frame_stab
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_AdelicU_sigR_mem_intLoc
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne
namespace GlobalTheory.TamOne
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (h : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)), Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)) (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ * (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) = 1 → (∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) Λ v ↔ ∀ i, (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i ∈ intLoc (maximalRealSubfield E) E v) → (∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) (extIdeal v • Λ) v ↔ ∀ i, ∃ t ∈ (extIdeal v).map (intLocIncl (E := E) v), ((t : intLoc (maximalRealSubfield E) E v) : Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) = (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i) → ∀ ρ : intLoc (maximalRealSubfield E) E v →+* 𝓞 E ⧸ extIdeal v, (∀ z, ρ z = 0 ↔ z ∈ (extIdeal v).map (intLocIncl v)) → (∀ z, ρ (intLocConj v z) = resConj v (ρ z)) → (∀ g ∈ suMat (𝓞 E ⧸ extIdeal v) (resConj v) r, ∃ g' ∈ suMat (intLoc (maximalRealSubfield E) E v) (intLocConj v) r, g'.map ρ = g) → Nat.card (Quot (congRel (cj E) Gᵀ Λ v (extIdeal v))) = Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) := by
  intro E _ _ _ r G Λ v h hh hΛ hvΛ ρ hρ hρc hlift
  let S := intLoc (maximalRealSubfield E) E v
  let σA := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)
  let I : Ideal S := (extIdeal v).map (intLocIncl v)
  let Xm : stabOne (cj E) Gᵀ Λ v →
      Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) :=
    fun x => ((matHom _ (cj E) Gᵀ x.1 : GL (Fin r) _) : Matrix (Fin r) (Fin r) _)
  have hent : ∀ x : stabOne (cj E) Gᵀ Λ v, ∀ i j, ((h⁻¹).1 * Xm x * h.1) i j ∈ S := fun x =>
    frame_entries S (fun z => z ∈ latLoc (maximalRealSubfield E) Λ v) h hΛ (Xm x) (mem_stabLoc.1 x.2.2)
  let Gm : stabOne (cj E) Gᵀ Λ v → Matrix (Fin r) (Fin r) S := fun x => Matrix.of fun i j => ⟨_, hent x i j⟩
  have hU : ∀ x : stabOne (cj E) Gᵀ Λ v,
      Formalism.UG.cT σA (Xm x) * JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ * Xm x =
        JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ := fun x =>
    (show ↥(HR (Fv (maximalRealSubfield E) v) (cj E) Gᵀ) from x.1).2
  have hunitG : ∀ x, ((Gm x).map (intLocConj v))ᵀ * Gm x = 1 := fun x => by
    refine Matrix.map_injective (f := S.subtype) Subtype.val_injective ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact cT_conj_mul_self σA _ h hh (Xm x) (hU x)
  have hdetG : ∀ x, (Gm x).det = 1 := fun x => by
    apply Subtype.val_injective
    have e := RingHom.map_det S.subtype (Gm x)
    rw [RingHom.mapMatrix_apply] at e
    have hdx : (Xm x).det = 1 := x.2.1
    change S.subtype (Gm x).det = 1
    rw [e, show (Gm x).map S.subtype = (h⁻¹).1 * Xm x * h.1 from rfl, Matrix.det_mul, Matrix.det_mul, hdx, mul_one,
      ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have hmem : ∀ x, (Gm x).map ρ ∈ suMat (𝓞 E ⧸ extIdeal v) (resConj v) r := fun x => by
    refine ⟨?_, ?_⟩
    · have e : ((Gm x).map ρ).map (resConj v) = ((Gm x).map (intLocConj v)).map ρ := by
        ext i j; exact (hρc _).symm
      rw [e, ← Matrix.transpose_map, ← Matrix.map_mul, hunitG x, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetG x, map_one]
  have hcond : ∀ x y, (∀ i j, Gm x i j - Gm y i j ∈ I) ↔ (Gm x).map ρ = (Gm y).map ρ := fun x y => by
    constructor
    · intro hd
      ext i j
      change ρ _ = ρ _
      rw [← sub_eq_zero, ← map_sub, hρ]
      exact hd i j
    · intro he i j
      have := congrFun (congrFun he i) j
      change ρ _ = ρ _ at this
      rw [← hρ, map_sub, this, sub_self]
  have hcr : ∀ x y, congRel (cj E) Gᵀ Λ v (extIdeal v) x y ↔ ∀ i j, Gm x i j - Gm y i j ∈ I := fun x y => by
    constructor
    · intro hc i j
      obtain ⟨t, ht, e⟩ := frame_rel_fwd S (fun z => z ∈ latLoc (maximalRealSubfield E) Λ v) h I
        (fun z => z ∈ latLoc (maximalRealSubfield E) (extIdeal v • Λ) v) hΛ hvΛ (Xm x) (Xm y) hc i j
      have : Gm x i j - Gm y i j = t := Subtype.ext e.symm
      rw [this]
      exact ht
    · intro hd
      exact frame_rel_bwd S (fun z => z ∈ latLoc (maximalRealSubfield E) Λ v) h I
        (fun z => z ∈ latLoc (maximalRealSubfield E) (extIdeal v • Λ) v) hΛ hvΛ (Xm x) (Xm y)
        (fun i j => ⟨_, hd i j, rfl⟩)
  let Φ : Quot (congRel (cj E) Gᵀ Λ v (extIdeal v)) → suMat (𝓞 E ⧸ extIdeal v) (resConj v) r :=
    Quot.lift (fun x => ⟨(Gm x).map ρ, hmem x⟩) fun x y hxy => Subtype.ext ((hcond x y).1 ((hcr x y).1 hxy))
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ heq
    exact Quot.sound ((hcr x y).2 ((hcond x y).2 (congrArg Subtype.val heq)))
  · rintro ⟨g, hg⟩
    obtain ⟨g', hg', hρg⟩ := hlift g hg
    let M := g'.map S.subtype
    have hMS : ∀ i j, M i j ∈ S := fun i j => (g' i j).2
    have hM : Formalism.UG.cT σA M * M = 1 := by
      have e : ((g'.map (intLocConj v))ᵀ * g').map S.subtype = Formalism.UG.cT σA M * M := by
        rw [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map]; rfl
      rw [← e, hg'.1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hdM : M.det = 1 := by
      have e := RingHom.map_det S.subtype g'
      rw [hg'.2, map_one, RingHom.mapMatrix_apply] at e
      exact e.symm
    have hXd : (h.1 * M * (h⁻¹).1).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hdM, mul_one, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    let xg : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) :=
      Matrix.nonsingInvUnit (h.1 * M * (h⁻¹).1) (by rw [hXd]; exact isUnit_one)
    have hxU : xg ∈ HR (Fv (maximalRealSubfield E) v) (cj E) Gᵀ := cT_mul_conj_eq σA _ h hh M hM
    let xH : GLoc (cj E) Gᵀ v := (⟨xg, hxU⟩ : HR (Fv (maximalRealSubfield E) v) (cj E) Gᵀ)
    have hx1 : xH ∈ stabOne (cj E) Gᵀ Λ v :=
      ⟨hXd, mem_stabLoc.2 (frame_stab S (fun z => z ∈ latLoc (maximalRealSubfield E) Λ v) h hΛ σA
        (fun _ ha => sigR_mem_intLoc (cj E) ha) M hMS hM)⟩
    refine ⟨Quot.mk _ ⟨xH, hx1⟩, Subtype.ext ?_⟩
    change (Gm ⟨xH, hx1⟩).map ρ = g
    rw [← hρg]
    congr 1
    ext i j
    change ((h⁻¹).1 * (h.1 * M * (h⁻¹).1) * h.1) i j = M i j
    rw [show (h⁻¹).1 * (h.1 * M * (h⁻¹).1) * h.1 = M by
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]]
end GlobalTheory.TamOne
