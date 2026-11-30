-- Prove2me | Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:03:40.467303+00:00
-- url     : https://prove2.me/theorems/32e98ba8-1a99-5845-9619-14cac496dc34
-- title:
--   Nonempty Alg Hom Of Not Is Field
-- statement:
--   Definitions and structural lemmas for Nonempty Alg Hom Of Not Is Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyAlgHomOfNotIsField.lean

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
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
import Theorems.hex_b4.hex_49.Thm_ReciprocityTheory_Aut_adic_exists_approx
import Theorems.hex_b0.hex_31.Thm_ReciprocityTheory_Aut_adic_valued_algebraMap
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
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
omit [NumberField E] in

def splitProj (τ : E →ₐ[F] Fv F v) : Fv F v ⊗[F] E →ₐ[Fv F v] Fv F v :=
  Algebra.TensorProduct.lift (AlgHom.id _ _) τ fun _ _ => Commute.all _ _
omit [NumberField E] in
@[simp] theorem splitProj_tmul (τ : E →ₐ[F] Fv F v) (a : Fv F v) (x : E) : splitProj τ (a ⊗ₜ[F] x) = a * τ x := rfl
theorem exists_cm_conj_ne (h : IsCMExt F E σ) : ∃ x : E, σ x ≠ x := by
  by_contra hc
  push Not at hc
  have := h.2.1
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk φ))
    (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x =>
      (h.2.2.2 φ x).symm.trans (congrArg φ (hc x)))))
theorem splitPair_bijective (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    Function.Bijective ((splitProj τ).prod (splitProj (τ.comp σ))) := by
  have hsurj : Function.Surjective ((splitProj τ).prod (splitProj (τ.comp σ))).toLinearMap := by
    obtain ⟨x, hx⟩ := exists_cm_conj_ne h
    have hd : τ x - τ (σ x) ≠ 0 := sub_ne_zero.2 fun e => hx ((τ : E →+* Fv F v).injective e).symm
    rintro ⟨a, b⟩
    refine ⟨((a - b) / (τ x - τ (σ x))) ⊗ₜ[F] x + ((b * τ x - a * τ (σ x)) / (τ x - τ (σ x))) ⊗ₜ[F] 1, ?_⟩
    refine Prod.ext ?_ ?_
    · simp; field_simp; ring
    · simp; field_simp; ring
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [Module.finrank_baseChange, h.2.2.1, Module.finrank_prod, Module.finrank_self]
def splitAlgEquiv (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) : Fv F v ⊗[F] E ≃ₐ[Fv F v] Fv F v × Fv F v :=
  AlgEquiv.ofBijective _ (splitPair_bijective h τ)
@[simp] theorem splitProj_symm (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (p : Fv F v × Fv F v) :
    splitProj τ ((splitAlgEquiv h τ).symm p) = p.1 := congrArg Prod.fst ((splitAlgEquiv h τ).apply_symm_apply p)
@[simp] theorem splitProj_comp_symm (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (p : Fv F v × Fv F v) :
    splitProj (τ.comp σ) ((splitAlgEquiv h τ).symm p) = p.2 :=
  congrArg Prod.snd ((splitAlgEquiv h τ).apply_symm_apply p)
def splitIdem (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) : Fv F v ⊗[F] E := (splitAlgEquiv h τ).symm (1, 0)
@[simp] theorem splitProj_splitIdem (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) : splitProj τ (splitIdem h τ) = 1 :=
  splitProj_symm h τ _
@[simp] theorem splitProj_comp_splitIdem (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    splitProj (τ.comp σ) (splitIdem h τ) = 0 := splitProj_comp_symm h τ _
theorem finEmb_ofId_comp (τ : E →ₐ[F] Fv F v) (y : Fv F v ⊗[F] E) :
    finEmb F v ((IsScalarTower.toAlgHom F (Fv F v) (FvBar F v)).comp τ) y =
      algebraMap (Fv F v) (FvBar F v) (splitProj τ y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a e => simp
theorem nnnorm_le_one_iff_mem {a : Fv F v} : ‖a‖₊ ≤ 1 ↔ a ∈ v.adicCompletionIntegers F :=
  Iff.trans NNReal.coe_le_coe.symm Valued.toNormedField.norm_le_one_iff
theorem splitProj_mem (τ : E →ₐ[F] Fv F v) {y : Fv F v ⊗[F] E} (hy : y ∈ intLoc F E v) :
    splitProj τ y ∈ v.adicCompletionIntegers F := by
  have := (absFin_le_iff F v).1 (absFin_le_one_of_mem_intLoc hy)
    ((IsScalarTower.toAlgHom F (Fv F v) (FvBar F v)).comp τ)
  rwa [finEmb_ofId_comp, absBar_algebraMap, nnnorm_le_one_iff_mem] at this
theorem apply_coe_mem (τ : E →ₐ[F] Fv F v) (x : 𝓞 E) : τ x ∈ v.adicCompletionIntegers F := by
  simpa using splitProj_mem τ (tmul_mem_intLoc (one_mem _) x)
def splitInt (τ : E →ₐ[F] Fv F v) : 𝓞 E →+* v.adicCompletionIntegers F :=
  ((τ : E →+* Fv F v).comp (algebraMap (𝓞 E) E)).codRestrict _ (apply_coe_mem τ)
@[simp] theorem coe_splitInt (τ : E →ₐ[F] Fv F v) (x : 𝓞 E) : (splitInt τ x : Fv F v) = τ x := rfl
theorem mem_maximalIdeal_iff_valued {a : v.adicCompletionIntegers F} :
    a ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔ Valued.v (a : Fv F v) < 1 :=
  Valuation.mem_maximalIdeal_iff _ _
omit [NumberField E] in
theorem valued_apply_algebraMap (τ : E →ₐ[F] Fv F v) (a : F) : Valued.v (τ (algebraMap F E a)) = v.valuation F a := by
  rw [AlgHom.commutes]; exact ReciprocityTheory.Aut.adic_valued_algebraMap v a
theorem algebraMap_mem_comap_splitInt (τ : E →ₐ[F] Fv F v) (a : 𝓞 F) :
    algebraMap (𝓞 F) (𝓞 E) a ∈ (IsLocalRing.maximalIdeal _).comap (splitInt τ) ↔ a ∈ v.asIdeal :=
  mem_maximalIdeal_iff_valued.trans (by
    rw [← v.valuation_lt_one_iff_mem (K := F), ← valued_apply_algebraMap τ]; rfl)
def splitPrime (τ : E →ₐ[F] Fv F v) : HeightOneSpectrum (𝓞 E) where
  asIdeal := (IsLocalRing.maximalIdeal _).comap (splitInt τ)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot h0 := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have := (algebraMap_mem_comap_splitInt τ a).2 ha
    rw [h0, Ideal.mem_bot] at this
    exact ha0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))).1 this)
theorem algebraMap_mem_splitPrime (τ : E →ₐ[F] Fv F v) (a : 𝓞 F) :
    algebraMap (𝓞 F) (𝓞 E) a ∈ (splitPrime τ).asIdeal ↔ a ∈ v.asIdeal := algebraMap_mem_comap_splitInt τ a
instance splitPrime_liesOver (τ : E →ₐ[F] Fv F v) : (splitPrime τ).asIdeal.LiesOver v.asIdeal :=
  ⟨(Ideal.ext (algebraMap_mem_splitPrime τ)).symm⟩
theorem residue_splitInt_surjective (τ : E →ₐ[F] Fv F v) :
    Function.Surjective ((IsLocalRing.residue _).comp (splitInt τ)) := fun y => by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := ReciprocityTheory.Aut.adic_exists_approx v (y : Fv F v) y.2
  refine ⟨algebraMap (𝓞 F) (𝓞 E) a, (Ideal.Quotient.eq.2 (mem_maximalIdeal_iff_valued.2 ?_)).symm⟩
  have e : (splitInt τ (algebraMap (𝓞 F) (𝓞 E) a) : Fv F v) = algebraMap (𝓞 F) (Fv F v) a := τ.commutes (a : F)
  rwa [AddSubgroupClass.coe_sub, e]
def splitResidueEquiv (τ : E →ₐ[F] Fv F v) :
    (𝓞 E ⧸ (splitPrime τ).asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  RingEquiv.ofBijective (Ideal.quotientMap _ (splitInt τ) le_rfl) ⟨Ideal.quotientMap_injective, fun y => by
    obtain ⟨x, rfl⟩ := residue_splitInt_surjective τ y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩
end GlobalTheory.AdelicU
end


