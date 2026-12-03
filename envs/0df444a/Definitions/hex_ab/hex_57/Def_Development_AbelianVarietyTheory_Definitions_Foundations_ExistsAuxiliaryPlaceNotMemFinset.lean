-- Prove2me | Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:13:38.489275+00:00
-- url     : https://prove2.me/theorems/ab579f4d-f52b-5e1b-a826-97d7fc46a836
-- title:
--   Exists Auxiliary Place Not Mem Finset
-- statement:
--   Definitions and structural lemmas for Exists Auxiliary Place Not Mem Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsAuxiliaryPlaceNotMemFinset.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_e8.hex_79.Thm_Formalism_UG_P_glint_finite_residueField
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_AdelicU_SelfDual_isLattice_frameLat
import Theorems.hex_60.hex_d6.Thm_GlobalTheory_AdelicU_archEquiv_mem_UH
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_AdelicU_mem_levelOffFin
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_Orb_indicator_mem_SB
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_SplitWeil_Model_indicator_mem_SB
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
namespace GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
instance fintypeEmbOver (w : InfinitePlace F) : Fintype (EmbOver E w) := Fintype.ofFinite _
def archMat {w : InfinitePlace F} (τ : EmbOver E w) : GArch σ J w →* Matrix (Fin n) (Fin n) ℂ :=
  (infEmb τ).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (matHom _ σ J))
def archCoord (w : InfinitePlace F) (g : GArch σ J w) : EmbOver E w → Fin n → Fin n → ℂ :=
  fun τ => matCoord (archMat σ J τ) g
def infCoord (g : GInf σ J) : ∀ w : InfinitePlace F, EmbOver E w → Fin n → Fin n → ℂ :=
  fun w => archCoord σ J w (projInfArch σ J w g)
abbrev CcLoc (v : HeightOneSpectrum (𝓞 F)) : Submodule ℂ (GLoc σ J v → ℂ) := SB (GLoc σ J v)
abbrev CcArch (w : InfinitePlace F) : Submodule ℂ (GArch σ J w → ℂ) := CcSmooth (archCoord σ J w)
abbrev CcInf : Submodule ℂ (GInf σ J → ℂ) := CcSmooth (infCoord σ J)
abbrev CcFin : Submodule ℂ (GFin σ J → ℂ) := SB (GFin σ J)
def infFin (a : GInf σ J → ℂ) (b : GFin σ J → ℂ) : GAd σ J → ℂ := fun g => a (projInf σ J g) * b (projFin σ J g)
def CcAd : Submodule ℂ (GAd σ J → ℂ) :=
  Submodule.span ℂ {f | ∃ a ∈ CcInf σ J, ∃ b ∈ CcFin σ J, f = infFin σ J a b}
def tensorInf (fa : ∀ w, GArch σ J w → ℂ) : GInf σ J → ℂ := fun g => ∏ w, fa w (projInfArch σ J w g)
def tensorFin (ff : ∀ v, GLoc σ J v → ℂ) : GFin σ J → ℂ := fun g => ∏ᶠ v, ff v (projFinLoc σ J v g)
def tensor (fa : ∀ w, GArch σ J w → ℂ) (ff : ∀ v, GLoc σ J v → ℂ) : GAd σ J → ℂ :=
  fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g)
variable (L : Submodule (𝓞 E) (Fin n → E))
def unitLoc (v : HeightOneSpectrum (𝓞 F)) : GLoc σ J v → ℂ := (stabLoc σ J L v : Set (GLoc σ J v)).indicator 1
def IsFinFamily (ff : ∀ v, GLoc σ J v → ℂ) : Prop :=
  (∀ v, ff v ∈ CcLoc σ J v) ∧ ∀ᶠ v in cofinite, ff v = unitLoc σ J L v
def IsPureTensor (f : GAd σ J → ℂ) : Prop :=
  ∃ fa ff, (∀ w, fa w ∈ CcArch σ J w) ∧ IsFinFamily σ J L ff ∧ f = tensor σ J fa ff
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
theorem unitLoc_mem (v : HeightOneSpectrum (𝓞 F)) : unitLoc σ J L v ∈ CcLoc σ J v :=
  indicator_mem_SB (isOpen_stabLoc σ J L v) (isCompact_stabLoc σ J L v)
theorem isFinFamily_unit : IsFinFamily σ J L (unitLoc σ J L) := ⟨unitLoc_mem, .of_forall fun _ => rfl⟩
theorem IsFinFamily.finite_mulSupport (h : IsFinFamily σ J L ff) (g : GFin σ J) :
    (Function.mulSupport fun v => ff v (projFinLoc σ J v g)).Finite :=
  (h.2.and (eventually_projFinLoc_mem_stabLoc σ J L g)).mono (q := fun v => ff v (projFinLoc σ J v g) = 1)
    fun v hv => by rw [hv.1, unitLoc, indicator_of_mem hv.2, Pi.one_apply]
theorem IsFinFamily.tensorFin_ne_zero_iff (h : IsFinFamily σ J L ff) (g : GFin σ J) :
    tensorFin σ J ff g ≠ 0 ↔ ∀ v, ff v (projFinLoc σ J v g) ≠ 0 := by
  refine ⟨fun hne v hv => hne (finprod_eq_zero _ v hv (h.finite_mulSupport g)), fun hne => ?_⟩
  rw [tensorFin, finprod_eq_prod _ (h.finite_mulSupport g)]
  exact Finset.prod_ne_zero_iff.2 fun v _ => hne v
variable (σ J L) in

structure SplitAt (v : HeightOneSpectrum (𝓞 F)) where

  emb : E →ₐ[F] Fv F v

  basis : GL (Fin n) (Fv F v)

  cm : IsCMExt F E σ

  herm : IsHermND σ J

  selfDual : IsSelfDualAt σ J L v

  isBasis : IsSplitBasis emb L basis
abbrev ResF (v : HeightOneSpectrum (𝓞 F)) : Type := IsLocalRing.ResidueField (v.adicCompletionIntegers F)
instance finite_GL_resF (v : HeightOneSpectrum (𝓞 F)) : Finite (GL (Fin n) (ResF v)) :=
  have : Finite (ResF v) := Formalism.UG.P.glint_finite_residueField v
  have : Finite (Matrix (Fin n) (Fin n) (ResF v)) := inferInstanceAs (Finite (Fin n → Fin n → ResF v))
  inferInstance
def IsUnif {v : HeightOneSpectrum (𝓞 F)} (ϖ : (Fv F v)ˣ) : Prop := Valued.v (ϖ : Fv F v) = WithZero.exp (-1 : ℤ)
def strictTorus {k : Type} [Field k] (n : ℕ) (ϖ : kˣ) : Set (Fin n → kˣ) :=
  {t | ∃ a : Fin n → ℤ, StrictAnti a ∧ t = fun i => ϖ ^ a i}
namespace SplitAt
omit [Submodule.IsLattice E L]
variable {v : HeightOneSpectrum (𝓞 F)} (s : SplitAt σ J L v)
def equiv : GLoc σ J v ≃ₜ* GL (Fin n) (Fv F v) := splitEquivIn s.cm s.herm s.emb s.basis
def red : stabLoc σ J L v →* GL (Fin n) (ResF v) := splitRed s.cm s.herm s.selfDual s.isBasis
def iwahori : Subgroup (GLoc σ J v) :=
  letI := GlobalTheory.LocalData.complRel v
  haveI := GlobalTheory.LocalData.isLocalField v
  (GlobalTheory.SmGL.iwahori (Fv F v) (Fin n)).comap (s.equiv : GLoc σ J v →* GL (Fin n) (Fv F v))
def diag (t : Fin n → (Fv F v)ˣ) : GLoc σ J v := s.equiv.symm (GlobalTheory.SmGL.diagT _ _ t)
def iwahoriCoset (t : Fin n → (Fv F v)ˣ) : Set (GLoc σ J v) := DoubleCoset.doubleCoset (s.diag t) s.iwahori s.iwahori
def cosetFn (t : Fin n → (Fv F v)ˣ) : GLoc σ J v → ℂ := (s.iwahoriCoset t).indicator 1
def idem {W : Type} [AddCommGroup W] [Module ℂ W] (μ : Measure (GLoc σ J v))
    (τ : Representation ℂ (GL (Fin n) (ResF v)) W) : GLoc σ J v → ℂ := typeIdem μ s.red τ
variable {W : Type} [AddCommGroup W] [Module ℂ W] (μ : Measure (GLoc σ J v))
  (τ : Representation ℂ (GL (Fin n) (ResF v)) W)
end SplitAt
variable (σ J L) in

structure TypeData where

  S : Finset (HeightOneSpectrum (𝓞 F))

  frame : ∀ v : S, SplitAt σ J L v

  W : S → Type
  [acg : ∀ v, AddCommGroup (W v)]
  [mod : ∀ v, Module ℂ (W v)]
  [fd : ∀ v, FiniteDimensional ℂ (W v)]

  τ : ∀ v : S, Representation ℂ (GL (Fin n) (ResF v.1)) (W v)

  irred : ∀ v, (τ v).IsIrreducible
attribute [instance] TypeData.acg TypeData.mod TypeData.fd
variable (σ J L) in

structure UnitaryAuxiliaryPlaceData where

  u : HeightOneSpectrum (𝓞 F)

  frame : SplitAt σ J L u

  ϖ : (Fv F u)ˣ

  unif : IsUnif ϖ
def TypeData.idem (T : TypeData σ J L) (μf : ∀ v, Measure (GLoc σ J v)) (v : T.S) : GLoc σ J v → ℂ :=
  (T.frame v).idem (μf v) (T.τ v)
def IsTestFin (T : TypeData σ J L) (U : UnitaryAuxiliaryPlaceData σ J L) (μf : ∀ v, Measure (GLoc σ J v))
    (ff : ∀ v, GLoc σ J v → ℂ) : Prop :=
  U.u ∉ T.S ∧
  (∀ v : T.S, ∃ h ∈ CcLoc σ J v, ff v = conv (μf v) (conv (μf v) (T.idem μf v) h) (T.idem μf v)) ∧
  (∃ t ∈ strictTorus n U.ϖ, ff U.u = U.frame.cosetFn t) ∧
  (∀ v ∉ T.S, v ≠ U.u → ff v ∈ CcLoc σ J v) ∧
  ∀ᶠ v in cofinite, ff v = unitLoc σ J L v
section ArchFamily
variable {Hs : InfinitePlace F → Type} [∀ w, NormedAddCommGroup (Hs w)] [∀ w, InnerProductSpace ℂ (Hs w)]
  [∀ w, CompleteSpace (Hs w)]
def IsTestArch (Ψ : ∀ w : InfinitePlace F, EmbOver E w) (D : ∀ w, GArch σ J w →* (Hs w →L[ℂ] Hs w)) (μa : ∀ w, Measure (GArch σ J w))
    (fa : ∀ w, GArch σ J w → ℂ) : Prop := ∀ w, IsPseudoCoeff (archMat σ J (Ψ w)) (μa w) (D w) (fa w)
def IsTestFn (Ψ : ∀ w : InfinitePlace F, EmbOver E w) (D : ∀ w, GArch σ J w →* (Hs w →L[ℂ] Hs w)) (T : TypeData σ J L)
    (U : UnitaryAuxiliaryPlaceData σ J L) (μa : ∀ w, Measure (GArch σ J w)) (μf : ∀ v, Measure (GLoc σ J v)) (f : GAd σ J → ℂ) : Prop :=
  ∃ fa ff, IsTestArch Ψ D μa fa ∧ IsTestFin T U μf ff ∧ f = tensor σ J fa ff
variable {Ψ : ∀ w : InfinitePlace F, EmbOver E w} {D : ∀ w, GArch σ J w →* (Hs w →L[ℂ] Hs w)} {T : TypeData σ J L} {U : UnitaryAuxiliaryPlaceData σ J L}
  {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)}
end ArchFamily
def transfer {n' : ℕ} {J' : Matrix (Fin n') (Fin n') E} (j : ∀ v, GLoc σ J v ≃ₜ* GLoc σ J' v)
    (ff : ∀ v, GLoc σ J v → ℂ) : ∀ v, GLoc σ J' v → ℂ := fun v => ff v ∘ (j v).symm
section Cent
def centMap {H H' : Type} [Group H] [Group H'] (φ : H →* H') (γ : H) : cent γ →* cent (φ γ) :=
  (φ.comp (cent γ).subtype).codRestrict _ fun t => mem_cent.2 (by
    change φ t * φ γ = φ γ * φ t
    rw [← map_mul, ← map_mul, mem_cent.1 t.2])
variable (L) in

def IsCentProd (γ : GAd σ J) (dta : ∀ w, Measure (cent (projArch σ J w γ))) (dtf : ∀ v, Measure (cent (proj σ J v γ)))
    (dt : Measure (cent γ)) : Prop :=
  GlobalTheory.RestrMeas.IsHaarProd (fun w => centMap (projArch σ J w) γ) (fun v => centMap (proj σ J v) γ)
    (fun v => (stabLoc σ J L v).subgroupOf (cent (proj σ J v γ))) dta dtf dt
end Cent
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
def ujMat {m : ℕ} (ε : Fin m → Bool) : Formalism.REAL.UJ ε →* Matrix (Fin m) (Fin m) ℂ :=
  (Units.coeHom _).comp (Formalism.REAL.UJ ε).subtype
def repVia {H X : Type} [Group H] [NormedAddCommGroup X] [InnerProductSpace ℂ X] {m : ℕ}
    {G : Set (Matrix (Fin m) (Fin m) ℂ)} {ρ : Matrix (Fin m) (Fin m) ℂ → (X →L[ℂ] X)} (h : IsURepOn G ρ)
    (ι : H →* Matrix (Fin m) (Fin m) ℂ) (hι : ∀ g, ι g ∈ G) : H →* (X →L[ℂ] X) where
  toFun g := ρ (ι g)
  map_one' := by rw [map_one, h.1.1]
  map_mul' a b := by rw [map_mul, h.1.2 _ (hι a) _ (hι b)]; rfl
def ujRep {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {m : ℕ} {ε : Fin m → Bool}
    {ρ : Matrix (Fin m) (Fin m) ℂ → (X →L[ℂ] X)} (h : IsURepOn (UJset ε) ρ) : Formalism.REAL.UJ ε →* (X →L[ℂ] X) :=
  repVia h (ujMat ε) fun g => g.2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
instance isLattice_frameLat : Submodule.IsLattice D.host.E (frameLat V) := SelfDual.isLattice_frameLat V
abbrev CcGA : Submodule ℂ (GA D V → ℂ) := CcAd D.sp.cm.sig V.gram
abbrev TypeDataG : Type 1 := TypeData D.sp.cm.sig V.gram (frameLat V)
abbrev AuxiliaryPlaceHermitianSpace : Type := UnitaryAuxiliaryPlaceData D.sp.cm.sig V.gram (frameLat V)
abbrev matAt (ρ : D.what₂.Tau) : GArch D.sp.cm.sig V.gram (placeOf D ρ) →* Matrix (Fin V.rank) (Fin V.rank) ℂ :=
  archMat D.sp.cm.sig V.gram (embOverOf D ρ)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)
def frameMat (ρ : D.what₂.Tau) : GArch D.sp.cm.sig V.gram (placeOf D ρ) →* Matrix (Fin V.rank) (Fin V.rank) ℂ where
  toFun g := M.fr ρ * matAt V ρ g * (M.fr ρ)⁻¹
  map_one' := by
    rw [map_one, mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit ρ))]
  map_mul' a b := by
    simp only [map_mul, mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit ρ))]
theorem conj_mem_UJset_iff (ρ : D.what₂.Tau) (x : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    M.fr ρ * x * (M.fr ρ)⁻¹ ∈ UJset (M.ε ρ) ↔ x ∈ Formalism.QuantumDeterminants.UH (gramAt D V ρ) := by
  obtain ⟨a, ha⟩ := M.fr_unit ρ
  have hb : IsUnit (a⁻¹ : (Matrix _ _ ℂ)ˣ).1ᴴ := (a⁻¹).isUnit.star
  have h1 : (a⁻¹ : (Matrix _ _ ℂ)ˣ).1ᴴ * a.1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  change _ᴴ * _ * _ = _ ↔ _ᴴ * _ * _ = _
  rw [← M.fr_gram ρ, ← ha, ← Matrix.coe_units_inv, ← hb.mul_right_inj (b := xᴴ * _ * x),
    ← (a⁻¹).isUnit.mul_left_inj (b := _ * (xᴴ * _ * x))]
  refine Eq.congr (by simp only [Matrix.conjTranspose_mul, mul_assoc]) ?_
  rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, Units.mul_inv, mul_one]
theorem frameMat_mem (ρ : D.what₂.Tau) (g : GArch D.sp.cm.sig V.gram (placeOf D ρ)) :
    frameMat M ρ g ∈ UJset (M.ε ρ) := (conj_mem_UJset_iff M ρ _).2 (archEquiv_mem_UH V _ rfl g)
def dsRep (ρ : D.what₂.Tau) : GArch D.sp.cm.sig V.gram (placeOf D ρ) →* (M.H ρ →L[ℂ] M.H ρ) :=
  repVia (M.ds ρ).2.2.1 (frameMat M ρ) (frameMat_mem M ρ)
def IsTestArchG (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) : Prop :=
  ∀ ρ, haveI := (M.ds ρ).1
    IsPseudoCoeff (matAt V ρ) (μa (placeOf D ρ)) (dsRep M ρ) (fa (placeOf D ρ))
def IsTestFnG (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (f : GA D V → ℂ) : Prop :=
  ∃ fa ff, IsTestArchG M μa fa ∧ IsTestFin T U μf ff ∧ f = tensor D.sp.cm.sig V.gram fa ff
variable {M} {μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)} {μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)}
end Record
omit [Submodule.IsLattice E L] in

example {v : HeightOneSpectrum (𝓞 F)} {ϖ : (Fv F v)ˣ} (h : IsUnif ϖ) :
    ![ϖ, 1] ∈ strictTorus 2 ϖ ∧ ![1, ϖ] ∉ strictTorus 2 ϖ := by
  refine ⟨⟨![1, 0], Fin.strictAnti_iff_succ_lt.2 fun i => by fin_cases i; simp, funext fun i => by fin_cases i <;> simp⟩,
    fun ⟨a, ha, e⟩ => ?_⟩
  have key : ∀ m : ℤ, Valued.v ((ϖ ^ m : (Fv F v)ˣ) : Fv F v) = WithZero.exp (-m) := fun m => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]; simp
  have h0 := key (a 0)
  have h1 := key (a 1)
  rw [← show (1 : (Fv F v)ˣ) = ϖ ^ a 0 from congrFun e 0, Units.val_one, map_one, ← WithZero.exp_zero,
    WithZero.exp_inj] at h0
  rw [← show ϖ = ϖ ^ a 1 from congrFun e 1, h, WithZero.exp_inj] at h1
  have := ha (show (0 : Fin 2) < 1 by decide)
  omega
example (g : GFin σ J) : tensorFin σ J (unitLoc σ J L) g ≠ 0 ↔ g ∈ levelOffFin σ J L ∅ := by
  simp [isFinFamily_unit.tensorFin_ne_zero_iff, unitLoc, mem_levelOffFin]
end GlobalTheory.Orb


