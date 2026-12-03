-- Prove2me | Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:57:53.746992+00:00
-- url     : https://prove2.me/theorems/d228f068-de7e-5187-9bc1-9695634cc155
-- title:
--   Elliptic Part Test Data
-- statement:
--   Definitions and structural lemmas for Elliptic Part Test Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/EllipticPartTestData.lean

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b0.hex_46.Thm_Formalism_Q3_CMConjugation_alpha_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_Orb_IsFinFamily_transfer
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
def sharp (P : E[X]) : E[X] := C (σ (P.eval 0))⁻¹ * reflect r (P.map (σ : E →+* E))
def PPol : Type := {P : E[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = r ∧ P.eval 0 ≠ 0 ∧ P = sharp σ r P}
variable {σ r} (P : PPol σ r)
instance : Fact (Irreducible P.1) := ⟨P.2.2.1⟩
def Fld : Type := AdjoinRoot P.1
instance : Field (Fld P) := inferInstanceAs (Field (AdjoinRoot P.1))
instance : Algebra E (Fld P) := inferInstanceAs (Algebra E (AdjoinRoot P.1))
instance : Algebra F (Fld P) := inferInstanceAs (Algebra F (AdjoinRoot P.1))
instance : IsScalarTower F E (Fld P) := inferInstanceAs (IsScalarTower F E (AdjoinRoot P.1))
instance : Module.Finite E (Fld P) := (AdjoinRoot.powerBasis P.2.2.1.ne_zero).finite
instance [NumberField E] : NumberField (Fld P) := NumberField.of_module_finite E _
def alpha : Fld P := AdjoinRoot.root P.1
theorem eval_alpha : eval₂ (algebraMap E (Fld P)) (alpha P) P.1 = 0 := AdjoinRoot.eval₂_root P.1
theorem alpha_ne_zero : alpha P ≠ 0 := fun h => by
  have := eval_alpha P
  rw [h, eval₂_at_zero, map_eq_zero, coeff_zero_eq_eval_zero] at this
  exact P.2.2.2.2.1 this
theorem eval_inv_alpha :
    eval₂ (((IsScalarTower.toAlgHom F E (Fld P)).comp σ : E →ₐ[F] Fld P) : E →+* Fld P) (alpha P)⁻¹ P.1 = 0 := by
  have h0 := eval_alpha P
  rw [P.2.2.2.2.2, sharp, eval₂_mul, eval₂_C, mul_eq_zero, map_eq_zero, inv_eq_zero, map_eq_zero] at h0
  have h1 := h0.resolve_left P.2.2.2.2.1
  letI : Invertible (alpha P)⁻¹ := invertibleOfNonzero (inv_ne_zero (alpha_ne_zero P))
  have h2 := (eval₂_reflect_eq_zero_iff (algebraMap E (Fld P)) (alpha P)⁻¹ r (P.1.map (σ : E →+* E))
    (natDegree_map_le.trans P.2.2.2.1.le)).1 (by rwa [invOf_eq_inv, inv_inv])
  rw [eval₂_map] at h2
  exact h2
def star' : Fld P →ₐ[F] Fld P :=
  AdjoinRoot.liftAlgHom P.1 ((IsScalarTower.toAlgHom F E (Fld P)).comp σ) (alpha P)⁻¹ (eval_inv_alpha P)
theorem star'_alpha : star' P (alpha P) = (alpha P)⁻¹ := AdjoinRoot.liftAlgHom_root ..
abbrev one₁ : Matrix (Fin 1) (Fin 1) (Fld P) := 1
def alphaRat : Formalism.UG.UJ (star' P : Fld P →+* Fld P) (one₁ P) :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (alpha P) (alpha_ne_zero P)), by
    change Formalism.UG.cT _ _ * _ * _ = _
    ext i j
    simp [Formalism.UG.cT, Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, star'_alpha, alpha_ne_zero]⟩
variable (k : Type) [CommRing k] [Algebra F k]
abbrev Tor : Type := HA k (star' P) (one₁ P)
instance algBase : Algebra (k ⊗[F] E) (k ⊗[F] Fld P) :=
  (Algebra.TensorProduct.map (AlgHom.id F k) (IsScalarTower.toAlgHom F E (Fld P))).toRingHom.toAlgebra
def trBase : k ⊗[F] Fld P →ₗ[F] k ⊗[F] E := LinearMap.lTensor k ((Algebra.trace E (Fld P)).restrictScalars F)
def hx (x y y' : k ⊗[F] Fld P) : k ⊗[F] E := trBase P k (x * y * sigR k (star' P) y')
def plusUnits : Subgroup (k ⊗[F] Fld P)ˣ :=
  MonoidHom.eqLocus (Units.map (sigR k (star' P)).toMonoidHom) (MonoidHom.id _)
def norms : Subgroup (k ⊗[F] Fld P)ˣ :=
  (MonoidHom.id (k ⊗[F] Fld P)ˣ * Units.map (sigR k (star' P)).toMonoidHom).range
abbrev Cls : Type := plusUnits P k ⧸ (norms P k).subgroupOf (plusUnits P k)
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def IsIsom (x : k ⊗[F] Fld P) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) : Prop :=
  ∀ y y', Formalism.UG.hform (sigR k σ) (JR k J) (φ y') (φ y) = hx P k x y y'
def XSet : Set (Cls P k) :=
  {q | ∃ (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)),
    QuotientGroup.mk x = q ∧ IsIsom P k J x.1.1 φ}
variable {P k J}
def mulMat (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) :
    k ⊗[F] Fld P →* Matrix (Fin n) (Fin n) (k ⊗[F] E) :=
  ((LinearMap.toMatrixAlgEquiv' (R := k ⊗[F] E) (n := Fin n)).toAlgHom.comp
    ((φ.conjAlgEquiv (k ⊗[F] E)).toAlgHom.comp (Algebra.lmul (k ⊗[F] E) (k ⊗[F] Fld P)))).toRingHom.toMonoidHom
theorem mulMat_mulVec (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (z y : k ⊗[F] Fld P) :
    mulMat φ z *ᵥ φ y = φ (z * y) := by
  change LinearMap.toMatrix' (φ.conj (LinearMap.mul _ _ z)) *ᵥ φ y = _
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp [LinearEquiv.conj_apply]
def torUnit : Tor P k →* (k ⊗[F] Fld P)ˣ :=
  Matrix.GeneralLinearGroup.det.comp (HR k (star' P) (one₁ P)).subtype
theorem torUnit_norm (t : Tor P k) : (torUnit t).1 * sigR k (star' P) (torUnit t).1 = 1 := by
  have h : Formalism.UG.cT _ t.1.1 * JR k (one₁ P) * t.1.1 = JR k (one₁ P) := t.2
  have h0 := congrFun (congrFun h 0) 0
  have e : (torUnit t).1 = t.1.1 0 0 := Matrix.det_fin_one _
  rw [e, mul_comm]
  simpa [Formalism.UG.cT, Matrix.mul_apply, JR] using h0
theorem unitary_of_hform {A : Type} [CommRing A] (s : A →+* A) (G M : Matrix (Fin n) (Fin n) A)
    (h : ∀ a b, Formalism.UG.hform s G (M *ᵥ a) (M *ᵥ b) = Formalism.UG.hform s G a b) : Formalism.UG.cT s M * G * M = G := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simp only [Formalism.UG.hform, Matrix.mulVec_single_one, Pi.single_apply, apply_ite s, map_one, map_zero, ite_mul,
    mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [← this, Finset.sum_comm]
  simp [Formalism.UG.cT, Matrix.mul_apply, Finset.sum_mul]
def torEmb {x : k ⊗[F] Fld P} {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} (h : IsIsom P k J x φ) :
    Tor P k →* HA k σ J :=
  ((Units.map (mulMat φ)).comp torUnit).codRestrict (HR k σ J) fun t => unitary_of_hform _ _ _ fun a b => by
    obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, rfl⟩ := φ.surjective b
    change Formalism.UG.hform _ _ (mulMat φ (torUnit t).1 *ᵥ _) (mulMat φ (torUnit t).1 *ᵥ _) = _
    rw [mulMat_mulVec, mulMat_mulVec, h, h, hx, hx]
    refine congrArg (trBase P k) ?_
    rw [map_mul]
    linear_combination (x * b * sigR k (star' P) a) * torUnit_norm t
def gam {x : k ⊗[F] Fld P} {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} (h : IsIsom P k J x φ) : HA k σ J :=
  torEmb h (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.diagH (star' P) (one₁ P) k (alphaRat P))
variable [TopologicalSpace k]
def centMeas {x : k ⊗[F] Fld P} {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} (h : IsIsom P k J x φ)
    (dt : Measure (Tor P k)) : Measure (cent (gam h)) :=
  (dt.map (torEmb h)).comap Subtype.val
variable (dg : Measure (HA k σ J)) (dt : Measure (Tor P k)) (f : HA k σ J → ℂ)
def orbCls (q : XSet P k J) : ℂ :=
  orbInt dg (gam q.2.choose_spec.choose_spec.2) (centMeas q.2.choose_spec.choose_spec.2 dt) f
def Phi : ℂ := ∑ᶠ q : XSet P k J, orbCls dg dt f q
def PhiOK : Prop :=
  (XSet P k J).Finite ∧ ∀ (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E))
    (h : IsIsom P k J x.1.1 φ),
      HasOrbInt dg (gam h) (centMeas h dt) f (orbCls dg dt f ⟨QuotientGroup.mk x, x, φ, rfl, h⟩)
end Poly
section Weyl
variable {r : ℕ}
def glChar (μ : Fin r → ℤ) (a : Fin r → ℂ) : ℂ :=
  (Matrix.of fun i j => a i ^ (μ j + (j.rev : ℕ))).det / (Matrix.of fun i j : Fin r => a i ^ (j.rev : ℕ)).det
def hiWt (lam : Fin r → ℤ) : Fin r → ℤ := fun j => lam j - ((((r - 1) / 2 : ℕ) : ℤ) - (j : ℕ))
example (l : ℤ) (a : ℂ) : glChar (hiWt ![l]) ![a] = a ^ l := by simp [glChar, hiWt]
example : hiWt ![1, 0, -1] = 0 := by decide
theorem exists_roots {Q : ℂ[X]} (hm : Q.Monic) (hd : Q.natDegree = r) : ∃ a : Fin r → ℂ, Q = ∏ i, (X - C (a i)) := by
  have hc : Q.roots.card = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨l, hl⟩ := Quotient.exists_rep Q.roots
  have hl' : (l : Multiset ℂ) = Q.roots := hl
  have hlen : l.length = r := by rw [← hd, ← hc, ← hl', Multiset.coe_card]
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc, ← hl', Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_fun_getElem]
  rfl
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
def cxRoots (τ : E →+* ℂ) (P : PPol σ r) : Fin r → ℂ :=
  (exists_roots (P.2.1.map τ) ((natDegree_map_eq_of_injective τ.injective _).trans P.2.2.2.1)).choose
end Weyl
section Global
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
def IsTorusMeas (P : PPol σ r) (dta : ∀ w : InfinitePlace F, Measure (Tor P w.Completion))
    (dtf : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Tor P (Fv F v))) (dt : Measure (Tor P (AF F))) : Prop :=
  IsRestrictedProd (star' P) (one₁ P) (stdLattice (Fld P) 1) dta dtf dt
def torVol (P : PPol σ r) (dt : Measure (Tor P (AF F))) : ENNReal :=
  quotMeasure (ratPts (star' P) (one₁ P)) dt univ
open Classical in

def PhiReal (P : PPol σ r) {w : InfinitePlace F} (τ : EmbOver E w) (lam : Fin r → ℤ)
    (dt : Measure (Tor P w.Completion)) : ℂ :=
  if CompactSpace (Tor P w.Completion) then conj (glChar (hiWt lam) (cxRoots τ.1 P)) / (dt.real univ : ℂ) else 0
def unipBlock (k : Type) [Field k] (r a : ℕ) : Set (GL (Fin r) k) :=
  {g | ∀ i j : Fin r, ¬ ((i : ℕ) < a ∧ a ≤ (j : ℕ)) → g.1 i j = (1 : Matrix (Fin r) (Fin r) k) i j}
def NoFixed {J : Matrix (Fin r) (Fin r) E} {L : Submodule (𝓞 E) (Fin r → E)} (T : TypeData σ J L) : Prop :=
  T.S.Nonempty ∧ ∀ a, 0 < a → a < r → ∃ v : T.S, ∀ y : T.W v, (∀ g ∈ unipBlock (ResF v.1) r a, T.τ v g y = y) → y = 0
def Gap (lam : Fin r → ℤ) : Prop := ∀ i j : Fin r, (j : ℕ) = i + 1 → (r : ℤ) ≤ lam i - lam j
def IsLatticeConj {r' : ℕ} {J : Matrix (Fin r) (Fin r) E} {J' : Matrix (Fin r') (Fin r') E}
    (L : Submodule (𝓞 E) (Fin r → E)) (L' : Submodule (𝓞 E) (Fin r' → E)) {v : HeightOneSpectrum (𝓞 F)}
    (j : GLoc σ J v ≃ₜ* GLoc σ J' v) : Prop :=
  ∃ a : (Fin r → Fv F v ⊗[F] E) ≃ₗ[Fv F v ⊗[F] E] (Fin r' → Fv F v ⊗[F] E),
    (∀ y y', hLin σ J' (Fv F v) (a y) (a y') = hLin σ J (Fv F v) y y') ∧
    (∀ y, a y ∈ latLoc F L' v ↔ y ∈ latLoc F L v) ∧
    ∀ g y, (matHom _ σ J' (j g)).1 *ᵥ a y = a ((matHom _ σ J g).1 *ᵥ y)
example {J : Matrix (Fin r) (Fin r) E} (L : Submodule (𝓞 E) (Fin r → E)) (v : HeightOneSpectrum (𝓞 F)) :
    IsLatticeConj (σ := σ) (J := J) (v := v) L L (ContinuousMulEquiv.refl _) :=
  ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩
example : Nonempty (PPol σ 1) :=
  ⟨⟨X - C 1, monic_X_sub_C 1, irreducible_X_sub_C 1, natDegree_X_sub_C 1, by simp, by
    have : reflect 1 (X - 1 : E[X]) = 1 - X := by
      rw [reflect_sub, ← pow_one (X : E[X]), reflect_monomial, reflect_one]; simp
    simp [sharp, this]⟩⟩
end Global
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsTestData (V : HSp D) (lam : D.what₂.Tau → Fin V.rank → ℤ) {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (μ : Measure (GA D V))
    (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ) : Prop :=
  Odd V.rank ∧ (∀ ρ, Gap (lam ρ)) ∧ (∀ ρ i, M.lam ρ i = lam ρ i) ∧ NoFixed T ∧
    IsRestrictedProd D.sp.cm.sig V.gram (frameLat V) μa μf μ ∧ IsTestArchG M μa fa ∧ IsTestFin T U μf ff
section Terms
variable (V : HSp D) (lam : D.what₂.Tau → Fin V.rank → ℤ) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
  (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ)
  (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ) (P : PPol D.sp.cm.sig V.rank)
  (dta : ∀ w : InfinitePlace D.host.F, Measure (Tor P w.Completion))
  (dtf : ∀ v : HeightOneSpectrum (𝓞 D.host.F), Measure (Tor P (Fv D.host.F v)))
  (dt : Measure (Tor P (AF D.host.F)))
def term : ℂ :=
  ((torVol P dt).toReal : ℂ) * (∏ᶠ v, Phi (J := V.gram) (μf v) (dtf v) (ff v)) *
    ∏ ρ : D.what₂.Tau, PhiReal P (embOverOf D ρ) (lam ρ) (dta (placeOf D ρ))
def termOrb : ℂ :=
  ((torVol P dt).toReal : ℂ) * (∏ᶠ v, Phi (J := V.gram) (μf v) (dtf v) (ff v)) *
    ∏ w : InfinitePlace D.host.F, Phi (J := V.gram) (μa w) (dta w) (fa w)
def FinOK : Prop :=
  torVol P dt ≠ ⊤ ∧ (∀ v, PhiOK (J := V.gram) (μf v) (dtf v) (ff v)) ∧
    ∀ᶠ v in cofinite, Phi (J := V.gram) (μf v) (dtf v) (ff v) = 1
end Terms
def ellKernel (V : HSp D) (f : GA D V → ℂ) (x : GA D V) : ℂ :=
  ∑ᶠ δ : {δ : GRat D.sp.cm.sig V.gram // Irreducible δ.1.1.charpoly}, f (x⁻¹ * ratEmb D.sp.cm.sig V.gram δ.1 * x)
def GeomExpansion : Prop :=
  ∀ (D : D7) (V : HSp D) (lam : D.what₂.Tau → Fin V.rank → ℤ) (S : D.what₂.Tau → SPar) (M : DSModel V S)
    (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ),
    IsTestData V lam M T U μa μf μ fa ff →
    ∀ (dta : ∀ (P : PPol D.sp.cm.sig V.rank) (w : InfinitePlace D.host.F), Measure (Tor P w.Completion))
      (dtf : ∀ (P : PPol D.sp.cm.sig V.rank) (v : HeightOneSpectrum (𝓞 D.host.F)), Measure (Tor P (Fv D.host.F v)))
      (dt : ∀ P : PPol D.sp.cm.sig V.rank, Measure (Tor P (AF D.host.F))),
      (∀ P, IsTorusMeas P (dta P) (dtf P) (dt P)) →
      (∀ P, FinOK V μf ff P (dtf P) (dt P)) ∧
      (Function.support fun P => term V lam μf ff P (dta P) (dtf P) (dt P)).Finite ∧
      HasTrace (RopG V μ (tensor D.sp.cm.sig V.gram fa ff)) (∑ᶠ P, term V lam μf ff P (dta P) (dtf P) (dt P))
def EllipticPart : Prop :=
  ∀ (D : D7) (V : HSp D) (lam : D.what₂.Tau → Fin V.rank → ℤ) (S : D.what₂.Tau → SPar) (M : DSModel V S)
    (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (μ : Measure (GA D V))
    (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ),
    IsTestData V lam M T U μa μf μ fa ff →
    ∀ (dta : ∀ (P : PPol D.sp.cm.sig V.rank) (w : InfinitePlace D.host.F), Measure (Tor P w.Completion))
      (dtf : ∀ (P : PPol D.sp.cm.sig V.rank) (v : HeightOneSpectrum (𝓞 D.host.F)), Measure (Tor P (Fv D.host.F v)))
      (dt : ∀ P : PPol D.sp.cm.sig V.rank, Measure (Tor P (AF D.host.F))),
      (∀ P, IsTorusMeas P (dta P) (dtf P) (dt P)) →
      (∀ P, FinOK V μf ff P (dtf P) (dt P) ∧ ∀ w, PhiOK (J := V.gram) (μa w) (dta P w) (fa w)) ∧
      (Function.support fun P => termOrb V μa μf fa ff P (dta P) (dtf P) (dt P)).Finite ∧
      Integrable (descend (GQ V) (ellKernel V (tensor D.sp.cm.sig V.gram fa ff))) (autMeasure V μ) ∧
      ∫ q, descend (GQ V) (ellKernel V (tensor D.sp.cm.sig V.gram fa ff)) q ∂autMeasure V μ =
        ∑ᶠ P, termOrb V μa μf fa ff P (dta P) (dtf P) (dt P)
def TraceEq : Prop :=
  ∀ (D : D7) (V : HSp D) (lam : D.what₂.Tau → Fin V.rank → ℤ) (S : D.what₂.Tau → SPar) (M : DSModel V S)
    (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ),
    IsTestData V lam M T U μa μf μ fa ff →
    ∀ (V' : HSp D) (hr : V'.rank = V.rank) (S' : D.what₂.Tau → SPar) (M' : DSModel V' S'),
      (∀ ρ i, M'.lam ρ i = lam ρ (i.cast hr)) →
      ∀ j : ∀ v, GLoc D.sp.cm.sig V.gram v ≃ₜ* GLoc D.sp.cm.sig V'.gram v,
        (∀ v, IsLatticeConj (frameLat V) (frameLat V') (j v)) →
        ∀ (μa' : ∀ w, Measure (GArch D.sp.cm.sig V'.gram w)) (μ' : Measure (GA D V')) [μ'.IsHaarMeasure]
          [μ'.IsMulRightInvariant] (fa' : ∀ w, GArch D.sp.cm.sig V'.gram w → ℂ),
          IsRestrictedProd D.sp.cm.sig V'.gram (frameLat V') μa' (fun v => (μf v).map (j v)) μ' →
          IsTestArchG M' μa' fa' →
          ∃ c : ℂ, HasTrace (RopG V μ (tensor D.sp.cm.sig V.gram fa ff)) c ∧
            HasTrace (RopG V' μ' (tensor D.sp.cm.sig V'.gram fa' (transfer j ff))) c
def TraceComparison : Prop := GeomExpansion ∧ EllipticPart ∧ TraceEq
end Record
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots


