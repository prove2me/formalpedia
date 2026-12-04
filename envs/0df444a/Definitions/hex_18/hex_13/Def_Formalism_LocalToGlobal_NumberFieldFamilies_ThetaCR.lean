-- Prove2me | Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:23:57.944622+00:00
-- url     : https://prove2.me/theorems/1813f06e-9cd5-5169-9e17-9fbf998f4ca1
-- title:
--   Theta CR
-- statement:
--   Definitions and structural lemmas for Theta CR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCR.lean

import Definitions.hex_ef.hex_a8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCX
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5a.hex_1e.Thm_Formalism_L2_Fam_ThC_conj_ex
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ea.hex_db.Thm_Formalism_UG_P_mem_Upq_iff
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Inh
section Cover
variable (p q : ℕ)
def covHom : covSub p q →* UpqT p q where
  toFun x := (⟨x.1.1, x.2.1⟩ : Formalism.UG.Upq p q)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem norm_sq_one (x : covSub p q) : ‖((x.1.2 : ℂˣ) : ℂ)‖ = 1 := by
  have h1 := x.2.2
  have h2 := congrArg Matrix.det ((mem_Upq_iff p q _).1 x.2.1)
  have hJ : (Jm p q).det ≠ 0 := fun h => by
    have := congrArg Matrix.det (Jm_sq p q)
    rw [Matrix.det_mul, h, Matrix.det_one, zero_mul] at this
    exact zero_ne_one this
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm, mul_eq_right₀ hJ] at h2
  have h3 := congrArg norm h2
  rw [norm_mul, norm_star, ← h1, norm_pow, norm_one, ← pow_add] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h3
theorem cov_haar (ν : Measure (UpqT p q)) (hν : ν.IsHaarMeasure) : ∃ c : NNReal, 0 < c ∧
    Measure.map (stdGrp p q).covU (c • (stdGrp p q).haar) = ν := by
  have i1 : BorelSpace (UpqT p q) := ⟨rfl⟩
  have i2 : IsTopologicalGroup (UpqT p q) := inferInstanceAs (IsTopologicalGroup (Formalism.UG.Upq p q))
  have hcl : IsClosed (Formalism.UG.Upq p q : Set (GL (Ix p q) ℂ)) := by
    have hv : Continuous fun x : GL (Ix p q) ℂ => (x : Mat p q) := Units.continuous_val
    exact isClosed_eq ((hv.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hv) continuous_const
  have i3 : LocallyCompactSpace (UpqT p q) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have i5 : SecondCountableTopology (Mat p q) := inferInstanceAs (SecondCountableTopology (Ix p q → Ix p q → ℂ))
  have i7 : SecondCountableTopology (Mat p q)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have i6 : SecondCountableTopology (GL (Ix p q) ℂ) := Units.isEmbedding_embedProduct.secondCountableTopology
  have i4 : SecondCountableTopology (UpqT p q) := (Topology.IsEmbedding.subtypeVal (p := fun g : GL (Ix p q) ℂ => g ∈ Formalism.UG.Upq p q)).secondCountableTopology
  let f : (stdGrp p q).G →* UpqT p q := covHom p q
  have fc : Continuous f := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have fs : Function.Surjective f := by
    intro g
    let g' : Formalism.UG.Upq p q := g
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((g'.1 : Mat p q).det)
    have h0 : z ≠ 0 := fun h => (Matrix.isUnits_det_units g'.1).ne_zero (by rw [hz, h, zero_mul])
    exact ⟨(⟨(g'.1, Units.mk0 z h0), g'.2, by rw [hz, sq]; rfl⟩ : covSub p q), rfl⟩
  have fp : Filter.Tendsto f (Filter.cocompact _) (Filter.cocompact _) := by
    refine Filter.hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
    have hS : IsCompact (Set.range Circle.toUnits) := isCompact_range AdBC.toUnits_cont
    have hK' : IsCompact ((fun g : Formalism.UG.Upq p q => g.1) '' K) := hK.image continuous_subtype_val
    have hc := (covSub_closed p q).isClosedEmbedding_subtypeVal.isCompact_preimage (hK'.prod hS)
    refine Filter.mem_of_superset hc.compl_mem_cocompact fun x hx hx' => hx ⟨⟨f x, hx', rfl⟩, ?_⟩
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (norm_sq_one p q x)⟩, Units.ext rfl⟩
  have hm := Measure.isHaarMeasure_map (stdGrp p q).haar f fc fs fp
  refine ⟨Measure.haarScalarFactor ν (Measure.map f (stdGrp p q).haar),
    Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  have e := Measure.isMulLeftInvariant_eq_smul ν (Measure.map f (stdGrp p q).haar)
  conv_rhs => rw [e]
  exact Measure.map_smul _ _ _
def grpCd (cd : CDHaar) : GrpData p q :=
  { stdGrp p q with
    haar := (cov_haar p q (cd.cd p q) (cd.haar p q)).choose • (stdGrp p q).haar
    isHaar := Measure.IsHaarMeasure.nnreal_smul _ (cov_haar p q (cd.cd p q) (cd.haar p q)).choose_spec.1.ne' }
end Cover
def DSPar (cd : CDHaar) : Prop :=
  ∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → ∃ R : DSRep (grpCd p q cd), HasParam R lam
theorem param_ex (p q : ℕ) : ∃ lam : Ix p q → ℚ, IsParam lam := by
  refine ⟨fun a => -((finSumFinEquiv a : Fin (p + q)) : ℕ), fun a b h => ?_, fun a b h => ?_,
    fun a => ⟨-(2 * ((finSumFinEquiv a : Fin (p + q)) : ℕ)), by push_cast; ring⟩,
    fun a b => ⟨-((finSumFinEquiv a : Fin (p + q)) : ℕ) + ((finSumFinEquiv b : Fin (p + q)) : ℕ), by push_cast; ring⟩⟩
  · apply finSumFinEquiv.injective
    apply Fin.ext
    exact_mod_cast neg_injective h
  · rcases a with a | a <;> rcases b with b | b <;> simp only [posC] at h <;> simp <;> exact h
open Classical in

def provC (cd : CDHaar) (hF : FockExists) (hD : DSPar cd) : ProvA where
  grp := fun p q => grpCd p q cd
  fock := fun p q r s =>
    let C := (hF p q r s).some
    { H := C.H, Om := C.Om, isom := C.isom, cont := C.cont, ι := C.ι, ι_inj := C.ι_inj, dense := C.dense,
      fockIP := C.fockIP, der := C.der, emb := embStd p q r s, emb_cov := fun _ _ => rfl, emb_sq := fun _ _ => rfl }
  ds := fun p q lam => if h : IsParam lam then (hD p q lam h).choose else (hD p q _ (param_ex p q).choose_spec).choose
variable {D : D7}
theorem gram_coord (V : HSp D) (x y : V.V) :
    V.hT x y = ∑ i, ∑ j, star (V.frame.repr x i) * V.gram i j * V.frame.repr y j := by
  conv_lhs => rw [← V.frame.sum_repr x, ← V.frame.sum_repr y]
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
    RingHom.id_apply, HSpace.gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
def colM (V : HSp D) {n : ℕ} (v : Fin n → V.V) : Matrix (Fin V.rank) (Fin n) D.host.E := fun i k => V.frame.repr (v k) i
theorem colM_gram (V : HSp D) {n m : ℕ} (v : Fin n → V.V) (w : Fin m → V.V) (a : Fin n) (b : Fin m) :
    (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (colM V v) * V.gram * colM V w) a b = V.hT (v a) (w b) := by
  rw [gram_coord, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl
theorem colM_vec (V : HSp D) {n : ℕ} (v : Fin n → V.V) (z : V.V) (a : Fin n) :
    (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (colM V v) * V.gram).mulVec (V.frame.repr z) a = V.hT (v a) z :=
  (colM_gram V v (fun _ : Fin 1 => z) a 0)
theorem frameMat_eq (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V) : frameMat A B ι = colM A fun k => ι (B.frame k) := by
  ext i k
  rw [frameMat, LinearMap.toMatrix_apply]
  rfl
def besselFlagHyperbolic (D : D7) (c : Fin D.R.rS → D.host.E) (hc : ∀ i, c i ≠ 0) (y : GfC (D.sp.Y 0)) :
    BesDat (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) where
  ρ := D.R.rS
  codim := by
    rw [D.sp.X_rank 0 (Nat.zero_le _), D.sp.Y_rank 0 (Nat.zero_le _)]
    have := D.R.rS_two
    show D.R.k + 0 * (D.R.t + 1) + 2 * D.R.rS + 1 = D.R.k + D.R.m - 1 + 0 * D.R.t
    omega
  e := colM (D.sp.Y 0) D.sp.hypE
  e_iso := ⟨by
    have h1 : LinearIndependent D.host.E D.sp.hypE := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have e := congrArg (fun x => (D.sp.Y 0).hT (D.sp.hypF i) x) hg
      have hfe : ∀ k, (D.sp.Y 0).hT (D.sp.hypF i) (D.sp.hypE k) = if k = i then 1 else 0 := fun k => by
        rw [← (D.sp.Y 0).herm.eq, D.sp.hyp_ef]
        split_ifs <;> simp
      simpa [map_sum, hfe] using e
    exact h1.map' (D.sp.Y 0).frame.equivFun.toLinearMap (LinearEquiv.ker _),
    by ext a b; rw [colM_gram, D.sp.hyp_ee]; rfl⟩
  e_perp := by ext a b; rw [frameMat_eq, colM_gram, (D.sp.hyp_orthX b _).1]; rfl
  z := (D.sp.Y 0).frame.repr D.sp.zm
  z_perpA := by funext a; rw [frameMat_eq, colM_vec, D.sp.zm_orth]; rfl
  z_perpE := by
    funext a
    rw [colM_vec, ← (D.sp.Y 0).herm.eq, (D.sp.hyp_orthz a).1]
    simp
  z_ne := by
    have e : Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) (D.sp.Y 0).gram ((D.sp.Y 0).frame.repr D.sp.zm)
      ((D.sp.Y 0).frame.repr D.sp.zm) = (D.sp.Y 0).hT D.sp.zm D.sp.zm := (gram_coord _ _ _).symm
    rw [e, D.sp.zm_norm, neg_ne_zero]
    exact Nat.cast_ne_zero.2 D.sp.T_prime.ne_zero
  c := c
  c_ne := hc
  y := y
theorem bessel_flag_dual : IsDualFlag (besselFlagHyperbolic D (fun _ => 1) (fun _ => one_ne_zero) 1) (colM (D.sp.Y 0) D.sp.hypF) := by
  have hfe : ∀ i k, (D.sp.Y 0).hT (D.sp.hypF i) (D.sp.hypE k) = if k = i then 1 else 0 := fun i k => by
    rw [← (D.sp.Y 0).herm.eq, D.sp.hyp_ef]
    split_ifs <;> simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : LinearIndependent D.host.E D.sp.hypF := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have e := congrArg (fun x => (D.sp.Y 0).hT (D.sp.hypE i) x) hg
      simpa [map_sum, D.sp.hyp_ef] using e
    exact h1.map' (D.sp.Y 0).frame.equivFun.toLinearMap (LinearEquiv.ker _)
  · refine Matrix.ext fun a b => (colM_gram (D.sp.Y 0) D.sp.hypF D.sp.hypF a b).trans ?_
    exact D.sp.hyp_ff a b
  · refine Matrix.ext fun a b => (colM_gram (D.sp.Y 0) D.sp.hypE D.sp.hypF a b).trans ?_
    by_cases h : a = b
    · subst h; rw [Matrix.one_apply_eq]; exact (D.sp.hyp_ef a a).trans (if_pos rfl)
    · rw [Matrix.one_apply_ne h]; exact (D.sp.hyp_ef a b).trans (if_neg h)
  · refine Matrix.ext fun a b => ?_
    rw [frameMat_eq]
    refine (colM_gram (D.sp.Y 0) (fun k => D.sp.iXY 0 ((D.sp.X 0).frame k)) D.sp.hypF a b).trans ?_
    rw [(D.sp.hyp_orthX b _).2]; rfl
  · funext a
    refine (colM_vec (D.sp.Y 0) D.sp.hypF D.sp.zm a).trans ?_
    rw [← (D.sp.Y 0).herm.eq, (D.sp.hyp_orthz a).2]; simp
variable {ψ : AddChar (AF D.host.F) ℂ}
def freeOf (Om : WeilC ψ) (petF : HSp D → ℝ) (hp : ∀ V, 0 < petF V)
    (rowAF : ∀ (μ : D.what₂.Tup) (j : ℕ), D.what₂.Mult μ j →ₗ[ℂ] cuspC D (D.sp.Y j))
    (PhiY : ∀ (_μ : D.what₂.Tup) (j : ℕ), schC ψ (D.sp.Y (j + 1)) (D.sp.Y j))
    (mY : D.what₂.Tup → ℕ → ℝ) (h1 : ∀ μ j, 0 < mY μ j) (h2 : ∀ j, mY D.what₂.mu0 j = 1) (h3 : ∀ μ, mY μ 0 = 1) : Free Om where
  petF := petF
  petF_pos := hp
  fact := fun _ _ => Set.univ
  conjS := fun V W => (conj_ex (kfinC ψ V W)).choose
  conjS_add := fun V W => (conj_ex (kfinC ψ V W)).choose_spec.1
  conjS_smul := fun V W => (conj_ex (kfinC ψ V W)).choose_spec.2.1
  conjS_conjS := fun V W => (conj_ex (kfinC ψ V W)).choose_spec.2.2.1
  conjS_fact := fun _ _ _ _ => Set.mem_univ _
  conjS_kfin := fun V W => (conj_ex (kfinC ψ V W)).choose_spec.2.2.2
  PosE := fun _ _ _ => PUnit
  FJd := fun _ _ _ => PUnit
  BE := fun _ _ _ _ _ _ _ => 0
  BE_right := fun _ _ _ _ _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  BE_add := fun _ _ _ _ _ _ _ _ => by simp
  BE_smul := fun _ _ _ _ _ _ _ _ => by simp
  pos1 := fun _ => ⟨besselFlagHyperbolic D (fun _ => 1) (fun _ => one_ne_zero) 1, rfl⟩
  posSym := fun _ => ⟨besselFlagHyperbolic D (fun _ => 1) (fun _ => one_ne_zero) 1, rfl⟩
  f1 := fun _ => colM (D.sp.Y 0) D.sp.hypF
  free_flag_dual := fun _ => bessel_flag_dual
  colAF := fun _ _ _ => 0
  PhiX := fun _ _ _ => 0
  rowAF := rowAF
  PhiY := PhiY
  PhiYLow := fun _ _ _ => 0
  PhiYupLow := fun _ _ _ => 0
  mY := mY
  mY_pos := h1
  adelicDataRowMeasureScale_trivialTuple := h2
  mY_zero := h3
section Emb
variable {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V}
def prM (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V) : Matrix (Fin B.rank) (Fin A.rank) D.host.E :=
  B.gram⁻¹ * (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (frameMat A B ι) * A.gram)
def coM (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V) : Matrix (Fin A.rank) (Fin A.rank) D.host.E :=
  1 - frameMat A B ι * prM A B ι
end Emb
section Rows
variable (X : ThetaX D)
def ioOf (μ : D.what₂.Tup) (j : ℕ) (y : D.what₂.Mult μ (j + 1)) : D.what₂.Mult μ j :=
  haveI : CompleteSpace (D.what₂.Mult μ j) := FiniteDimensional.complete ℂ _
  (InnerProductSpace.toDual ℂ (D.what₂.Mult μ j)).symm (LinearMap.toContinuousLinearMap
    ((X.mY μ j : ℂ) • ((X.pet_right _ (X.dnY μ j (X.rowAF μ (j + 1) y))).mk' _) ∘ₗ X.rowAF μ j))
end Rows
end Formalism.L2.Fam.ThC
end


