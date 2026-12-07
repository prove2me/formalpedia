-- Prove2me | Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:27.687671+00:00
-- url     : https://prove2.me/theorems/10cdbfd5-5f61-527a-91dd-318821743b25
-- title:
--   Is Potential Phi Sub
-- statement:
--   Definitions and structural lemmas for Is Potential Phi Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsPotentialPhiSub.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_bd.hex_88.Thm_GlobalTheory_BKReal_PiSys_iTot_E
import Theorems.hex_c8.hex_c4.Thm_GlobalTheory_BKReal_galOB_toOB
import Theorems.hex_c7.hex_9a.Thm_GlobalTheory_BKReal_galOW_inclO
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_BKReal_toBcris_apply
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_BK_PhiMod_EN_apply
import Theorems.hex_58.hex_27.Thm_GlobalTheory_BK_PhiMod_EN_mem_Man_of_basis
import Theorems.hex_2e.hex_14.Thm_GlobalTheory_BK_PhiMod_M_le_Man
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_05.hex_64.Thm_GlobalTheory_BK_PhiMod_nabla_mem_MM_of_basis
import Theorems.hex_75.hex_10.Thm_GlobalTheory_BK_PhiMod_phiD_apply
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_BK_PhiMod_phi_apply
import Theorems.hex_f6.hex_9e.Thm_GlobalTheory_BK_PhiMod_phi_bas
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_BK_PhiMod_xi_unique
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_85.hex_9d.Thm_GlobalTheory_BK_cst_single
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_0b.hex_89.Thm_GlobalTheory_BK_mem_A
import Theorems.hex_94.hex_60.Thm_GlobalTheory_BK_mem_away
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_66.hex_bb.Thm_GlobalTheory_BK_ringAct_E
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
open scoped Formalism.Per
namespace GlobalTheory.BKGal.UnitModel
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G]
omit [NeZero a] [NeZero e] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedAlgebra ℚ_[l] K] in

theorem xi_unit (d : (unitMod l a e O K ι).D) : (unitMod l a e O K ι).xi d = cst d :=
  (PhiMod.xi_unique _ (s := fun d => cst d) red_cst (fun d => by
    ext1 τ
    rw [PhiMod.phi_apply, mx_unitMod, Matrix.one_mulVec]
    ext1 i
    rw [cst_apply, PhiMod.phiD_apply, PhiMod.mx0, mx_unitMod, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    simp [PhiMod.phiD_apply, PhiMod.mx0, mx_unitMod, frob_C]) d).symm
omit [NeZero a] [NeZero e] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedAlgebra ℚ_[l] K] in

theorem nabla_bas (i : ι) : (unitMod l a e O K ι).nabla (bas i) = 0 := by
  rw [← cst_single, ← xi_unit (O := O) (l := l) (e := e), PhiMod.nabla_xi]
omit [NeZero a] [NeZero e] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedAlgebra ℚ_[l] K] in

theorem phi_bas_unit (i : ι) : (unitMod l a e O K ι).phi (bas i) = bas i := by
  ext1 τ
  rw [PhiMod.phi_bas, mx_unitMod]
  ext1 j
  simp [bas, Matrix.one_apply, Pi.single_apply]
variable [TameDescentExponentData K l e a]
variable (O K l e a ι) in

def unitDesc : Descent (unitMod l a e O K ι) :=
  Descent.ofMatrix _ (fun _ _ => 1)
    (fun _ _ i j => by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
    (fun _ => rfl)
    (fun _ _ _ => by rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul])
    fun _ _ => by
      rw [mx_unitMod, mx_unitMod, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_one _ (map_zero _) (map_one _)]
omit [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] in

theorem unitDesc_act (γ : TameGal K l e a) (v : Vec K a ι) (τ : ZMod a) (i : ι) :
    (unitDesc l a e O K ι).act γ v τ i = ringAct γ (fun σ => v σ i) τ := by
  change Descent.matAct γ (fun _ => 1) v τ i = _
  rw [Descent.matAct_apply, Matrix.one_mulVec, ringAct_apply]
variable (O K l e a ι) in

def unitDat (η H : ℕ) : BKDat O K l e a ι η H where
  toPhiMod := unitMod l a e O K ι
  desc := unitDesc l a e O K ι
  nabla_mem _ := PhiMod.nabla_mem_MM_of_basis _
    (fun i => by rw [phi_bas_unit, nabla_bas]; exact zero_mem _)
    fun i => PhiMod.ext_mono _ (A_le_S l e) (PhiMod.phi_mem_L _ (PhiMod.bas_mem_M _ i))
  EN_mem _ hm := PhiMod.EN_mem_Man_of_basis _ (fun i => by
    rw [PhiMod.EN_apply, PhiMod.conn_apply, nabla_bas, smul_zero, smul_zero]
    exact zero_mem _) (PhiMod.M_le_Man _ hm)
  lower m hm := mem_ext_unitMod.2 fun τ i => mul_mem (pow_mem (E_mem l e _) _) (mem_tot.1 hm τ i)
  upper m hm := mem_tot.2 fun τ i => mul_mem (pow_mem (E_mem l e _) _) (mem_ext_unitMod.1 hm τ i)
theorem galOW_iW_of_covers {h : GQ l} {γ : TameGal K l e a} (hc : Covers K t ϖ h γ)
    (f f' : ZMod a → invE l e (A O K))
    (hf : ∀ τ, (f' τ : K⟦X⟧) = ringAct γ (fun σ => (f σ : K⟦X⟧)) τ) :
    galOW O h (ϖ.iW t K f) = ϖ.iW t K f' := by
  choose n hn using fun τ => mem_away.1 (f τ).2
  let N := ∑ τ, n τ
  have hN : ∀ τ, E K l e ^ N * (f τ : K⟦X⟧) ∈ A O K := fun τ => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ τ))
    rw [show N = k + n τ from hk, pow_add, mul_assoc]
    exact mul_mem (pow_mem (E_mem l e _) _) (hn τ)
  have hE : ringAct γ (fun σ => E K l e ^ N * (f σ : K⟦X⟧)) =
      fun τ => E K l e ^ N * (f' τ : K⟦X⟧) := by
    have : (fun σ => E K l e ^ N * (f σ : K⟦X⟧)) =
        (fun _ : ZMod a => E K l e) ^ N * fun σ => (f σ : K⟦X⟧) := rfl
    rw [this, map_mul, map_pow, ringAct_E]
    exact funext fun τ => by rw [hf τ]; rfl
  have hN' : ∀ τ, E K l e ^ N * (f' τ : K⟦X⟧) ∈ A O K := fun τ => by
    rw [← congrFun hE τ]
    exact rot_A.ringAct_mem γ hN τ
  have h1 := hc (fun τ => ⟨_, hN τ⟩) (fun τ => ⟨_, hN' τ⟩) fun τ => (congrFun hE τ).symm
  have h2 := hc (fun _ => EIn l e _) (fun _ => EIn l e _) fun τ => (congrFun (ringAct_E γ) τ).symm
  set ε : OW l O := inclO l O (ϖ.iTot t K fun _ => EIn l e _) with hε
  have hu : IsUnit ε := by
    rw [hε, PiSys.iTot_E, ← ϖ.iA_E a O K]
    exact ϖ.isUnit_inclO_iA_E O K
  have key : ∀ (g : ZMod a → invE l e (A O K)) (hg : ∀ τ, E K l e ^ N * (g τ : K⟦X⟧) ∈ A O K),
      inclO l O (ϖ.iTot t K fun τ => ⟨_, hg τ⟩) = ε ^ N * ϖ.iW t K g := fun g hg => by
    rw [hε, ← ϖ.iW_of_mem t K, ← ϖ.iW_of_mem t K, ← map_pow, ← map_mul]
    rfl
  have h3 := congrArg (inclO l O) h1
  rw [← galOW_inclO, key, key, map_mul, map_pow, hε, galOW_inclO, h2] at h3
  exact (hu.pow N).mul_left_cancel h3
omit [TameDescentExponentData K l e a] in

theorem galOB_iB_const {h : GQ l} (hh : h ∈ GK (ϖ.field a)) (f : ZMod a → invL l (S O K e))
    (c : ZMod a → K) (hf : ∀ τ, (f τ : K⟦X⟧) = C (c τ)) : galOB O h (ϖ.iB t K f) = ϖ.iB t K f := by
  rw [PiSys.iB, glue_apply, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul]
  congr 1
  · exact (galOB_toOB h _).trans (congrArg _ (galOCr_idem t ϖ ⟨h, hh⟩ τ))
  · obtain ⟨n, hn⟩ := monomial_mem_invL (O := O) l 0 (c τ)
    obtain ⟨o, ho⟩ := (IsUnitBall.mem_range_iff (O := O) ((l : K) ^ n * c τ)).2 (by
      have h0 := mem_A.1 hn 0
      rwa [SubringClass.coe_natCast, ← map_natCast (C : K →+* K⟦X⟧), ← map_pow, coeff_C_mul,
        coeff_monomial_same] at h0)
    have h1 : (l : invL l (S O K e)) ^ n * f τ = algebraMap O _ o := Subtype.ext (by
      rw [Subalgebra.coe_algebraMap, algebraMap_eq_C, ho]
      simp [hf τ])
    have h2 := congrArg (ϖ.iSl O K) h1
    rw [map_mul, map_pow, map_natCast, AlgHom.commutes] at h2
    have h3 := congrArg (galOB O h) h2
    rw [map_mul, map_pow, map_natCast, AlgHom.commutes, ← h2] at h3
    exact (isUnit_l_OB.pow n).mul_left_cancel h3
def coordEq (R : Type) [CommRing R] [Algebra O R] (T : LocLat G ℚ_[l] K O) (b : Module.Basis ι O ↥T.L.T) :
    (ι → R) ≃ₗ[R] TW R T := (b.baseChange R).equivFun.symm
omit [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsUltrametricDist K] [IsUnitBall O K]
  [DecidableEq ι] in

theorem coordEq_apply (R : Type) [CommRing R] [Algebra O R] (T : LocLat G ℚ_[l] K O)
    (b : Module.Basis ι O ↥T.L.T) (v : ι → R) : coordEq R T b v = ∑ i, v i ⊗ₜ[O] b i := by
  simp only [coordEq, Module.Basis.equivFun_symm_apply, Module.Basis.baseChange_apply, smul_tmul',
    smul_eq_mul, mul_one]
def unitGal (s : G →* GQ l) (η H : ℕ) (T : LocLat G ℚ_[l] K O) (hT : ∀ g x, T.ρ g x = x)
    (b : Module.Basis ι O ↥T.L.T) : GalDat t ϖ s (unitDat l a e O K ι η H) T where
  I := unitIdent t ϖ T b
  jB := coordEq (OB l O) T b
  cmp c z h := by
    obtain ⟨c', rfl⟩ := (coordEq (OA l O) T b).surjective z
    have h1 : (unitIdent t ϖ T b).j (inclL t ϖ (unitMod l a e O K ι) c) =
        (unitIdent t ϖ T b).j (inclL t ϖ (unitMod l a e O K ι) c') := by
      refine h.trans ?_
      rw [unitIdent_j, coordEq_apply, map_sum, inclL_apply, frobMat_unitMod, Matrix.one_mulVec]
      rfl
    obtain rfl := inclL_injective t ϖ _ ((unitIdent t ϖ T b).j.injective h1)
    rw [coordEq_apply, coordEq_apply, map_sum]
    rfl
  desc g γ hc v v' hv := by
    refine (unitIdent_act t ϖ T b (s g) (hT g) _).trans (funext fun i => ?_)
    exact galOW_iW_of_covers t ϖ hc _ _ fun τ =>
      (congrFun (congrFun hv τ) i).trans (unitDesc_act γ v.1 τ i)
  stable g := (Ident.exists_isLMat_iff _ _ _).1 ⟨1, isLMat_unitIdent t ϖ T b (s g) (hT g)⟩
  horiz g hg d h := by
    rw [coordEq_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : T.actT g (b i) = b i := Subtype.ext (hT g _)
    rw [actB, TWact, TensorProduct.map_tmul, h1, AlgHom.toLinearMap_apply, toBcris_apply,
      galOB_iB_const t ϖ hg _ (fun τ => d τ i) fun τ => ?_]
    change ((unitMod l a e O K ι).mxInv τ *ᵥ (unitMod l a e O K ι).xi d τ) i = _
    rw [mxInv_unitMod, Matrix.one_mulVec, xi_unit, cst_apply]
def unitPack {LL : FinExt l} [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (η H : ℕ) (T : QLat LL)
    (hT : ∀ g x, T.ρ g x = x) : Pack a ϖ η H T where
  n := _
  D := unitDat l a e _ _ _ η H
  R := unitGal _ ϖ (sQ l) η H T hT (latBasis T)
  isBK := isBK_unitIdent (thetaW a LL) ϖ (T := resF T (ϖ.field a)) (fun g x => hT _ x) (latBasis T)
omit [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] in
variable (O K G l) in

theorem finrank_unitLat : Module.finrank O ↥(unitLat G : LocLat G ℚ_[l] K O).L.T = 1 := by
  have : Nontrivial O := (algebraMap O K).domain_nontrivial
  exact (LinearEquiv.ofInjective (Algebra.linearMap O K) IsUnitBall.inj).finrank_eq.symm.trans
    (Module.finrank_self O)
example {LL : FinExt l} [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] :
    (unitPack (a := a) ϖ 1 2 (unitLat (Gl l) : QLat LL) fun _ _ => rfl).n = 1 :=
  finrank_unitLat l ↥(OL LL) ↥LL.1 (Gl l)
end GlobalTheory.BKGal.UnitModel


