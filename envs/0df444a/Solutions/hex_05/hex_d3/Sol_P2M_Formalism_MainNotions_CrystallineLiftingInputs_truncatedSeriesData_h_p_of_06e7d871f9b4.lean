-- Prove2me | solution 1 for P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_h_p_of_06e7d871f9b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:06.187987+00:00
-- url     : https://prove2.me/submissions/803d288c-9d9b-4a21-8bf5-7207ea961d5c

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_a4.hex_58.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_const_mem
import Theorems.hex_eb.hex_8f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_eq_uniformizer_mul_of_constantCoeff_zero
import Theorems.hex_a4.hex_7a.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_res_decomp
import Theorems.hex_54.hex_1c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_res_unique
import Theorems.hex_e7.hex_1d.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_h_g_of_de5e5990b767
import Theorems.hex_7d.hex_1c.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_h_q_of_32f4aa8748c1
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_87.hex_31.Thm_Formalism_MainNotions_LiftingTheory_lifta_reg
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_75.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____cc_4ec2a86900b2
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [IsDomain O] [CharZero O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : ((PD.p : ℕ) : O) ≠ 0)
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (z : R)
    (hz : ((W.χΓ W.gam : Oˣ) : O) = algebraMap R O z) (hz1 : ((PD.p : ℕ) : R) ∣ z - 1) :
    ∃ r ∈ W.AΔ, W.γA W.gam (Formalism.MainNotions.LiftingTheory.pk W 1) =
      (1 + W.π₀ * Formalism.MainNotions.LiftingTheory.qp W * r) * Formalism.MainNotions.LiftingTheory.pk W 1 := by
  have hLR := Formalism.MainNotions.LiftingTheory.lifta_ring_of W hR
  have hl : 2 ≤ PD.p := PD.hp.two_le
  have hπ := hLR.πΔ
  have hq := Formalism.MainNotions.LiftingTheory.lifta_qΔ W hπ
  set qp := Formalism.MainNotions.LiftingTheory.qp W
  set p1 := Formalism.MainNotions.LiftingTheory.pk W 1
  have hp1 : p1 = W.φA qp := by simp [p1, Formalism.MainNotions.LiftingTheory.pk]; rfl
  have hp1A : p1 ∈ W.AΔ := by rw [hp1]; exact Formalism.MainNotions.LiftingTheory.lifta_φΔ W _ hq
  obtain ⟨rq, hrq, hγq⟩ := hγq_of W hR z hz hz1
  set χ : LetA O n := algebraMap O (LetA O n) (W.χΓ W.gam : O)
  set u : LetA O n := χ + p1 * W.φA rq
  have huA : u ∈ W.AΔ := W.AΔ.add_mem (W.AΔ.algebraMap_mem _) (W.AΔ.mul_mem hp1A (Formalism.MainNotions.LiftingTheory.lifta_φΔ W _ hrq))
  have hγp1 : W.γA W.gam p1 = u * p1 := by
    rw [hp1, ← W.φA_γA, hγq, map_mul, map_add, map_mul]
    simp only [u, χ, AlgHom.commutes]
    rw [← hp1]
  obtain ⟨g', hg', hγg'⟩ := hγg_of W hR z hz hz1 p1 hp1A
  have hu1 : (u - 1) * p1 = W.π₀ * qp * g' := by rw [← hγg', hγp1]; ring
  obtain ⟨t, ht, hφπ⟩ := hLR.φπ
  have hp1e : p1 = ((PD.p : ℕ) : LetA O n) + W.π₀ * qp ^ (PD.p - 1) * t := by
    rw [hp1, show qp = W.π₀ + ((PD.p : ℕ) : LetA O n) from rfl, map_add, hφπ, map_natCast]
    simp only [Formalism.MainNotions.LiftingTheory.qp]
    ring
  obtain ⟨o, a, ha, hua⟩ := res_decomp W hlm hR (W.AΔ.sub_mem huA W.AΔ.one_mem)
  have hqp : qp ^ (PD.p - 1) = qp * qp ^ (PD.p - 2) := by rw [← pow_succ']; congr 1; omega

  have ho : o = 0 := by
    have hC : (fun i => PowerSeries.C (o i * ((PD.p : ℕ) : O)) : LetA O n) =
        qp * (W.π₀ * g' - a * p1 - (fun i => PowerSeries.C (o i)) * (W.π₀ * qp ^ (PD.p - 2) * t)) := by
      have e1 : (fun i => PowerSeries.C (o i * ((PD.p : ℕ) : O)) : LetA O n) =
          (fun i => PowerSeries.C (o i)) * ((PD.p : ℕ) : LetA O n) := by
        funext i; simp [map_mul]
      rw [e1]
      have e2 := hu1
      rw [hua, hp1e] at e2
      rw [hp1e, hqp] at *
      linear_combination e2
    have := res_unique W hlm hR _ (W.AΔ.sub_mem (W.AΔ.sub_mem (W.AΔ.mul_mem hπ hg') (W.AΔ.mul_mem ha hp1A))
      (W.AΔ.mul_mem (const_mem W o) (W.AΔ.mul_mem (W.AΔ.mul_mem hπ (W.AΔ.pow_mem hq _)) ht))) hC
    funext i
    have hi := congrFun this i
    simp only [Pi.zero_apply] at hi ⊢
    exact (mul_eq_zero.mp hi).resolve_right hl0
  have hua' : u - 1 = qp * a := by
    rw [hua, ho]
    have : (fun i => PowerSeries.C ((0 : ZMod n → O) i) : LetA O n) = 0 := by funext i; simp
    rw [this, zero_add]

  have hap : a * p1 = W.π₀ * g' := by
    apply Formalism.MainNotions.LiftingTheory.lifta_reg W qp _ _ hLR.qU
    rw [← mul_assoc, ← hua', hu1]; ring
  have ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0 := by
    intro i
    have e := congrArg (fun x : LetA O n => PowerSeries.constantCoeff (x i)) hap
    simp only [Pi.mul_apply, map_mul] at e
    have hcp : PowerSeries.constantCoeff (p1 i) = ((PD.p : ℕ) : O) := by
      rw [hp1e]
      simp [LocWach.π₀, Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_cc hR]
    have hcπ : PowerSeries.constantCoeff (W.π₀ i) = 0 := Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_cc hR
    rw [hcp, hcπ, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_right hl0
  obtain ⟨r, hr, har⟩ := eq_uniformizer_mul_of_constantCoeff_zero W hR ha ha0
  refine ⟨r, hr, ?_⟩
  rw [hγp1, show u = 1 + (u - 1) by ring, hua', har]
  ring
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
