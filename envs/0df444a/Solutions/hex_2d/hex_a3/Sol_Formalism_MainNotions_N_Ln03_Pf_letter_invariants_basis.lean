-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.letter_invariants_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:51.562042+00:00
-- url     : https://prove2.me/submissions/f5f94b98-540a-4bb1-a074-c7f04bf0ef53

import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants
import Definitions.hex_4d.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ExistsBasisOfSurjective
import Definitions.hex_ec.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_BasisCombinationMemInvariants
import Theorems.hex_36.hex_b6.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_repr_mem_letter
import Theorems.hex_51.hex_c4.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_combination_mem_invariants
import Theorems.hex_dd.hex_6f.Thm_Formalism_MainNotions_N_Ln03_Pf_basis_coefficients_unique
import Theorems.hex_3f.hex_f9.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_preimage_letter_ring
import Theorems.hex_06.hex_5f.Thm_Formalism_MainNotions_N_Ln03_Pf_letter_coefficients_mul_mem
import Theorems.hex_fd.hex_e1.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_sum_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_45.hex_45.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_injective
import Theorems.hex_5f.hex_22.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
variable {T : LocLat G Qp LL O} {r : ℕ}
variable (B : Module.Basis (Fin r) W.EE (W.DD T)) (hB : ∀ j, ∀ δ ∈ W.DelF, W.γD T δ (B j) = B j)
include hB
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (i : ZMod n) {ι : Type} [Fintype ι]
    (C : Module.Basis ι (k17R W i) (Fin r → k17R W i)) :
    LBasis W T i (fun t => ∑ l, letterRingVal W i (C t l) • B l) := by
  have hlc : ∀ c : ι → W.EE, lc (fun t => ∑ l, letterRingVal W i (C t l) • B l) c =
      ∑ l, (∑ t, c t * letterRingVal W i (C t l)) • B l := by
    intro c
    simp only [lc, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨fun c hc => ?_, fun c c' hc hc' h => ?_, fun x hx => ?_⟩
  · rw [hlc]
    exact basis_combination_mem_invariants B hB i _ fun l =>
      AddSubgroup.sum_mem _ fun t _ => letter_coefficients_mul_mem (hc t) (letterRing_val_mem i _)
  · obtain ⟨a, ha⟩ := exists_preimage_letter_ring i c hc
    obtain ⟨a', ha'⟩ := exists_preimage_letter_ring i c' hc'
    rw [hlc, hlc] at h
    have h1 := basis_coefficients_unique B h
    have h2 : ∑ t, a t • C t = ∑ t, a' t • C t := by
      funext l
      apply letterRing_val_injective i
      rw [← letterRing_sum_mul, ← letterRing_sum_mul]
      simp only [ha, ha']
      exact congrFun h1 l
    have h3 : a = a' := by
      have h4 := Fintype.linearIndependent_iff.1 C.linearIndependent (a - a') (by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h2, sub_self])
      funext t
      exact sub_eq_zero.1 (h4 t)
    funext t
    rw [← ha, ← ha', h3]
  · obtain ⟨u, hu⟩ := exists_preimage_letter_ring i (fun l => B.repr x l) (basis_repr_mem_letter B hB i x hx)
    refine ⟨fun t => letterRingVal W i (C.repr u t), fun t => letterRing_val_mem i _, ?_⟩
    rw [hlc]
    conv_rhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [letterRing_sum_mul, C.sum_repr u, hu]
end Formalism.MainNotions.N.Ln03.Pf
