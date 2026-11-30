-- Prove2me | solution 1 for Formalism.L2.DIV.ps_gram_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:40:35.630052+00:00
-- url     : https://prove2.me/submissions/f4e670a4-d18b-4103-bc78-a3f5f9f9abfd

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
private lemma fockQ_eq_sum_coeff_mul_factorial {σ : Type} (f g : MvPolynomial σ ℚ) (s : Finset (σ →₀ ℕ)) (hs : f.support ⊆ s) :
    Formalism.GradedWeylDivisibility.fockQ f g = ∑ m ∈ s, f.coeff m * g.coeff m * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℚ) := by
  unfold Formalism.GradedWeylDivisibility.fockQ
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  ring
end Formalism.L2.DIV
end
end

set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution {σ κ : Type} [Fintype κ] [DecidableEq κ] (q : κ → MvPolynomial σ ℚ)
    (hq : LinearIndependent ℚ q) : (Matrix.of fun i j => Formalism.GradedWeylDivisibility.fockQ (q i) (q j)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i => (q i).support with hS
  set w : (σ →₀ ℕ) → ℚ := fun m => ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℚ) with hw
  set p : MvPolynomial σ ℚ := ∑ j, v j • q j with hp
  have hpc : ∀ m, p.coeff m = ∑ j, v j * (q j).coeff m := by
    intro m
    simp [hp, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  have hsub : ∀ i, (q i).support ⊆ S := fun i =>
    Finset.subset_biUnion_of_mem (fun j => (q j).support) (Finset.mem_univ i)
  have hwpos : ∀ m, 0 < w m := fun m => by
    simp only [hw]
    exact_mod_cast Finset.prod_pos fun k _ => Nat.factorial_pos _
  have e1 : ∀ i, ∑ j, Formalism.GradedWeylDivisibility.fockQ (q i) (q j) * v j = 0 := by
    intro i
    have := congrFun hv i
    simpa [Matrix.mulVec, dotProduct] using this
  have hexp : ∀ m, p.coeff m * p.coeff m * w m =
      ∑ i, ∑ j, v i * (q i).coeff m * (v j * (q j).coeff m) * w m := by
    intro m
    rw [hpc, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  have hkey : ∑ m ∈ S, p.coeff m * p.coeff m * w m = 0 := by
    calc ∑ m ∈ S, p.coeff m * p.coeff m * w m
        = ∑ m ∈ S, ∑ i, ∑ j, v i * (q i).coeff m * (v j * (q j).coeff m) * w m :=
          Finset.sum_congr rfl fun m _ => hexp m
      _ = ∑ i, ∑ m ∈ S, ∑ j, v i * (q i).coeff m * (v j * (q j).coeff m) * w m := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ m ∈ S, v i * (q i).coeff m * (v j * (q j).coeff m) * w m :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, v i * ∑ j, Formalism.GradedWeylDivisibility.fockQ (q i) (q j) * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [fockQ_eq_sum_coeff_mul_factorial (q i) (q j) S (hsub i), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [hw]
          ring
      _ = 0 := by simp [e1]
  have hzero : ∀ m ∈ S, p.coeff m = 0 := by
    have hnn : ∀ m ∈ S, 0 ≤ p.coeff m * p.coeff m * w m :=
      fun m _ => mul_nonneg (mul_self_nonneg _) (hwpos m).le
    intro m hm
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hkey m hm
    rcases mul_eq_zero.1 h0 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h (hwpos m).ne'
  have hp0 : p = 0 := by
    ext m
    by_cases hm : m ∈ S
    · simpa using hzero m hm
    · rw [hpc, MvPolynomial.coeff_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : m ∉ (q j).support := fun h => hm (hsub j h)
      rw [MvPolynomial.notMem_support_iff.1 hj, mul_zero]
  have hv' := (Fintype.linearIndependent_iff.1 hq) v (by rw [← hp]; exact hp0)
  exact hv0 (funext hv')
end Formalism.L2.DIV
