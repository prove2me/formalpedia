-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.sum_primes_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:43:27.047462+00:00
-- url     : https://prove2.me/submissions/8de7efe4-aabc-4c6c-8391-3bd6af16cf35

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_Mem_An_JacobiMean_jacobi_mod
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_Mem_An_JacobiMean_mod_mem_cls
import Theorems.hex_fc.hex_be.Thm_GlobalTheory_Mem_An_JacobiMean_jacobi_eq_zero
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



set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)
namespace GlobalTheory.Mem.An.JacobiMean
theorem _root_.solution (m₀ s a₀ n : ℕ) (hm : 0 < m₀) (hs : 0 < s) :
    ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀]), (jacobiSym (p : ℤ) s : ℝ) =
      ∑ b ∈ cls m₀ s a₀, (jacobiSym (b : ℤ) s : ℝ) *
        (((Icc 1 n).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s])).card : ℝ) ∧
    ∑ b ∈ cls m₀ s a₀, (((Icc 1 n).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s])).card : ℝ) ≤
      (((Icc 1 n).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀])).card : ℝ) := by
  have hM : 0 < m₀ * s := Nat.mul_pos hm hs
  set A := (Icc 1 n).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀]) with hA
  have hmap : ∀ p ∈ A.filter (fun p => Nat.Coprime p s), p % (m₀ * s) ∈ cls m₀ s a₀ := by
    intro p hp
    rw [Finset.mem_filter, hA, Finset.mem_filter] at hp
    exact mod_mem_cls hM hp.1.2.2 hp.2
  have hfib : ∀ b ∈ cls m₀ s a₀, (A.filter (fun p => Nat.Coprime p s)).filter (fun p => p % (m₀ * s) = b) =
      (Icc 1 n).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s]) := by
    intro b hb
    unfold cls at hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    ext p
    simp only [hA, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2, -⟩, -⟩, h3⟩
      exact ⟨h1, h2, h3 ▸ (Nat.mod_modEq p _).symm⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨⟨h1, h2, (h3.of_mul_right s).trans hb.2.1⟩, ?_⟩, ?_⟩
      · have := (h3.of_mul_left m₀).gcd_eq
        unfold Nat.Coprime
        rw [this]; exact hb.2.2
      · unfold Nat.ModEq at h3
        rw [h3, Nat.mod_eq_of_lt hb.1]
  constructor
  · have e : ∑ p ∈ A, (jacobiSym (p : ℤ) s : ℝ) =
        ∑ p ∈ A.filter (fun p => Nat.Coprime p s), (jacobiSym (p : ℤ) s : ℝ) := by
      rw [Finset.sum_filter (fun p => Nat.Coprime p s)]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h
      · rfl
      · rw [jacobi_eq_zero hs h]; simp
    rw [e, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← hfib b hb, mul_comm (jacobiSym (b : ℤ) s : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_filter.1 hp).2, jacobi_mod]
  · have h := Finset.card_eq_sum_card_fiberwise (f := fun p => p % (m₀ * s)) hmap
    rw [Finset.sum_congr rfl (fun b hb => congrArg Finset.card (hfib b hb))] at h
    rw [← Nat.cast_sum, ← h]
    exact_mod_cast Finset.card_filter_le _ _
end GlobalTheory.Mem.An.JacobiMean
