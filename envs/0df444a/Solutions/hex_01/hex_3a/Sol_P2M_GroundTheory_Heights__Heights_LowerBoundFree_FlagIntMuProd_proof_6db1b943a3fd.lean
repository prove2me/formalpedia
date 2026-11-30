-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_proof_6db1b943a3fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:34.685976+00:00
-- url     : https://prove2.me/submissions/3338d12e-d977-4f60-96d8-28ea6516d847

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
import Theorems.hex_10.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_muPoly_eq_sum_b1bca639cafd
import Theorems.hex_ca.hex_db.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_monomial_rhoBlock_3ea5363fa9ce
import Theorems.hex_ad.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_sum_68e7635d5de4
import Theorems.hex_df.hex_43.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_smul_7009ef8724d1
import Theorems.hex_7a.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagIntOne_muOne_eq_zero_ea3b7b52e566
import Theorems.hex_8d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_unit_e5e6b33a32fe
import Theorems.hex_bb.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open FlagIntMuProd
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagIntMuProd
theorem _root_.solution : FlagIntMuProd.Statement := by
  intro Ψ _ _ N j hj
  set k0 : Ψ → ℕ := fun _ => j * (N - j) with hk0
  have hterm : ∀ k : Ψ → ℕ,
      ((Nat.multinomial Finset.univ k : ℕ) : RootPoly Ψ N) * (∏ τ, rename (sliceEmb τ) (muOne N j) ^ k τ) *
        ∏ τ, rename (sliceEmb τ) (monomial (rhoBlockOne N j) (1 : ℚ)) =
      ((Nat.multinomial Finset.univ k : ℕ) : ℚ) •
        ∏ τ, rename (sliceEmb τ) (muOne N j ^ k τ * monomial (rhoBlockOne N j) 1) := by
    intro k
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← C_mul', map_natCast]
    simp only [map_mul, map_pow]
  rw [muPoly_eq_sum Ψ N j, monomial_rhoBlock Ψ N j, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul,
    flagInt_sum]
  simp_rw [hterm, flagInt_smul, flagInt_prod]
  have hmem : k0 ∈ Finset.piAntidiag Finset.univ (dimN Ψ N j) := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    simp [hk0, dimN, mul_assoc]
  rw [Finset.sum_eq_single_of_mem k0 hmem]
  · have hmul : ((Nat.multinomial Finset.univ k0 : ℕ) : ℚ) =
        ((dimN Ψ N j).factorial : ℚ) / ((j * (N - j)).factorial : ℚ) ^ Fintype.card Ψ := by
      rw [eq_div_iff (by positivity)]
      have h := Nat.multinomial_spec (Finset.univ : Finset Ψ) k0
      simp only [hk0, Finset.prod_const, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
      rw [show dimN Ψ N j = Fintype.card Ψ * (j * (N - j)) by unfold dimN; ring, ← h]
      push_cast
      ring
    rw [hmul, flagInt_unit, hk0, Finset.prod_const, Finset.card_univ]
  · intro k _ hk
    obtain ⟨τ, hτ⟩ : ∃ τ, k τ ≠ j * (N - j) := by
      by_contra h
      push Not at h
      exact hk (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ τ) (flagIntOne_muOne_eq_zero hj hτ), mul_zero]
end FlagIntMuProd
end GroundTheory.Heights₂.Heights.LowerBoundFree
