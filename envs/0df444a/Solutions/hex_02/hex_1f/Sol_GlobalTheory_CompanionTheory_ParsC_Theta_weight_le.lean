-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.Theta.weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:57.067106+00:00
-- url     : https://prove2.me/submissions/7fd36aed-5c80-499b-ac15-86c945448ba2

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeColRight
import Theorems.hex_f8.hex_12.Thm_GlobalTheory_CompanionTheory_ParsC_Theta_norm_le_col_left
import Theorems.hex_46.hex_52.Thm_GlobalTheory_CompanionTheory_ParsC_Theta_norm_le_col_right
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.Theta
namespace GlobalTheory.CompanionTheory.ParsC.Theta
theorem _root_.solution (κ : M22) (y q : V2) (N i : ℕ) :
    (1 + ‖κ‖) ^ N * (1 + ‖q‖) ^ i * (1 + ‖y‖) ^ 5 ≤ (1 + ‖((col κ y, q) : M23 × V2)‖) ^ (N + i + 5) := by
  set x : M23 × V2 := (col κ y, q)
  have h1 : ‖κ‖ ≤ ‖x‖ := (norm_le_col_left κ y).trans (norm_fst_le x)
  have h2 : ‖y‖ ≤ ‖x‖ := (norm_le_col_right κ y).trans (norm_fst_le x)
  have h3 : ‖q‖ ≤ ‖x‖ := norm_snd_le x
  rw [pow_add, pow_add]
  have a1 : (1 + ‖κ‖) ^ N ≤ (1 + ‖x‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
  have a2 : (1 + ‖q‖) ^ i ≤ (1 + ‖x‖) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) _
  have a3 : (1 + ‖y‖) ^ 5 ≤ (1 + ‖x‖) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) _
  gcongr
end GlobalTheory.CompanionTheory.ParsC.Theta
