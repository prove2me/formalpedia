-- Prove2me | solution 1 for GlobalTheory.GoodMetric.pow_le_logTwo_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:19:02.629684+00:00
-- url     : https://prove2.me/submissions/f799a798-de62-4937-a94d-060788de1ebe

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_60.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundBlocksOfBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.GoodMetric
theorem _root_.solution {L : ℝ} {N N' k : ℕ} (hN' : N = 0 → N' = 0) (hL : N = 0 ∨ Real.log 2 ≤ L)
    (hk : k ≤ N') : L ^ k ≤ (Real.log 2)⁻¹ ^ N' * L ^ N' := by
  rcases hL with h0 | hL
  · have e := hN' h0
    subst e
    have : k = 0 := by omega
    subst this
    simp
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hL0 : 0 < L := lt_of_lt_of_le hl2 hL
    have h1 : 1 ≤ (Real.log 2)⁻¹ * L := by
      rw [inv_mul_eq_div, le_div_iff₀ hl2]; linarith
    have h2 : 1 ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hl2).2 hl2'.le
    rw [← mul_pow]
    calc L ^ k ≤ ((Real.log 2)⁻¹) ^ k * L ^ k :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ h2)
      _ = ((Real.log 2)⁻¹ * L) ^ k := (mul_pow _ _ _).symm
      _ ≤ ((Real.log 2)⁻¹ * L) ^ N' := pow_le_pow_right₀ h1 hk
