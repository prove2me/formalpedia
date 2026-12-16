-- Prove2me | solution 2 for GlobalTheory.T.le_of_eventual_polynomial_growth
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:09:39.734589+00:00
-- url     : https://prove2.me/submissions/c6a18fbb-e4ab-430a-a6a5-e4d91cd7b331

import Mathlib
import Definitions.hex_7a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfEventualPolynomialGrowth
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteMonotoneGrowth
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfEventualPolynomialGrowthStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (d D a f : ℕ), (∀ N : ℕ, ∃ s, N ≤ s ∧ d * s ^ f ≤ D * (s + a) ^ f) → d ≤ D := by
  intro d D a f h
  have hlim : Filter.Tendsto (fun s : ℕ => (D:ℝ) * (((s:ℝ) + a) / s) ^ f) Filter.atTop (nhds ((D:ℝ) * 1 ^ f)) := by
    apply Filter.Tendsto.const_mul
    apply Filter.Tendsto.pow
    have h1 : Filter.Tendsto (fun s : ℕ => 1 + (a:ℝ) * (s:ℝ)⁻¹) Filter.atTop (nhds (1 + a * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with s hs
    have hs0 : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [add_div, div_self hs0, div_eq_mul_inv]
  simp only [one_pow, _root_.mul_one] at hlim
  have hev := hlim.eventually (gt_mem_nhds (show (D:ℝ) < D + 1 by linarith))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨s, hs, hds⟩ := h (max M 1)
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  have key := hM s (le_trans (le_max_left _ _) hs)
  have hs0 : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hspos : (0:ℝ) < (s:ℝ) ^ f := pow_pos (Nat.cast_pos.2 (by omega)) _
  have hds' : (d:ℝ) * (s:ℝ)^f ≤ D * ((s:ℝ) + a)^f := by exact_mod_cast hds
  have heq : (D:ℝ) * ((s:ℝ) + a)^f = D * (((s:ℝ)+a)/s)^f * (s:ℝ)^f := by
    rw [div_pow, _root_.mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs0)]
  have hlt : (d:ℝ) < D + 1 := by
    by_contra hc0; have hc := not_lt.1 hc0
    nlinarith [mul_le_mul_of_nonneg_right hc hspos.le, mul_lt_mul_of_pos_right key hspos]
  have : d < D + 1 := by exact_mod_cast hlt
  omega
