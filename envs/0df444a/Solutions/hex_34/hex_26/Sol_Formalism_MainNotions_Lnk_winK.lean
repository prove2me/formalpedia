-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.winK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:40.303834+00:00
-- url     : https://prove2.me/submissions/1055cc7a-9204-4e37-a977-b9c4cf77e1fa

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_7d.Thm_Formalism_MainNotions_Lnk_x_pow_four_le_k
import Theorems.hex_78.hex_ac.Thm_Formalism_MainNotions_Lnk_rpow_nat
import Theorems.hex_d1.hex_e1.Thm_Formalism_MainNotions_Lnk_four_le
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (P : ParameterChoice' D L) (sN : SizeN L) (sK : SizeK L) (h3 : 3 ≤ L.sc.x)
    (hE4 : L.sc.x ^ (9 : ℝ) ≤ Real.exp (1 * L.sc.x ^ L.sc.eps)) :
    6 * (D.R.f : ℝ) * (L.sc.x + 1) * (L.etaSz + 1) ≤ L.sc.b / L.sc.x := by
  have hx : 0 < L.sc.x := by linarith
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hf := f_le sN
  have h4 := four_le _ h3
  have hη := L.etaSz_pos
  have hb : L.sc.x ^ 9 ≤ L.sc.b := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_nat, one_mul] at hE4
    exact hE4
  have hf0 : (0 : ℝ) < D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    exact_mod_cast this
  have ht : (1 : ℝ) ≤ D.R.t := by
    have : 1 ≤ D.R.t := by
      obtain ⟨r, hr⟩ := D.R.t_odd
      omega
    exact_mod_cast this
  have hk4 : L.sc.x ^ 4 ≤ (D.R.k : ℝ) := by
    have h := x_pow_four_le_k sK
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_nat] at h
  have hk0 : (0 : ℝ) < D.R.k := lt_of_lt_of_le (by positivity) hk4
  have hk12 : L.sc.x ^ 12 ≤ (D.R.k : ℝ) ^ 3 := by
    calc L.sc.x ^ 12 = (L.sc.x ^ 4) ^ 3 := by ring
      _ ≤ (D.R.k : ℝ) ^ 3 := by gcongr
  have ht3 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 := one_le_pow₀ ht
  have hden : 0 < (D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3 := by positivity
  have hA0 := (le_div_iff₀ hden).1 P.eta_le
  have hfη0 : 0 ≤ (D.R.f : ℝ) * L.etaSz := by positivity
  have A1 : (D.R.f : ℝ) * L.etaSz * L.sc.x ^ 12 ≤ L.sc.b := by
    calc (D.R.f : ℝ) * L.etaSz * L.sc.x ^ 12 ≤ (D.R.f : ℝ) * L.etaSz * ((D.R.t : ℝ) ^ 3 * (D.R.k : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hfη0
          calc L.sc.x ^ 12 ≤ (D.R.k : ℝ) ^ 3 := hk12
            _ = 1 * (D.R.k : ℝ) ^ 3 := (one_mul _).symm
            _ ≤ (D.R.t : ℝ) ^ 3 * (D.R.k : ℝ) ^ 3 := by gcongr
      _ = L.etaSz * ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := by ring
      _ ≤ L.sc.b := hA0
  have hx2 : 9 ≤ L.sc.x ^ 2 := by nlinarith
  have A2 : 12 * L.sc.x * (L.sc.x + 1) ≤ L.sc.x ^ 12 := by
    calc 12 * L.sc.x * (L.sc.x + 1) = 3 * L.sc.x * (4 * (L.sc.x + 1)) := by ring
      _ ≤ 3 * L.sc.x * L.sc.x ^ 3 := by gcongr
      _ = 3 * L.sc.x ^ 4 := by ring
      _ ≤ L.sc.x ^ 2 * L.sc.x ^ 4 := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L.sc.x ^ 6 := by ring
      _ ≤ L.sc.x ^ 12 := pow_le_pow_right₀ hx1 (by norm_num)
  have B1 : 12 * L.sc.x * (L.sc.x + 1) * ((D.R.f : ℝ) * L.etaSz) ≤ L.sc.b := by
    calc 12 * L.sc.x * (L.sc.x + 1) * ((D.R.f : ℝ) * L.etaSz) ≤ L.sc.x ^ 12 * ((D.R.f : ℝ) * L.etaSz) :=
          mul_le_mul_of_nonneg_right A2 hfη0
      _ = (D.R.f : ℝ) * L.etaSz * L.sc.x ^ 12 := by ring
      _ ≤ L.sc.b := A1
  have B2 : 12 * L.sc.x * (L.sc.x + 1) * (D.R.f : ℝ) ≤ L.sc.b := by
    calc 12 * L.sc.x * (L.sc.x + 1) * (D.R.f : ℝ) ≤ 12 * L.sc.x * (L.sc.x + 1) * (2 * L.sc.x ^ 3) := by gcongr
      _ = 6 * L.sc.x ^ 4 * (4 * (L.sc.x + 1)) := by ring
      _ ≤ 6 * L.sc.x ^ 4 * L.sc.x ^ 3 := by gcongr
      _ = 6 * L.sc.x ^ 7 := by ring
      _ ≤ L.sc.x ^ 2 * L.sc.x ^ 7 := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L.sc.x ^ 9 := by ring
      _ ≤ L.sc.b := hb
  rw [le_div_iff₀ hx]
  have e : 6 * (D.R.f : ℝ) * (L.sc.x + 1) * (L.etaSz + 1) * L.sc.x =
      (12 * L.sc.x * (L.sc.x + 1) * ((D.R.f : ℝ) * L.etaSz) + 12 * L.sc.x * (L.sc.x + 1) * (D.R.f : ℝ)) / 2 := by
    ring
  rw [e]; linarith
end Formalism.MainNotions.Lnk
