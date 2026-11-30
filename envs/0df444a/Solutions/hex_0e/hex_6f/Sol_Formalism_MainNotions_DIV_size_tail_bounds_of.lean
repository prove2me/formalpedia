-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_tail_bounds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:10.806695+00:00
-- url     : https://prove2.me/submissions/3ef663eb-12b7-4f52-98c9-40f54eaed722

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hS : Formalism.MainNotions.SizesAt L) (Cn Cq : ℝ)
    (hCn : P.CYL + 1 ≤ Cn) (hCq : Cq ≤ 2 * L.Ct + 5) :
    |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps ∧
    L.sc.x ^ Cq < (D.host.q : ℝ) ∧ L.sc.x ^ Cq < (D.host.d : ℝ) ∧
    Real.log D.host.q ≤ L.sc.x ^ (L.sc.eps / 4) ∧ Real.log D.host.d ≤ L.sc.x ^ (L.sc.eps / 4) ∧
    (∀ i, D.host.g i % LevelStarExponents.condE D = 1 ∧ ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g i : ℝ) ∧
      Real.log (D.host.g i) ≤ Cn * L.sc.L) := by
  obtain ⟨-, -, -, -, -, -, hQD, -⟩ := hS
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hL1 : 1 ≤ L.sc.L := by unfold Scale.L; exact Real.one_le_rpow hx1.le L.sc.eps_pos.le
  have hpow : L.sc.x ^ Cq ≤ L.sc.x ^ (2 * L.Ct + 5) := Real.rpow_le_rpow_of_exponent_le hx1.le hCq
  have hexp : L.sc.x ^ (L.sc.eps / 5 + Formalism.MainNotions.szTh L) ≤ L.sc.x ^ (L.sc.eps / 4) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1.le
    unfold Formalism.MainNotions.szTh
    linarith [L.sc.eps_pos]
  refine ⟨P.logDerivative_le_power, lt_of_le_of_lt hpow P.qd_pow.1, lt_of_le_of_lt hpow P.qd_pow.2,
    hQD.2.2.1.trans hexp, hQD.2.2.2.2.1.trans hexp, fun i => ?_⟩
  obtain ⟨Y, hY1, -, hY3, hY4⟩ := P.g_Y
  have hk0 : (0 : ℝ) < D.R.k := by
    have : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hb0 : 0 < L.sc.b := by unfold Scale.b; exact Real.exp_pos _
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY1
  have hg0 : (0 : ℝ) < D.host.g i := lt_of_lt_of_le hY0 (hY4 i).1
  refine ⟨P.g_mod i, hY1.trans (hY4 i).1, ?_⟩
  have h1 := Real.log_le_log hg0 (hY4 i).2
  rw [Real.log_mul (by norm_num) hY0.ne'] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 : (P.CYL + 1) * L.sc.L ≤ Cn * L.sc.L := mul_le_mul_of_nonneg_right hCn (by linarith)
  nlinarith
end Formalism.MainNotions.DIV
