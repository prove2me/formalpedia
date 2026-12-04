-- Prove2me | solution 1 for GlobalTheory.EX.HostExist.qd_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:25.114781+00:00
-- url     : https://prove2.me/submissions/fbd2f782-a443-4813-992e-f6dd56587df1

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_31.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsThinPrimeSetStatement
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTwoLargeNormOnePrimesStatement
import Definitions.hex_73.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimesInProgressionBoundedStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElementsStatement
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_67.hex_22.Def_Development_AutomorphicArithmetic_EvenBoxes_BoxBoundForHost
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoices
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_97.hex_06.Thm_GlobalTheory_scale_poly_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.HostExist
namespace GlobalTheory.EX.HostExist
theorem _root_.solution (eps : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) : ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (q d : ℕ),
    s.eps = eps → x0 ≤ s.x → RankVal s R → Rowq s.x s.eps R.n q d →
      (4 * R.t * R.r + 1 < q ∧ 4 * R.t * R.r + 1 < d) ∧ q ≠ 3 := by
  obtain ⟨x1, h1⟩ := GlobalTheory.EX.rank_basic_bounds eps he he'
  obtain ⟨x2, h2⟩ := GlobalTheory.scale_poly_comparison eps 814 1 he one_pos
  refine ⟨max (max x1 x2) 5, fun s R q d hs hx hR hrow => ?_⟩
  have hx5 : 5 ≤ s.x := le_of_max_le_right hx
  have hx0 : 0 < s.x := by linarith
  obtain ⟨-, -, hr, -, -, -, -, -, -, -, -, -, -, ht, -⟩ :=
    h1 s R hs (le_of_max_le_left (le_of_max_le_left hx)) hR
  have h814 := (h2 s hs (le_of_max_le_right (le_of_max_le_left hx))).1
  have hX1 : s.x ^ (814 : ℝ) ≤ GlobalTheoryTheory.X1 s.x s.eps := by
    refine h814.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le s.one_lt_alt.le ?_))
    have := s.eps_pos; linarith
  have hlog : 1 ≤ Real.log s.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9; linarith
  have hX2 : GlobalTheoryTheory.X1 s.x s.eps ≤ GlobalTheoryTheory.X2 s.x s.eps := by
    refine Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))
  have hsq : s.x ^ (407 : ℝ) ≤ Real.sqrt (GlobalTheoryTheory.X1 s.x s.eps) := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num at hX1 ⊢
    exact hX1
  have h406 : (R.t : ℝ) * R.r ≤ s.x ^ (406 : ℝ) := by
    rw [show (406 : ℝ) = 401 + 5 by norm_num, Real.rpow_add hx0]
    gcongr
  have h1' : 1 ≤ s.x ^ (406 : ℝ) := Real.one_le_rpow s.one_lt_alt.le (by norm_num)
  have h407 : 5 * s.x ^ (406 : ℝ) ≤ s.x ^ (407 : ℝ) := by
    rw [show (407 : ℝ) = 1 + 406 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    gcongr
  have hb : ((4 * R.t * R.r + 1 : ℕ) : ℝ) ≤ Real.sqrt (GlobalTheoryTheory.X1 s.x s.eps) := by
    push_cast; linarith
  have hq := hrow.2.2.1
  have hd := (Real.sqrt_le_sqrt hX2).trans_lt hrow.2.2.2.2.2.2.1
  refine ⟨⟨by exact_mod_cast hb.trans_lt hq, by exact_mod_cast hb.trans_lt hd⟩, ?_⟩
  rintro rfl
  push_cast at hq
  linarith
end GlobalTheory.EX.HostExist
