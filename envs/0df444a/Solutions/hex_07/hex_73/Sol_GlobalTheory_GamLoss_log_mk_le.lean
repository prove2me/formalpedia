-- Prove2me | solution 1 for GlobalTheory.GamLoss.log_mk_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:27:52.593522+00:00
-- url     : https://prove2.me/submissions/47acde52-265d-4334-bf42-f9ee8a79f193

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_90.hex_bb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NotLossLeOne
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGammaBound
import Theorems.hex_fb.hex_c0.Thm_GlobalTheory_GamLoss_f_le_bigN
import Theorems.hex_8b.hex_ff.Thm_GlobalTheory_GamLoss_two_le_f
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_1f.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_two_le_f
import Theorems.hex_d3.hex_a7.Thm_Formalism_L2_Th1_D_Pair_log_mul
import Theorems.hex_26.hex_76.Thm_Formalism_MainNotions_StandardLattice_finrank_host
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_StabOrder_finrank_host
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.GamLoss
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SumSize GlobalTheory.RowTest
open Formalism.DivisionValues (vw lw)
variable {D : D7}
namespace GlobalTheory.GamLoss
theorem _root_.solution (D : D7) : Real.log (mk D) ≤ 30 * D.R.f * (bigN D : ℝ) ^ 2 := by
  have hd : Module.finrank ℚ D.host.E = 2 * D.R.f := by rw [GlobalTheory.StabOrder.finrank_host]; rfl
  have hfN := f_le_bigN D
  have hf2 := two_le_f D
  have hN : 1 ≤ bigN D := by omega
  have hrk : rk D = 2 * D.R.f * bigN D := by rw [rk, hd]
  set n := 2 * rk D with hn'
  have hn : n = 4 * D.R.f * bigN D := by rw [hn', hrk]; ring
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h8 : Real.log 8 ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
  have hfac : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
      _ = n * Real.log n := by rw [Real.log_pow]
  have hfNr : (D.R.f : ℝ) ≤ bigN D := by exact_mod_cast hfN
  have hNr : (1 : ℝ) ≤ bigN D := by exact_mod_cast hN
  have hlog : Real.log n ≤ 4 * bigN D := by
    have h1 : (n : ℝ) ≤ (2 * bigN D : ℝ) ^ 2 := by
      rw [hn]; push_cast; nlinarith
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    calc Real.log n ≤ Real.log ((2 * bigN D : ℝ) ^ 2) := Real.log_le_log hpos h1
      _ = 2 * Real.log (2 * bigN D : ℝ) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * (2 * bigN D - 1) := by
          gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 4 * bigN D := by linarith
  unfold mk
  push_cast
  rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos _).ne'), Real.log_pow]
  have e1 : ((rk D : ℕ) : ℝ) = 2 * D.R.f * bigN D := by rw [hrk]; push_cast; ring
  have e2 : ((n : ℕ) : ℝ) = 4 * D.R.f * bigN D := by rw [hn]; push_cast; ring
  rw [← hn', e1]
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have t1 : 2 * D.R.f * bigN D * Real.log 8 ≤ 2 * D.R.f * bigN D * 7 :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  have t2 : (n : ℝ) * Real.log n ≤ (n : ℝ) * (4 * bigN D) := mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [e2] at t2
  have t3 : (D.R.f : ℝ) * bigN D ≤ D.R.f * (bigN D) ^ 2 := by nlinarith
  nlinarith
end GlobalTheory.GamLoss
