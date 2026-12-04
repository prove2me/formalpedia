-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.En.thr_budget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:46:35.94042+00:00
-- url     : https://prove2.me/submissions/064b5b41-da44-4a12-a035-a6463c1687f1

import Definitions.hex_5c.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCut
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_f2.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBesselEigen
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_38.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBesselFold
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.En
theorem _root_.solution (k r N : ℕ) (A₀ : ℝ) (hk : 2 ≤ k)
    (hA : 100 * ((r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A₀)
    (m : ℕ) (hm : m ≤ (2 * r + k + 1) * (N + 1)) :
    JF.TransportedAlt k r (A₀ - 2 * ((r : ℝ) + 1) * (((2 * r + k + 1) * (N + 1) : ℕ) : ℝ)) m := by
  unfold JF.TransportedAlt
  have hR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set n : ℝ := 2 * (r : ℝ) + k + 1 with hn
  set R : ℝ := (r : ℝ) + 1 with hRdef
  have hcast : ((2 * r + k + 1 : ℕ) : ℝ) = n := by rw [hn]; push_cast; ring
  have hMc : (((2 * r + k + 1) * (N + 1) : ℕ) : ℝ) = n * ((N : ℝ) + 1) := by rw [hn]; push_cast; ring
  have hmr : (m : ℝ) ≤ n * ((N : ℝ) + 1) := by rw [← hMc]; exact_mod_cast hm
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hR1 : (1 : ℝ) ≤ R := by rw [hRdef]; linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have h4 : R ≤ R ^ 4 := by
    have : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    calc R = R * 1 := by ring
      _ ≤ R * R ^ 3 := by gcongr
      _ = R ^ 4 := by ring
  set P : ℝ := (N : ℝ) * n ^ 2 + n ^ 3 with hP
  have hP0 : 0 ≤ P := by positivity
  have hA' : 100 * R * P ≤ A₀ := le_trans (by gcongr) hA
  have hnn : n ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n by linarith) hn0
    calc n = n * 1 := by ring
      _ ≤ n * n := this
      _ = n ^ 2 := by ring
  have hn23 : 3 * n ^ 2 ≤ n ^ 3 := by
    have := mul_le_mul_of_nonneg_right hn3 (sq_nonneg n)
    calc 3 * n ^ 2 ≤ n * n ^ 2 := this
      _ = n ^ 3 := by ring
  have hn1 : 3 * n ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_right hn3 hn0
    calc 3 * n ≤ n * n := this
      _ = n ^ 2 := by ring
  have i1 : 8 * (n * (N : ℝ)) ≤ 100 * ((N : ℝ) * n ^ 2) := by
    have := mul_le_mul_of_nonneg_right hnn hN0
    nlinarith
  have i2 : 8 * n + 9 * n ^ 2 < 100 * n ^ 3 := by nlinarith
  have inner : 8 * (n * ((N : ℝ) + 1)) + 9 * n ^ 2 < 100 * P := by rw [hP]; nlinarith
  have key : R * (8 * (n * ((N : ℝ) + 1)) + 9 * n ^ 2) < R * (100 * P) := mul_lt_mul_of_pos_left inner hR0
  have hrm : 6 * (r : ℝ) * (m : ℝ) ≤ 6 * R * (n * ((N : ℝ) + 1)) := by
    have h6 : 6 * (r : ℝ) ≤ 6 * R := by rw [hRdef]; linarith
    calc 6 * (r : ℝ) * (m : ℝ) ≤ 6 * R * (m : ℝ) := by gcongr
      _ ≤ 6 * R * (n * ((N : ℝ) + 1)) := by gcongr
  rw [hcast, hMc, lt_div_iff₀ (by positivity)]
  have e1 : R * (100 * P) = 100 * R * P := by ring
  have e2 : R * (8 * (n * ((N : ℝ) + 1)) + 9 * n ^ 2) =
      2 * R * (n * ((N : ℝ) + 1)) + 6 * R * (n * ((N : ℝ) + 1)) + n ^ 2 * (9 * R) := by ring
  rw [e1, e2] at key
  linarith
end Formalism.FourierDecayAlt.P.CutMP.En
