-- Prove2me | solution 1 for GlobalTheory.SizeNum.gapOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:30:56.077887+00:00
-- url     : https://prove2.me/submissions/fd3226f4-c9eb-473a-83b9-33cf5040e788

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHyps
import Theorems.hex_59.hex_4a.Thm_GlobalTheory_SizeNum_aOf_ge
import Theorems.hex_76.hex_83.Thm_GlobalTheory_SizeNum_AG_le
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_SizeNum_AS_le
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SizeNum_pow_big

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SizeNum
namespace GlobalTheory.SizeNum
theorem _root_.solution (k r : ℕ) (n : ℝ) (hn : n = 2 * r + k + 1) (hk : 1 ≤ k) (hb : 1000 ≤ n) :
    Formalism.FourierDecayAlt.ThreeDimData.GapOK k r (n ^ 19 / 4) ∧ GapCell k r (n ^ 19 / 2) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : 2 * ((r : ℝ) + 1) ≤ n := by rw [hn]; linarith
  have hcast : ((2 * r + k + 1 : ℕ) : ℝ) = n := by rw [hn]; push_cast; ring
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := pow_big n hb
  have h19 : 0 ≤ n ^ 19 := by positivity
  have h18 : 0 ≤ n ^ 18 := by positivity
  have hn0 : 0 ≤ n := by linarith
  have ha4 := aOf_ge r n (n ^ 19 / 4) hn2 le_rfl
  have ha2 := aOf_ge r n (n ^ 19 / 2) hn2 (by linarith)
  obtain ⟨hG0, hG⟩ := AG_le k r n hn
  have hS := AS_le k r n hn
  have hrn : (r : ℝ) + 1 ≤ n := by linarith
  have h23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsum : Formalism.FourierDecayAlt.ThreeDimData.AS k r + Formalism.FourierDecayAlt.ThreeDimData.AG k r ≤ 6 * n ^ 3 := by linarith
  have hM0 : 0 ≤ Formalism.FourierDecayAlt.ThreeDimData.Mexp r := by unfold Formalism.FourierDecayAlt.ThreeDimData.Mexp; positivity
  have hM : Formalism.FourierDecayAlt.ThreeDimData.Mexp r ≤ 2 * n ^ 2 := by unfold Formalism.FourierDecayAlt.ThreeDimData.Mexp; nlinarith
  have hMS : Formalism.FourierDecayAlt.ThreeDimData.Mexp r * (Formalism.FourierDecayAlt.ThreeDimData.AS k r + Formalism.FourierDecayAlt.ThreeDimData.AG k r) ≤ 12 * n ^ 5 := by
    calc Formalism.FourierDecayAlt.ThreeDimData.Mexp r * (Formalism.FourierDecayAlt.ThreeDimData.AS k r + Formalism.FourierDecayAlt.ThreeDimData.AG k r)
        ≤ Formalism.FourierDecayAlt.ThreeDimData.Mexp r * (6 * n ^ 3) := mul_le_mul_of_nonneg_left hsum hM0
      _ ≤ 2 * n ^ 2 * (6 * n ^ 3) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 12 * n ^ 5 := by ring
  have h9 : ((r : ℝ) + 1) * n ^ 2 ≤ n ^ 5 := by
    calc ((r : ℝ) + 1) * n ^ 2 ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right hrn (by positivity)
      _ = n ^ 3 := by ring
      _ ≤ n ^ 5 := hb2
  have hC : ((r : ℝ) + 1) ^ 2 * (Formalism.FourierDecayAlt.ThreeDimData.AS k r + Formalism.FourierDecayAlt.ThreeDimData.AG k r) ≤ 6 * n ^ 5 := by
    have hr2 : ((r : ℝ) + 1) ^ 2 ≤ n ^ 2 := by gcongr
    calc ((r : ℝ) + 1) ^ 2 * (Formalism.FourierDecayAlt.ThreeDimData.AS k r + Formalism.FourierDecayAlt.ThreeDimData.AG k r)
        ≤ ((r : ℝ) + 1) ^ 2 * (6 * n ^ 3) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ n ^ 2 * (6 * n ^ 3) := mul_le_mul_of_nonneg_right hr2 (by positivity)
      _ = 6 * n ^ 5 := by ring
  constructor
  · unfold Formalism.FourierDecayAlt.ThreeDimData.GapOK
    rw [hcast]
    refine ⟨hk, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · unfold GlobalTheory.CellAmp.GapCell
    linarith
end GlobalTheory.SizeNum
