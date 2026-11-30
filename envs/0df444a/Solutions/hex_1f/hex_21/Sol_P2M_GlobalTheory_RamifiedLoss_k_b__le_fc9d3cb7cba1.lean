-- Prove2me | solution 1 for P2M_GlobalTheory_RamifiedLoss_k_b__le_fc9d3cb7cba1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:18:48.820063+00:00
-- url     : https://prove2.me/submissions/a85b1347-531e-469e-95bc-2ba386f45be9

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
import Theorems.hex_f0.hex_0a.Thm_GlobalTheory_HCEntries_one_le_b
import Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_HCEntries_one_le_letterBlockLength
import Theorems.hex_75.hex_71.Thm_GlobalTheory_HCEntries_one_le_n
import Theorems.hex_07.hex_2c.Thm_GlobalTheory_HCEntries_one_le_scL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.RamifiedLoss
theorem _root_.solution (h : SizeLstar L) : (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b := by
  have hk := one_le_k D
  have ht := one_le_letterBlockLength D
  have hn := one_le_n D
  have hL := one_le_scL L
  have hb := one_le_b L
  have hS := L.Sc_pos
  have he := L.etaSz_pos
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
  have hmt : (D.R.m : ℝ) ≤ D.R.t := by
    have : D.R.m ≤ D.R.t := by have := D.R.three_m_lt_t; omega
    exact_mod_cast this
  have h0 : 0 ≤ szlStar L := by unfold szlStar; positivity
  have h1 : (D.R.k : ℝ) * szlStar L ≤ L.sc.b := by
    unfold szlStar
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← mul_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have e2 : L.Sc + D.R.t + L.sc.L ≤ (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
    have e1 : (D.R.k : ℝ) * D.R.m ≤ (D.R.k : ℝ) * ((D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : 0 ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * L.sc.L ^ 2 := by positivity
    linarith
  have h2 : 0 ≤ L.sc.b / szlStar L := div_nonneg (by linarith) h0
  have h3 : L.sc.b' ≤ szlStar L := by linarith [h.1]
  exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans h1
end GlobalTheory.RamifiedLoss
