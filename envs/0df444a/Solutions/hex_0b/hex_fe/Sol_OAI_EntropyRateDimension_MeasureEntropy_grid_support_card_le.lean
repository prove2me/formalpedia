-- Prove2me | solution 1 for OAI.EntropyRateDimension.MeasureEntropy.grid_support_card_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T06:00:33.465007+00:00
-- url     : https://prove2.me/submissions/bd9c97e9-7344-45c9-9679-ae8bffa805c9

import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling
import Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement
import Definitions.hex_1d.hex_7e.Def_OAI_MeasureTheory_SelfSimilar_SumsetBound
import Definitions.hex_22.hex_e4.Def_OAI_MeasureTheory_SelfSimilar_WordTypes
import Definitions.hex_e7.hex_82.Def_OAI_MeasureTheory_SelfSimilar_DigitSumset

open OAI OAI.EntropyRateDimension OAI.EntropyRateDimension.MeasureEntropy
universe uι uα uβ
open scoped BigOperators ENNReal
open MeasureTheory


theorem solution {B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hs1 : s ≤ 1) :
    ((Finset.Icc ⌊-B/s⌋ ⌊B/s+1⌋).card : ℝ) ≤ (2*B+3)/s := by
  rw [Int.card_Icc]
  have hfl1 : (⌊B/s+1⌋ : ℝ) ≤ B/s+1 := Int.floor_le _
  have hfl2 : -B/s - 1 < (⌊-B/s⌋ : ℝ) := by
    have := Int.lt_floor_add_one (-B/s); linarith
  have hBs : 0 ≤ B/s := div_nonneg hB hs.le
  have hle : ⌊-B/s⌋ ≤ ⌊B/s+1⌋ + 1 := by
    have : (⌊-B/s⌋ : ℝ) ≤ ⌊B/s+1⌋ + 1 := by
      have a := Int.floor_le (-B/s)
      have b := Int.lt_floor_add_one (B/s+1)
      have : -B/s = -(B/s) := by ring
      linarith
    exact_mod_cast this
  have hcast : ((⌊B/s+1⌋ + 1 - ⌊-B/s⌋).toNat : ℝ) = ((⌊B/s+1⌋ + 1 - ⌊-B/s⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hcast]
  push_cast
  have h3 : 3 ≤ 3/s := by rw [le_div_iff₀ hs]; linarith
  have : (2*B+3)/s = 2*(B/s) + 3/s := by field_simp
  rw [this]
  have e : -B/s = -(B/s) := neg_div _ _
  linarith

