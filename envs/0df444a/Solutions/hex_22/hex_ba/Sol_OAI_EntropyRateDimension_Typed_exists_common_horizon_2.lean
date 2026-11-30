-- Prove2me | solution 2 for OAI.EntropyRateDimension.Typed.exists_common_horizon
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T12:12:14.163997+00:00
-- url     : https://prove2.me/submissions/6dd42fdd-bcb6-4c4a-bde7-6c2c0f2a89c4

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/BandSelection.lean:L80-L99
-- (upload_full_project.md Phase 4): solution for node OAI.EntropyRateDimension.Typed.exists_common_horizon. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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
import Definitions.hex_64.hex_a6.Def_OAI_MeasureTheory_SelfSimilar_Bernoulli
import Definitions.hex_0c.hex_5d.Def_OAI_MeasureTheory_SelfSimilar_Coding
import Definitions.hex_aa.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_InvariantLaw
import Definitions.hex_db.hex_23.Def_OAI_MeasureTheory_SelfSimilar_BallRatios
import Definitions.hex_ff.hex_ac.Def_OAI_MeasureTheory_SelfSimilar_BallIntegrability
import Definitions.hex_f3.hex_76.Def_OAI_MeasureTheory_SelfSimilar_CodingIntegrals
import Definitions.hex_97.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_ErgodicAverages
import Definitions.hex_75.hex_03.Def_OAI_MeasureTheory_SelfSimilar_TriangularAverages
import Definitions.hex_10.hex_35.Def_OAI_MeasureTheory_SelfSimilar_BallLimits
import Definitions.hex_54.hex_cc.Def_OAI_MeasureTheory_SelfSimilar_RadiusGrowth
import Definitions.hex_3c.hex_05.Def_OAI_MeasureTheory_SelfSimilar_RadialLimit
import Definitions.hex_e1.hex_4e.Def_OAI_MeasureTheory_SelfSimilar_ExactDimension
import Definitions.hex_45.hex_d0.Def_OAI_MeasureTheory_SelfSimilar_UpperBound
import Definitions.hex_99.hex_ea.Def_OAI_MeasureTheory_SelfSimilar_Conditioning
import Definitions.hex_5e.hex_b7.Def_OAI_MeasureTheory_SelfSimilar_PairGain
import Definitions.hex_e6.hex_71.Def_OAI_MeasureTheory_SelfSimilar_TypedLaw
import Definitions.hex_f7.hex_58.Def_OAI_MeasureTheory_SelfSimilar_TailConvolution
import Definitions.hex_54.hex_e2.Def_OAI_MeasureTheory_SelfSimilar_FiniteVariance
import Definitions.hex_3d.hex_98.Def_OAI_MeasureTheory_SelfSimilar_SuffixLaw
import Definitions.hex_b3.hex_3a.Def_OAI_MeasureTheory_SelfSimilar_WordAverage
import Definitions.hex_b2.hex_57.Def_OAI_MeasureTheory_SelfSimilar_BlockWords
import Definitions.hex_bd.hex_28.Def_OAI_MeasureTheory_SelfSimilar_EntropyBudget
import Definitions.hex_8a.hex_31.Def_OAI_MeasureTheory_SelfSimilar_RetainedLoss
import Definitions.hex_47.hex_c4.Def_OAI_MeasureTheory_SelfSimilar_PairBands
import Definitions.hex_be.hex_e4.Def_OAI_MeasureTheory_SelfSimilar_WindowCount
import Definitions.hex_b2.hex_35.Def_OAI_MeasureTheory_SelfSimilar_WindowGain

-- ---- from OAI.MeasureTheory.SelfSimilar.BandSelection ----
namespace OAI

universe uα uβ

namespace EntropyRateDimension.Typed
open scoped BigOperators

variable {α : Type uα} {β : Type uβ} [Fintype α] [DecidableEq β]

theorem exists_common_horizon {q : ℕ} (n : Fin q → ℕ) (hn : ∀ i, 0 < n i) (B : Fin q → ℤ) :
    ∃ H : ℕ, 0 < H ∧ (∀ i, n i ∣ H) ∧ (∀ i, B i ≤ (H : ℤ)) := by
  classical
  let P := ∏ i, n i
  let R := 1+∑ i, (B i).toNat
  have hP : 0 < P := Finset.prod_pos (fun i _ => hn i)
  have hR : 0 < R := by dsimp [R]; omega
  refine ⟨R*P,Nat.mul_pos hR hP,?_,?_⟩
  · intro i
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) R
  · intro i
    have hBi : (B i).toNat ≤ ∑ i, (B i).toNat := Finset.single_le_sum (fun j _ => Nat.zero_le ((B j).toNat)) (Finset.mem_univ i)
    have hle : (B i).toNat ≤ R*P := by
      have hP1 : 1 ≤ P := hP
      have hRP : R ≤ R*P := by simpa only [mul_one] using Nat.mul_le_mul_left R hP1
      apply le_trans _ hRP
      dsimp only [R]
      omega
    have hh : ((B i).toNat : ℤ) ≤ ((R*P : ℕ) : ℤ) := by exact_mod_cast hle
    omega

end EntropyRateDimension.Typed

end OAI

-- ---- platform node ----
open OAI OAI.EntropyRateDimension OAI.EntropyRateDimension.Typed
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.EntropyRateDimension.Typed.exists_common_horizon := @_root_.OAI.EntropyRateDimension.Typed.exists_common_horizon
