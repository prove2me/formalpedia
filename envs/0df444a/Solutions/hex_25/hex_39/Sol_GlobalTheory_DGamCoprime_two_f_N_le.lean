-- Prove2me | solution 1 for GlobalTheory.DGamCoprime.two_f_N_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:23:39.019784+00:00
-- url     : https://prove2.me/submissions/a6c1eab1-bbcb-4b7c-bb3b-b754f0a58e81

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.DGamCoprime
namespace GlobalTheory.DGamCoprime
theorem _root_.solution (R : Ranks) (h : R.f * R.m ≤ R.k) : 2 * R.f * R.N R.m ≤ 4 * R.t * R.r := by
  have h1 : R.f ≤ R.k := R.f_le_k
  have h2 := R.two_le_m
  have h3 := R.rank_add_five_le
  have h4 : R.k ≤ R.r := by unfold Ranks.r; omega
  have h5 : R.k + 1 ≤ R.t := by omega
  unfold Ranks.N
  have e : 2 * R.f * (R.k + R.m * (R.t + 1)) = 2 * (R.f * R.k) + 2 * ((R.f * R.m) * (R.t + 1)) := by ring
  have a1 : R.f * R.k ≤ R.k * R.k := Nat.mul_le_mul_right _ h1
  have a2 : (R.f * R.m) * (R.t + 1) ≤ R.k * (R.t + 1) := Nat.mul_le_mul_right _ h
  have a3 : R.k * (R.k + 1) ≤ R.k * R.t := Nat.mul_le_mul_left _ h5
  have a4 : R.t * R.k ≤ R.t * R.r := Nat.mul_le_mul_left _ h4
  rw [e]
  nlinarith
end GlobalTheory.DGamCoprime
