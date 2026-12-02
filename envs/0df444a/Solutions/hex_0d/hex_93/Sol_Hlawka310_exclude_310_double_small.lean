-- Prove2me | solution 1 for Hlawka310.exclude_310_double_small
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:50:57.342811+00:00
-- url     : https://prove2.me/submissions/575cfb4e-7b38-4128-9f40-a41afd3a2e53

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Theorems.hex_0a.hex_1d.Thm_Hlawka310_small_collision_bundle_318_319_320_321_322
import Theorems.hex_a4.hex_cd.Thm_Hlawka310_small_collision_bundle_221_237_278_75_240
import Theorems.hex_f2.hex_a3.Thm_Hlawka310_small_collision_bundle_220_216_242_244_276_49
import Theorems.hex_6e.hex_b9.Thm_Hlawka310_small_collision_bundle_285_24_111_210_261_304_223_112
import Theorems.hex_9d.hex_f6.Thm_Hlawka310_small_collision_bundle_258_283_81_118_136_234_96_145_201_70
import Theorems.hex_2e.hex_27.Thm_Hlawka310_small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113
import Theorems.hex_2f.hex_a7.Thm_Hlawka310_small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101
import Theorems.hex_2a.hex_ef.Thm_Hlawka310_small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74
import Theorems.hex_27.hex_4b.Thm_Hlawka310_small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91
import Theorems.hex_2a.hex_02.Thm_Hlawka310_small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123
import Theorems.hex_b2.hex_d4.Thm_Hlawka310_small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156
import Theorems.hex_a4.hex_a2.Thm_Hlawka310_small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185
import Theorems.hex_46.hex_f5.Thm_Hlawka310_small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269
import Theorems.hex_b7.hex_7c.Thm_Hlawka310_small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291
import Theorems.hex_af.hex_47.Thm_Hlawka310_small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309
import Theorems.hex_19.hex_4a.Thm_Hlawka310_small_collision_bundle_310_311_312_313_314_316_317

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


















end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)





end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4





theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.MiddlePrimal
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal


private theorem publicDoubleSmallRoot : ∀ p K : ℝ, (31/10:ℝ)≤p → p≤16/5 →
    ∀ i : Fin 409, i∈([15, 16, 24, 49, 53, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 104, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 134, 135, 136, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 201, 202, 210, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 226, 229, 230, 233, 234, 237, 238, 240, 242, 244, 245, 246, 247, 249, 250, 252, 253, 254, 255, 256, 258, 260, 261, 262, 263, 264, 265, 266, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322] : List (Fin 409)) →
      ∀ X : HlawkaSchatten.DiagonalCutoff4.Matrix3,
        HlawkaSchatten.DiagonalCutoff4.OrderedChart p (HlawkaSchatten.MiddlePrimal.frame310K p) (3*HlawkaSchatten.MiddlePrimal.frame310Q p) (877/1250) X
          (HlawkaSchatten.MiddlePrimal.representativePattern i).1 (HlawkaSchatten.MiddlePrimal.representativePattern i).2 →
        HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X<0 → HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K → False := by
  intro p K hpL hpU i hi X chart failure cut
  have fixed := orderedChart_at_frame310_of_constants (a := 31/10)
    (k := (((112769/100000:ℚ):ℝ))) (A := (((1204569/500000:ℚ):ℝ))) le_rfl hpL
    (by norm_num [frame310K, affineFrameK]) (by norm_num [frame310Q, affineScalarQ]) chart
  rw [show (877/1250:ℝ) = (((877/1250:ℚ):ℝ)) by norm_num] at fixed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have shape : representativePattern 15 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 16 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 24 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 49 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_220_216_242_244_276_49.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 53 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 69 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 70 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 72 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 74 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 75 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_221_237_278_75_240.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 76 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 77 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 78 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 80 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 81 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 82 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 91 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 92 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 93 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 94 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 96 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 97 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 99 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 100 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 101 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 102 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 104 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 111 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 112 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 113 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 115 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 116 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 117 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 118 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 119 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 120 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 121 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 123 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 124 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 125 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 134 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 135 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 136 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 138 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 139 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 140 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 141 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 142 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 143 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 144 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 145 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 146 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 147 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 155 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 156 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_124_125_134_135_138_139_140_141_143_144_146_147_155_156.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 157 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 158 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 159 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 160 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 161 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 162 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 163 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 164 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 165 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 166 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 167 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 168 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 169 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 170 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 179 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 180 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 181 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 182 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 183 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 184 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 185 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_158_159_161_162_165_166_169_170_179_180_181_183_184_185.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 186 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 187 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 188 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 189 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 190 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 191 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 192 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 193 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 194 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 201 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 202 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 210 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 213 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 214 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 215 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 216 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_220_216_242_244_276_49.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 217 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 218 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 220 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_220_216_242_244_276_49.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 221 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_221_237_278_75_240.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 222 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 223 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 224 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 226 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 229 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 230 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 233 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 234 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 237 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_221_237_278_75_240.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 238 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 240 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_221_237_278_75_240.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 242 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_220_216_242_244_276_49.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 244 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_220_216_242_244_276_49.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 245 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 246 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 247 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 249 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_80_82_92_102_213_214_217_218_224_245_249_76_78_91.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 250 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 252 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 253 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 254 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 255 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 256 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 258 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 260 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 261 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 262 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 263 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 264 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 265 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 266 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 269 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_187_188_189_190_191_192_193_194_262_263_264_265_266_269.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 270 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 271 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 272 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 273 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 274 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 276 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_220_216_242_244_276_49.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 277 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_202_215_252_15_16_93_97_164_238_247_277_113.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 278 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_221_237_278_75_240.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 279 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 280 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 281 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 282 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 283 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![true,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_258_283_81_118_136_234_96_145_201_70.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 284 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_72_163_229_233_77_94_104_167_168_226_230_284_53_101.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 285 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 287 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 288 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 289 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 290 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 291 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![true,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_270_271_272_273_274_279_280_281_282_287_288_289_290_291.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 292 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 293 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 294 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 295 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 296 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 297 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 298 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 299 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![true,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 300 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 301 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 302 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 303 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_115_142_222_246_250_253_254_255_256_260_297_303_69_74.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 304 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_285_24_111_210_261_304_223_112.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 305 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 306 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 307 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![true,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 308 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 309 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_292_293_294_295_296_298_299_300_301_302_305_306_308_309.2.2.2.2.2.2.2.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 310 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 311 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 312 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 313 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 314 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 315 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![true,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_99_100_307_157_160_182_186_315_116_117_119_120_121_123.2.2.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 316 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.2.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 317 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_310_311_312_313_314_316_317.2.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 318 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_318_319_320_321_322.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 319 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_318_319_320_321_322.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 320 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_318_319_320_321_322.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 321 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_318_319_320_321_322.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 322 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.small_collision_bundle_318_319_320_321_322.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed

end HlawkaSchatten.MiddlePrimal

theorem solution :
  ∀ p K : ℝ, (31/10:ℝ)≤p → p≤16/5 →
    ∀ i : Fin 409, i∈([15, 16, 24, 49, 53, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 104, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 134, 135, 136, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 201, 202, 210, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 226, 229, 230, 233, 234, 237, 238, 240, 242, 244, 245, 246, 247, 249, 250, 252, 253, 254, 255, 256, 258, 260, 261, 262, 263, 264, 265, 266, 269, 270, 271, 272, 273, 274, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322] : List (Fin 409)) →
      ∀ X : HlawkaSchatten.DiagonalCutoff4.Matrix3,
        HlawkaSchatten.DiagonalCutoff4.OrderedChart p (HlawkaSchatten.MiddlePrimal.frame310K p) (3*HlawkaSchatten.MiddlePrimal.frame310Q p) (877/1250) X
          (HlawkaSchatten.MiddlePrimal.representativePattern i).1 (HlawkaSchatten.MiddlePrimal.representativePattern i).2 →
        HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X<0 → HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K → False := HlawkaSchatten.MiddlePrimal.publicDoubleSmallRoot

#print axioms solution
