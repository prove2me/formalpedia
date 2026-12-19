-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.one_t_scaled_interlacing
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:25:07.331891+00:00
-- url     : https://prove2.me/submissions/55f37f92-87a2-459a-8f4b-132cb7e79e5f

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_cd.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_scaled_pair_deficit
import Theorems.hex_6d.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_one_t_cross_power_deficit
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos
import Theorems.hex_fc.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_zero
import Theorems.hex_94.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_strictConvexOn_abs_rpow
import Theorems.hex_80.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_strictMono_signedPower
import Theorems.hex_92.hex_ff.Thm_HlawkaSchatten_powerGradient_eq_signedPower
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem next_ne (i : Fin 3) : projectionNext i ≠ i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem prev_ne (i : Fin 3) : projectionPrev i ≠ i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (_root_.HlawkaSchatten.powerGradient p) := by
  intro x y hxy
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower, _root_.HlawkaSchatten.powerGradient_eq_signedPower]
  exact strictMono_signedPower (sub_pos.mpr hp) hxy
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = |x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_neg_abs (p x : ℝ) (hx : x < 0) :
    _root_.HlawkaSchatten.powerGradient p x = -|x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem stationarity_sum {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) +
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit i m) +
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) =
      ∑ r, _root_.HlawkaSchatten.powerGradient p (Y.pairUnit r m) := by
  have h := Y.stationarity hp i m
  change (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) =
    _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at h
  rw [sum_cyclic (fun r => _root_.HlawkaSchatten.powerGradient p (Y.pairUnit r m)) i]
  linear_combination h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem input_order_of_pair_order {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i j m : Fin 3) (hB : Y.pairUnit j m ≤ Y.pairUnit i m) :
    Y.inputUnit i m ≤ Y.inputUnit j m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hA : 0 < 2 - sharpReciprocal p := by linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  have hi := stationarity_sum hp Y i m
  have hj := stationarity_sum hp Y j m
  have hF := (gradient_strictMono hp1).monotone hB
  apply (gradient_strictMono hp1).le_iff_le.mp
  by_contra h
  have hdiff : 0 < _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) -
      _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m) := sub_pos.mpr (lt_of_not_ge h)
  have hprod := mul_pos hA hdiff
  nlinarith only [hi, hj, hF, hprod]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem strict_pair_spread {q a b u v : ℝ} (hq : 1 < q)
    (hsum : a + b = u + v) (ha : a < u) (hb : b < u) :
    |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q := by
  have hva : v < a := by linarith
  have hvu : v < u := hva.trans ha
  have hd : 0 < u - v := sub_pos.mpr hvu
  let θ := (a - v) / (u - v)
  let η := (u - a) / (u - v)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hva) hd
  have hη : 0 < η := div_pos (sub_pos.mpr ha) hd
  have hsumθη : θ + η = 1 := by
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hsumηθ : η + θ = 1 := by linarith
  have ha' : η * v + θ * u = a := by
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hb' : θ * v + η * u = b := by
    have hbe : b = u + v - a := by linarith
    rw [hbe]
    dsimp only [θ, η]
    field_simp [hd.ne']
    ring
  have hca := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
    (ne_of_lt hvu) hη hθ hsumηθ
  have hcb := (strictConvexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
    (ne_of_lt hvu) hθ hη hsumθη
  simp only [smul_eq_mul, ha', hb'] at hca hcb
  have he : (η * |v| ^ q + θ * |u| ^ q) +
      (θ * |v| ^ q + η * |u| ^ q) = |u| ^ q + |v| ^ q := by
    calc
      _ = (θ + η) * (|u| ^ q + |v| ^ q) := by ring
      _ = _ := by rw [hsumθη, one_mul]
  exact he ▸ add_lt_add hca hcb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem abs_gradient {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p x| = |x| ^ (p - 1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [gradient_neg_abs p x hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  · subst x
    simp only [powerGradient_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [gradient_pos_abs p x hx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem conjugate_product {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1)) = p := by
  field_simp [(sub_pos.mpr hp).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_dual_power {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p x| ^ (p / (p - 1)) = |x| ^ p := by
  rw [abs_gradient hp, ← Real.rpow_mul (abs_nonneg x), conjugate_product hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem power_deficit_between {q a b u v : ℝ} (hq : 1 < q)
    (hsum : a + b = u + v) (hpow : |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q) :
    min u v < a ∧ a < max u v := by
  have ordered {u v : ℝ} (huv : u ≤ v) (hsum : a + b = u + v)
      (hpow : |a| ^ q + |b| ^ q < |u| ^ q + |v| ^ q) : u < a ∧ a < v := by
    constructor
    · by_contra h
      have hau : a ≤ u := le_of_not_gt h
      rcases eq_or_lt_of_le hau with he | he
      · subst a
        have hb : b = v := by linarith only [hsum]
        rw [hb] at hpow
        exact (lt_irrefl _) hpow
      · have hbu : u < b := by linarith only [hsum, he, huv]
        have hbv : v < b := by linarith only [hsum, he]
        have hs : u + v = b + a := by linarith only [hsum]
        have hc := strict_pair_spread hq hs hbu hbv
        nlinarith only [hc, hpow]
    · by_contra h
      have hva : v ≤ a := le_of_not_gt h
      rcases eq_or_lt_of_le hva with he | he
      · subst a
        have hb : b = u := by linarith only [hsum]
        rw [hb] at hpow
        nlinarith only [hpow]
      · have hua : u < a := huv.trans_lt he
        have hc := strict_pair_spread hq hsum.symm hua he
        nlinarith only [hc, hpow]
  rcases le_total u v with huv | hvu
  · simpa only [min_eq_left huv, max_eq_right huv] using ordered huv hsum hpow
  · have hs : a + b = v + u := by linarith only [hsum]
    have hh : |a| ^ q + |b| ^ q < |v| ^ q + |u| ^ q := by linarith only [hpow]
    simpa only [min_eq_right hvu, max_eq_left hvu] using ordered hvu hs hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The two negative columns force the original strict interlacing on the actual positive column. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m : Fin 3, m ≠ k → Y.IsDColumn m m) :
    ∀ j : Fin 3, j ≠ k →
      (2 - sharpReciprocal p) ^ (1 / (p - 1)) * Y.inputUnit k k < Y.pairUnit j k ∧
        Y.pairUnit j k < sharpReciprocal p ^ (1 / (p - 1)) * stationarityTotal Y.inputs k := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent.trans hp]
  have hs : 0 < p - 1 := sub_pos.mpr hp1
  let l := sharpReciprocal p
  let A := 2 - l
  let alpha := A ^ (1 / (p - 1))
  let eta := l ^ (1 / (p - 1))
  let u := alpha * Y.inputUnit k k
  let v := eta * stationarityTotal Y.inputs k
  let q := p / (p - 1)
  have hl0 : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have halpha : 0 < alpha := Real.rpow_pos_of_pos hA _
  have heta : 0 < eta := Real.rpow_pos_of_pos hl0 _
  have hU : 0 < Y.inputUnit k k := div_pos (hT.1 k) (Y.input_pos k)
  have hrootA : alpha ^ (p - 1) = A := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hrootl : eta ^ (p - 1) = l := by
    dsimp only [eta]
    rw [← Real.rpow_mul hl0.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hpowerA : alpha ^ p = A ^ q := by
    dsimp only [alpha]
    rw [← Real.rpow_mul hA.le]
    congr 1
    dsimp only [q]
    ring
  have hpowerl : eta ^ p = l ^ q := by
    dsimp only [eta]
    rw [← Real.rpow_mul hl0.le]
    congr 1
    dsimp only [q]
    ring
  have hgradU : _root_.HlawkaSchatten.powerGradient p u = A * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit k k) := by
    dsimp only [u]
    rw [powerGradient_mul_of_pos p _ halpha, hrootA]
  have hgradV : _root_.HlawkaSchatten.powerGradient p v = l * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs k) := by
    dsimp only [v]
    rw [powerGradient_mul_of_pos p _ heta, hrootl]
  have hq : 1 < q := (lt_div_iff₀ hs).mpr (by linarith)
  have hsum : _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) k) +
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) k) = _root_.HlawkaSchatten.powerGradient p u + _root_.HlawkaSchatten.powerGradient p v := by
    rw [hgradU, hgradV]
    have hh := Y.stationarity hp k k
    change A * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit k k) =
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) k) +
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) k) -
        l * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs k) at hh
    linarith only [hh]
  have huq : |_root_.HlawkaSchatten.powerGradient p u| ^ q = A ^ q * |Y.inputUnit k k| ^ p := by
    rw [gradient_dual_power hp1]
    dsimp only [u]
    rw [abs_mul, abs_of_pos halpha, Real.mul_rpow halpha.le (abs_nonneg _), hpowerA]
  have hvq : |_root_.HlawkaSchatten.powerGradient p v| ^ q = l ^ q * |stationarityTotal Y.inputs k| ^ p := by
    rw [gradient_dual_power hp1]
    dsimp only [v]
    rw [abs_mul, abs_of_pos heta, Real.mul_rpow heta.le (abs_nonneg _), hpowerl]
  have hpower : |_root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) k)| ^ q +
        |_root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) k)| ^ q <
      |_root_.HlawkaSchatten.powerGradient p u| ^ q + |_root_.HlawkaSchatten.powerGradient p v| ^ q := by
    rw [huq, hvq, gradient_dual_power hp1, gradient_dual_power hp1]
    have hh := Y.one_t_cross_power_deficit hp k hw hT hD
    simpa only [A, l, q, add_comm] using hh
  have hboundN := power_deficit_between hq hsum hpower
  have hsumP : _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) k) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) k) = _root_.HlawkaSchatten.powerGradient p u + _root_.HlawkaSchatten.powerGradient p v := by
    rw [add_comm]
    exact hsum
  have hpowerP : |_root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) k)| ^ q +
        |_root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) k)| ^ q <
      |_root_.HlawkaSchatten.powerGradient p u| ^ q + |_root_.HlawkaSchatten.powerGradient p v| ^ q := by rw [add_comm]; exact hpower
  have hboundP := power_deficit_between hq hsumP hpowerP
  have hmin (j : Fin 3) : Y.inputUnit k k ≤ Y.inputUnit j k :=
    input_order_of_pair_order hp Y k j k (hT.2 j)
  have hmean : (∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) * Y.inputUnit k k ≤ stationarityTotal Y.inputs k := by
    calc
      _ = ∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) * Y.inputUnit k k := by rw [Finset.sum_mul]
      _ ≤ ∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) * Y.inputUnit j k :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmin j) (Y.input_pos j).le
      _ = _ := by simp only [unit_product, stationarityTotal, Finset.sum_apply]
  have hn := Y.d_column_scaled_pair_deficit hp (projectionNext k) (projectionNext k)
    (hw _) (hD _ (next_ne k))
  have ht := Y.d_column_scaled_pair_deficit hp (projectionPrev k) (projectionPrev k)
    (hw _) (hD _ (prev_ne k))
  have hlength : alpha * (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k)) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k))) <
      (∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs k) := by
    change alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k)) < _ at hn
    change alpha * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k)) < _ at ht
    fin_cases k <;> simp [projectionNext, projectionPrev, Fin.sum_univ_three] at hn ht ⊢ <;>
      nlinarith only [hn, ht]
  have hpair (j : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs j) * Y.pairUnit j k =
      stationarityTotal Y.inputs k - Y.inputs j k := by
    unfold SharpTriple.pairUnit
    rw [mul_div_cancel₀ _ (Y.pair_pos j).ne']
    rfl
  have htotal : stationarityTotal Y.inputs k =
      Y.inputs k k + Y.inputs (projectionNext k) k + Y.inputs (projectionPrev k) k := by
    simpa only [stationarityTotal, Finset.sum_apply] using sum_cyclic (fun j => Y.inputs j k) k
  have hpairSum : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k)) *
        Y.pairUnit (projectionNext k) k + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k)) *
        Y.pairUnit (projectionPrev k) k = stationarityTotal Y.inputs k +
          _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs k) * Y.inputUnit k k := by
    rw [hpair, hpair, unit_product]
    linarith only [htotal]
  have horder : _root_.HlawkaSchatten.powerGradient p u < _root_.HlawkaSchatten.powerGradient p v := by
    by_contra h
    have hback : _root_.HlawkaSchatten.powerGradient p v ≤ _root_.HlawkaSchatten.powerGradient p u := le_of_not_gt h
    have hbn : Y.pairUnit (projectionNext k) k < u :=
      (gradient_strictMono hp1).lt_iff_lt.mp (by simpa only [max_eq_left hback] using hboundN.2)
    have hbp : Y.pairUnit (projectionPrev k) k < u :=
      (gradient_strictMono hp1).lt_iff_lt.mp (by simpa only [max_eq_left hback] using hboundP.2)
    have hn' := mul_lt_mul_of_pos_left hbn (Y.pair_pos (projectionNext k))
    have hp' := mul_lt_mul_of_pos_left hbp (Y.pair_pos (projectionPrev k))
    have hfirst : stationarityTotal Y.inputs k + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs k) * Y.inputUnit k k <
        (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext k)) +
          _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev k))) * u := by
      nlinarith only [hpairSum, hn', hp']
    have hlast := mul_lt_mul_of_pos_right hlength hU
    dsimp only [u] at hfirst
    nlinarith only [hfirst, hlast, hmean]
  have hbn : u < Y.pairUnit (projectionNext k) k ∧ Y.pairUnit (projectionNext k) k < v := by
    constructor
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [min_eq_left horder.le] using hboundN.1
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [max_eq_right horder.le] using hboundN.2
  have hbp : u < Y.pairUnit (projectionPrev k) k ∧ Y.pairUnit (projectionPrev k) k < v := by
    constructor
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [min_eq_left horder.le] using hboundP.1
    · apply (gradient_strictMono hp1).lt_iff_lt.mp
      simpa only [max_eq_right horder.le] using hboundP.2
  intro j hj
  have hidx : j = projectionNext k ∨ j = projectionPrev k := by
    fin_cases k <;> fin_cases j <;> simp_all [projectionNext, projectionPrev]
  rcases hidx with rfl | rfl
  · exact hbn
  · exact hbp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
