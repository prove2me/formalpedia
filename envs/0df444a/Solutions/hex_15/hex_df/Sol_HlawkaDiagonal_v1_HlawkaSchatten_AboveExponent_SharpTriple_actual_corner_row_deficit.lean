-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.actual_corner_row_deficit
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:06:22.253192+00:00
-- url     : https://prove2.me/submissions/546e5312-fc32-4f64-9bcc-94488cda0b7c

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_55.hex_13.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualShortCorner
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_31.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_short_corner_bootstrap
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_fa.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_lengths
import Theorems.hex_51.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_head_power_domains
import Theorems.hex_af.hex_9a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_row_at_heads
import Theorems.hex_4d.hex_09.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_one_add_input_lt_complementary_pairs
import Theorems.hex_9c.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_other_head_power
import Theorems.hex_96.hex_e4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_mixed_other_diagonal
import Theorems.hex_86.hex_bc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_mixed_power_domains
import Theorems.hex_7c.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_joint_power
import Theorems.hex_1b.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_unit_row_deficit
import Theorems.hex_d9.hex_a1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_negative_corner_unit_row_deficit
import Theorems.hex_ed.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rpow_overlap_le
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
private theorem four_power_sum {q A B C D : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    A ^ q + B ^ q + C ^ q + D ^ q ≤ (A + B + C + D) ^ q := by
  have hq0 := zero_lt_one.trans_le hq
  have h1 := rpow_overlap_le (h := 0) hq le_rfl hA hB
  have h2 := rpow_overlap_le (h := 0) hq le_rfl (add_nonneg hA hB) hC
  have h3 := rpow_overlap_le (h := 0) hq le_rfl (add_nonneg (add_nonneg hA hB) hC) hD
  simp only [Real.zero_rpow hq0.ne', sub_zero] at h1 h2 h3
  linarith only [h1, h2, h3]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Both actual short unit rows retain the original signed error and common head factor. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isLongT isT : Bool)
    (hw : ∀ i : Fin 3, 0 < stationarityTotal Y.inputs i)
    (hkind0 : if isLongT then Y.IsTColumn 0 0 else Y.IsDColumn 0 0)
    (hhead0 : isLongT = true → stationarityTotal Y.inputs 0 < Y.pairUnit 0 0)
    (hD : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hR : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ)) :
    let E := Y.shortCornerSize isT ^ p
    2 - Y.columnAbsRatio 0 0 1 ^ p - Y.columnAbsRatio 0 0 2 ^ p ≤ E / (1 - E) := by
  let s := p - 1
  let Q := Y.shortCornerSize isT
  let E := Q ^ p
  let y := Y.columnAbsRatio 0 0 1
  let l := Y.columnAbsRatio 0 0 2
  let X := Y.columnAbsRatio 1 1 1
  let Z := Y.columnAbsRatio 1 1 2
  let z := Y.columnAbsRatio 2 2 1
  let h := Y.columnAbsRatio 2 2 2
  let d0 := Y.pairUnit 0 0 ^ p
  let d1 := Y.pairUnit 1 1 ^ p
  let d2 := Y.pairUnit 2 2 ^ p
  have hs : 0 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have h0 := Y.column_head_domains hp 0 0 isLongT (hw 0) hkind0 hhead0
  have h1 := Y.column_head_domains hp 1 1 false (hw 1) hD (by simp)
  have h2 := Y.column_head_domains hp 2 2 isT (hw 2) hkind hhead
  have hd : ∀ i : Fin 3, 0 < Y.pairUnit i i := by
    intro i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
  have hd0 := Y.head_power_domains hp0 0 (hd 0)
  have hd1 := Y.head_power_domains hp0 1 (hd 1)
  have hd2 := Y.head_power_domains hp0 2 (hd 2)
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := h0.2.2.1 1
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := h0.2.2.1 2
  have hX : 0 ≤ X := (h1.2.2.1 1).1
  have hZ : 0 ≤ Z := (h1.2.2.1 2).1
  have hz : 0 ≤ z := (h2.2.2.1 1).1
  have hh : 0 ≤ h := (h2.2.2.1 2).1
  have hrow1 : y ^ p * d0 + X ^ p * d1 + z ^ p * d2 = 1 := by
    simpa only [Fin.sum_univ_three] using Y.input_row_at_heads hp0 hd 1
  have hrow2 : l ^ p * d0 + Z ^ p * d1 + h ^ p * d2 = 1 := by
    simpa only [Fin.sum_univ_three] using Y.input_row_at_heads hp0 hd 2
  obtain ⟨ha, hQ, hQhalf, hlen, hang, hu, hER⟩ :=
    Y.actual_short_corner_bootstrap hp hp3 isT (hw 1) (hw 2) hD hkind hhead hR
  have hE : 0 ≤ E := Real.rpow_nonneg hQ p
  have hE1 : E < 1 := by
    change Q ^ p < _
    linarith only [hER, hR]
  have hyP : y ^ p ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg hy.1 p,
    by simpa only [Real.one_rpow] using Real.rpow_le_rpow hy.1 hy.2 hp0.le⟩
  have hlP : l ^ p ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg hl.1 p,
    by simpa only [Real.one_rpow] using Real.rpow_le_rpow hl.1 hl.2 hp0.le⟩
  let B := X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s
  have hT : isT = true → h ≤ Z ∧ h ≤ z := by
    intro ht
    have hw2 := (h2.2.2.2 ht).1
    have hhz := (h2.2.2.2 ht).2 1
    have hlen1 := Y.column_head_lengths hp 1 1 false (hw 1) hD (by simp)
    have hlen2 := Y.column_head_lengths hp 2 2 isT (hw 2) hkind hhead
    have hpair := (Y.one_add_input_lt_complementary_pairs hp 0).le
    change 1 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) +
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) at hpair
    have hp1 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) =
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) * Y.columnAbsRatio 1 1 0 + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * Z := by
      have hh := hlen1.2
      change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * Z +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) * Y.columnAbsRatio 1 1 0 at hh
      linarith only [hh]
    have hp2 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) = Y.columnTotalRatio 2 2 -
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * h := by
      have heq := hlen2.1
      change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) = Y.columnTotalRatio 2 2 +
        (if isT then -1 else 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * h at heq
      rw [ht] at heq
      simp only [↓reduceIte, neg_one_mul] at heq
      linarith only [heq]
    rw [hp1, hp2] at hpair
    exact ⟨corner_mixed_other_diagonal (Y.input_pos 0).le (Y.input_pos 2)
      (h1.2.2.1 0).2 hw2 (by linarith only [hpair]), hhz⟩
  have hB : 0 ≤ B := by
    cases ht : isT
    · simp only [B, ht, Bool.false_eq_true, ↓reduceIte, one_mul]
      positivity
    · have hhZ := Real.rpow_le_rpow hh (hT ht).1 hs.le
      simp only [B, ht, ↓reduceIte, neg_one_mul]
      linarith only [hhZ, Real.rpow_nonneg hX s, Real.rpow_nonneg hz s]
  have hbudget : Q ^ s = B := by
    change (B ^ (1 / s)) ^ s = B
    rw [← Real.rpow_mul hB, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hsp : s + 1 = p := by dsimp only [s]; ring
  change 2 - y ^ p - l ^ p ≤ E / (1 - E)
  cases ht : isT
  · have hbudget' : Q ^ s = X ^ s + Z ^ s + z ^ s + h ^ s := by
      simpa only [B, ht, Bool.false_eq_true, ↓reduceIte, one_mul] using hbudget
    let q := p / s
    have hq : 1 ≤ q := by dsimp only [q]; apply (le_div_iff₀ hs).mpr; dsimp only [s]; linarith
    have hpow := four_power_sum hq (Real.rpow_nonneg hX s) (Real.rpow_nonneg hZ s)
      (Real.rpow_nonneg hz s) (Real.rpow_nonneg hh s)
    have he : s * q = p := by dsimp only [q]; field_simp [hs.ne']
    rw [← hbudget', ← Real.rpow_mul hX, ← Real.rpow_mul hZ, ← Real.rpow_mul hz,
      ← Real.rpow_mul hh, ← Real.rpow_mul hQ, he] at hpow
    have hdef := negative_corner_unit_row_deficit (Real.rpow_nonneg hy.1 p)
      (Real.rpow_nonneg hl.1 p) (Real.rpow_nonneg hX p) (Real.rpow_nonneg hZ p)
      (Real.rpow_nonneg hz p) (Real.rpow_nonneg hh p) hd0.2 hd1.2 hd2.2 hrow1 hrow2 hpow
    have hEdiv : E ≤ E / (1 - E) := by
      apply (le_div_iff₀ (sub_pos.mpr hE1)).mpr
      nlinarith only [sq_nonneg E]
    exact hdef.trans hEdiv
  · have hbudget' : Q ^ s = X ^ s + Z ^ s + z ^ s - h ^ s := by
      simpa only [B, ht, ↓reduceIte, neg_one_mul, sub_eq_add_neg] using hbudget
    have hpow := mixed_corner_joint_power hs hX hZ hz hh hQ (hT ht).1 (hT ht).2 hbudget'
    rw [hsp] at hpow
    have hdomains := corner_mixed_power_domains hs hX hZ hz hh hQ (hT ht).1 (hT ht).2 hbudget'
    have hhE : h ^ p ≤ E := Real.rpow_le_rpow hh hdomains.2.2.2 hp0.le
    have hhPz := Real.rpow_le_rpow hh (hT ht).2 hp0.le
    have htKind : Y.IsTColumn 2 2 := by simpa only [ht, ↓reduceIte] using hkind
    have hd0F := Y.t_column_other_head_power hp 2 htKind 0 (by decide) (hd 0)
    have hd1F := Y.t_column_other_head_power hp 2 htKind 1 (by decide) (hd 1)
    have hhIdentity : h ^ p * d2 = |Y.inputUnit 2 2| ^ p := by
      dsimp only [h, d2, SharpTriple.columnAbsRatio]
      rw [Real.div_rpow (abs_nonneg _) (hd 2).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hd 2) p).ne']
    rw [← hhIdentity] at hd0F hd1F
    exact mixed_corner_unit_row_deficit hyP hlP (Real.rpow_nonneg hX p) (Real.rpow_nonneg hZ p)
      (Real.rpow_nonneg hh p) hhPz hd2 hhE hE1 hd0F hd1F hrow1 hrow2 hpow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
