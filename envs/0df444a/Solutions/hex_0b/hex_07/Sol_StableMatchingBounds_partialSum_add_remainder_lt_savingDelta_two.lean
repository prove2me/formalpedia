-- Prove2me | solution 1 for StableMatchingBounds.partialSum_add_remainder_lt_savingDelta_two
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:30:32.903666+00:00
-- url     : https://prove2.me/submissions/34b4b0bb-835f-4e78-a6e4-d98235743ea1

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_1e.hex_d2.Def_StableMatchingBounds_Numerics_BasicSavings
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
import Theorems.hex_c9.hex_78.Thm_StableMatchingBounds_tailDeficitWeight_eq_tsum

open MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 重み付き積分を項別に計算し、可積分性と積分値の級数表示を得る。 -/
private theorem integral_mul_pow_tailDeficitWeight_aux (d r : ℕ) (hd : 0 < d) :
    let coefficient (i : ℕ) :=
      2 * Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) /
        (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
    Summable coefficient ∧
      IntegrableOn (fun x : ℝ => x * (1 - x) ^ r * tailDeficitWeight x d) (Set.Icc 0 1) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ r * tailDeficitWeight x d) =
        ∑' i, coefficient i := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let logRatio (i : ℕ) := Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i))
  let term (i : ℕ) (x : ℝ) := x ^ 2 * (1 - x) ^ (r + i) * logRatio i
  let coefficient (i : ℕ) := 2 * logRatio i /
    (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
  let f (x : ℝ) := x * (1 - x) ^ r * tailDeficitWeight x d
  change Summable coefficient ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = ∑' i, coefficient i
  have hLog (i : ℕ) : 0 ≤ logRatio i ∧ logRatio i ≤ Real.log 2 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hj : 0 < (d : ℝ) + i := by linarith
    have hLower : 1 ≤ ((d : ℝ) + i + 1) / ((d : ℝ) + i) :=
      (le_div_iff₀ hj).mpr (by linarith)
    exact ⟨Real.log_nonneg hLower,
      Real.log_le_log (zero_lt_one.trans_le hLower) ((div_le_iff₀ hj).mpr (by linarith))⟩
  have hCoefficientNonneg (i : ℕ) : 0 ≤ coefficient i :=
    div_nonneg (mul_nonneg (by norm_num) (hLog i).1) (by positivity)
  have hCoefficient : Summable coefficient := by
    have hPower := Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    have hMajor : Summable (fun i : ℕ => (2 * Real.log 2) * ((i + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (2 * Real.log 2)
    apply hMajor.of_nonneg_of_le hCoefficientNonneg
    intro i
    rw [← div_eq_mul_inv]
    dsimp only [coefficient]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLog i).2 (by norm_num))
      (by positivity)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [pow_two]
    calc
      (i + 1 : ℝ) * (i + 1) ≤ ((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (i : ℕ) : Continuous (term i) := by
    unfold term
    fun_prop
  have hIntegrableTerm (i : ℕ) : Integrable (term i) μ :=
    (hContinuous i).integrableOn_Icc
  have hTermNonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) : 0 ≤ term i x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) (hLog i).1
  have hSummableTerm {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      Summable (fun i => term i x) := by
    have hq : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hq' : 1 - x < 1 := by linarith [hx.1]
    have hGeo := summable_geometric_of_lt_one hq hq'
    apply (hGeo.mul_left (x ^ 2 * (1 - x) ^ r * Real.log 2)).of_nonneg_of_le
      (hTermNonneg hx)
    intro i
    dsimp only [term]
    rw [pow_add]
    calc
      _ ≤ x ^ 2 * ((1 - x) ^ r * (1 - x) ^ i) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (hLog i).2
          (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _)))
      _ = _ := by ring
  have hExpansion {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      f x = ∑' i, term i x := by
    dsimp only [f]
    rw [tailDeficitWeight_eq_tsum hx hd, ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [term, logRatio, pow_add, add_comm (i : ℝ) (d : ℝ)]
    ring
  have hNonneg : 0 ≤ᵐ[μ] f :=
    hInside.mono fun x hx => by rw [hExpansion hx]; exact tsum_nonneg (hTermNonneg hx)
  have hOfReal : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ]
      (fun x => ∑' i, ENNReal.ofReal (term i x)) := by
    filter_upwards [hInside] with x hx
    rw [hExpansion hx, ENNReal.ofReal_tsum_of_nonneg (hTermNonneg hx) (hSummableTerm hx)]
  have hMeasTerm (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (term i x)) μ :=
    (hContinuous i).measurable.ennreal_ofReal.aemeasurable
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (AEMeasurable.ennreal_tsum hMeasTerm).congr hOfReal.symm
  have hMeas : AEStronglyMeasurable f μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (i : ℕ) : (∫ x, term i x ∂μ) = coefficient i := by
    simp only [term, coefficient]
    rw [integral_mul_const]
    change (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ (r + i)) * logRatio i = _
    rw [integral_geometric_weight, Nat.cast_add]
    ring
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∑' i, coefficient i) := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum hMeasTerm]
    have hCast (i : ℕ) : (∫⁻ x, ENNReal.ofReal (term i x) ∂μ) =
        ENNReal.ofReal (coefficient i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hIntegrableTerm i)
        (hInside.mono fun _ hx => hTermNonneg hx i), hTermIntegral]
    simp_rw [hCast]
    exact (ENNReal.ofReal_tsum_of_nonneg hCoefficientNonneg hCoefficient).symm
  refine ⟨hCoefficient, ⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg hCoefficientNonneg)

/-- 正の深さにおける基準節約量の級数は収束する。 -/
private theorem summable_savingDelta_terms (d : ℕ) (hd : 0 < d) :
    Summable (fun i : ℕ =>
      let j : ℝ := (d : ℝ) + (i : ℝ)
      2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))) :=
  (integral_mul_pow_tailDeficitWeight_aux d d hd).1

end StableMatchingBounds

open Filter Topology Asymptotics

open scoped BigOperators

namespace StableMatchingBounds

/-- 付録Bの残差下界に現れる有理式を、望遠和として足し上げる。 -/
private theorem hasSum_savingDeltaTwo_remainder (N : ℕ) :
    HasSum (fun i : ℕ =>
      let j : ℝ := (N : ℝ) + (i : ℝ) + 1
      2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)))
      (2 / (3 * (N + 2 : ℝ) * (N + 3 : ℝ) * (N + 4 : ℝ))) := by
  let remainder (i : ℕ) :=
    2 / (3 * ((N : ℝ) + (i : ℝ) + 2) * ((N : ℝ) + (i : ℝ) + 3) *
      ((N : ℝ) + (i : ℝ) + 4))
  have hDiff (i : ℕ) :
      remainder i - remainder (i + 1) =
        let j : ℝ := (N : ℝ) + (i : ℝ) + 1
        2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)) := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
  have hInv (c : ℝ) : Tendsto (fun i : ℕ => ((i : ℝ) + c)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hTendsto : Tendsto remainder atTop (𝓝 0) := by
    have h := (((hInv ((N : ℝ) + 2)).mul (hInv ((N : ℝ) + 3))).mul
      (hInv ((N : ℝ) + 4))).const_mul (2 / 3)
    simp only [mul_zero] at h
    convert h using 1
    ext i
    dsimp only [remainder]
    field_simp
    ring_nf
  have hPartial (K : ℕ) : (∑ i ∈ Finset.range K, (remainder i - remainder (i + 1))) =
      remainder 0 - remainder K := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hSum : HasSum (fun i => remainder i - remainder (i + 1)) (remainder 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).mpr
    · simp_rw [hPartial]
      simpa only [sub_zero] using (tendsto_const_nhds.sub hTendsto :
        Tendsto (fun K => remainder 0 - remainder K) atTop (𝓝 (remainder 0 - 0)))
    · rw [hDiff]
      positivity
  simp only [hDiff, remainder, Nat.cast_zero, add_zero] at hSum
  exact hSum

end StableMatchingBounds

open Filter Topology Asymptotics

open scoped BigOperators

open StableMatchingBounds


theorem solution (N : ℕ) (hN : 2 ≤ N) :
    (∑ i ∈ Finset.range (N - 1),
      let j : ℝ := (i : ℝ) + 2
      2 * Real.log (1 + 1 / j) / ((j + 1) * (j + 2) * (j + 3))) +
      2 / (3 * (N + 2 : ℝ) * (N + 3 : ℝ) * (N + 4 : ℝ)) <
        savingDelta 2 := by
  let term (i : ℕ) :=
    let j : ℝ := (i : ℝ) + 2
    2 * Real.log (1 + 1 / j) / ((j + 1) * (j + 2) * (j + 3))
  have hRewrite (i : ℕ) :
      (let j : ℝ := (2 : ℕ) + (i : ℝ)
       2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))) = term i := by
    let j : ℝ := (i : ℝ) + 2
    have hj : 0 < j := by positivity
    have hRatio : (j + 1) / j = 1 + 1 / j := by
      rw [add_div, div_self hj.ne']
    simp only [term, Nat.cast_ofNat, add_comm (2 : ℝ) (i : ℝ)]
    change 2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3)) = _
    rw [hRatio]
  have hTotal : savingDelta 2 = ∑' i, term i := tsum_congr hRewrite
  have hSummable : Summable term := (summable_savingDelta_terms 2 (by decide)).congr hRewrite
  have hTail : Summable (fun i => term (i + (N - 1))) :=
    (summable_nat_add_iff (N - 1)).mpr hSummable
  let bound (i : ℕ) :=
    let j : ℝ := (N : ℝ) + (i : ℝ) + 1
    2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4))
  have hBound : HasSum bound (2 / (3 * (N + 2 : ℝ) * (N + 3 : ℝ) * (N + 4 : ℝ))) :=
    hasSum_savingDeltaTwo_remainder N
  have hStrict (i : ℕ) : bound i < term (i + (N - 1)) := by
    let j : ℝ := (N : ℝ) + (i : ℝ) + 1
    have hj : 0 < j := by positivity
    have hIndex : ((i + (N - 1) : ℕ) : ℝ) + 2 = j := by
      have hOne : 1 ≤ N := by omega
      simp only [j, Nat.cast_add, Nat.cast_sub hOne, Nat.cast_one]
      ring
    have hLog : 1 / (j + 1) ≤ Real.log (1 + 1 / j) := by
      have hPos : 0 < 1 + 1 / j := by positivity
      have hRatio : 1 - (1 + 1 / j)⁻¹ = 1 / (j + 1) := by
        field_simp <;> ring
      simpa only [hRatio] using Real.one_sub_inv_le_log_of_pos hPos
    have hInv : 1 / (j + 4) < 1 / (j + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    change 2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)) < term (i + (N - 1))
    dsimp only [term]
    rw [hIndex]
    rw [show 2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)) =
        (2 * (1 / (j + 4))) / ((j + 1) * (j + 2) * (j + 3)) by
          field_simp]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (hInv.trans_le hLog) (by norm_num)) (by positivity)
  have hRemainder := Summable.tsum_lt_tsum (i := 0) (fun i => (hStrict i).le) (hStrict 0)
    hBound.summable hTail
  rw [hBound.tsum_eq] at hRemainder
  rw [hTotal, ← hSummable.sum_add_tsum_nat_add (N - 1)]
  exact add_lt_add_right hRemainder _
