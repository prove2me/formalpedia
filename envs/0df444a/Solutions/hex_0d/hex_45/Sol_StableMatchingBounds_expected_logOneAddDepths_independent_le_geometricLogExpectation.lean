-- Prove2me | solution 1 for StableMatchingBounds.expected_logOneAddDepths_independent_le_geometricLogExpectation
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:15:04.974715+00:00
-- url     : https://prove2.me/submissions/fb401937-4ccf-4661-96b3-96f82495f090

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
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
import Theorems.hex_eb.hex_00.Thm_StableMatchingBounds_geometricMeasure_Ici
import Theorems.hex_9d.hex_bf.Thm_StableMatchingBounds_geometricMeasure_prod_one_add_sum_eq
import Theorems.hex_b6.hex_b4.Thm_StableMatchingBounds_lintegral_eq_tsum_nat_tail
import Theorems.hex_fd.hex_4d.Thm_StableMatchingBounds_measurable_maxUnrevealedDepth
import Theorems.hex_1b.hex_d6.Thm_StableMatchingBounds_measure_maxUnrevealedDepth_ge_withFixed

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 固定した成功確率で現れる級数の各項は非負である。 -/
private theorem geometricLog_term_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- 失敗回数の和から計算する対数は非負である。 -/
private theorem logOneAddGeometric_nonneg (g : ℕ × ℕ) :
    0 ≤ Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)) :=
  Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg g.1)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg g.2)))

/-- 固定した成功確率での対数の非負積分を級数で表す。 -/
private theorem lintegral_logOneAddGeometric_eq_tsum {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (∫⁻ g : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) ∂(γ.prod γ)) =
      ∑' k : ℕ, ENNReal.ofReal ((k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  let total (g : ℕ × ℕ) := g.1 + g.2
  let ν := (μ.prod μ).map total
  let value (k : ℕ) := Real.log (k + 1 : ℝ)
  have hTotal : Measurable total := Measurable.of_discrete
  have hValue : Measurable value := Measurable.of_discrete
  have hNonneg (k : ℕ) : 0 ≤ value k := by
    dsimp [value]
    exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hMass (k : ℕ) :
      ν {k} = ENNReal.ofReal ((k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k) := by
    change (Measure.map total (μ.prod μ)) {k} = _
    rw [Measure.map_apply hTotal (measurableSet_singleton _)]
    have hEvent : total ⁻¹' ({k} : Set ℕ) = {g : ℕ × ℕ | 1 + g.1 + g.2 = k + 1} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, total]
      omega
    rw [hEvent]
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      geometricMeasure_prod_one_add_sum_eq hx (k + 1) (Nat.zero_lt_succ k)
  change (∫⁻ g : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) ∂(μ.prod μ)) = _
  have hCompose (g : ℕ × ℕ) : Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)) = value (total g) := by
    simp only [value, total, Nat.cast_add]
    congr 1
    ring
  simp_rw [hCompose]
  rw [← lintegral_map hValue.ennreal_ofReal hTotal]
  change (∫⁻ k, ENNReal.ofReal (value k) ∂ν) = _
  rw [lintegral_countable']
  simp_rw [hMass]
  apply tsum_congr
  intro k
  rw [← ENNReal.ofReal_mul (hNonneg k)]
  congr 1
  dsimp [value]
  ring

/-- 成功確率を固定すると、期待値の級数は収束する。 -/
private theorem summable_geometricLog_terms {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let q := 1 - x
  have hq : 0 < q := sub_pos.mpr hx.2
  have hqNorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    dsimp [q]
    linarith [hx.1]
  have hPolynomial := summable_pow_mul_geometric_of_norm_lt_one 2 hqNorm
  have hShift := (summable_nat_add_iff 1).mpr hPolynomial
  have hMajor : Summable (fun k : ℕ => (k + 1 : ℝ) ^ 2 * q ^ k) := by
    apply (hShift.mul_right q⁻¹).congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ q k, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
  apply hMajor.of_nonneg_of_le (geometricLog_term_nonneg hx)
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hxSquared : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1.le zero_le_one)]
  have hLog : Real.log j ≤ j :=
    (Real.log_le_sub_one_of_pos hj).trans (sub_le_self _ zero_le_one)
  change j * x ^ 2 * q ^ k * Real.log j ≤ j ^ 2 * q ^ k
  calc
    j * x ^ 2 * q ^ k * Real.log j ≤ j * x ^ 2 * q ^ k * j :=
      mul_le_mul_of_nonneg_left hLog
        (mul_nonneg (mul_nonneg hj.le (sq_nonneg x)) (pow_nonneg hq.le _))
    _ ≤ j * 1 * q ^ k * j := by gcongr
    _ = j ^ 2 * q ^ k := by ring

/-- 固定した成功確率で、独立な二つの幾何分布から得た対数は可積分である。 -/
private theorem integrable_logOneAddGeometric {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    Integrable (fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)))
      (γ.prod γ) := by
  have hMeas : Measurable (fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) :=
    Measurable.of_discrete
  refine ⟨hMeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall logOneAddGeometric_nonneg)).mpr ?_⟩
  rw [lintegral_logOneAddGeometric_eq_tsum hx]
  exact (summable_geometricLog_terms hx).tsum_ofReal_lt_top

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 裾確率が大きい分布は、単調な非負関数の積分が大きい。 -/
private theorem lintegral_le_of_nat_tail_le
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hTail : ∀ k : ℕ, μ (Set.Ici (k + 1)) ≤ ν (Set.Ici (k + 1)))
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    (∫⁻ n, ENNReal.ofReal (f n) ∂μ) ≤ ∫⁻ n, ENNReal.ofReal (f n) ∂ν := by
  rw [lintegral_eq_tsum_nat_tail μ f hf h0, lintegral_eq_tsum_nat_tail ν f hf h0]
  apply add_le_add_right
  exact ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hTail k) zero_le

/-- 独立な深度の積測度では、二つの周辺分布を裾確率の順に一方ずつ比較できる。 -/
private theorem lintegral_prod_logOneAdd_le_of_tails
    (μ₁ μ₂ γ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure γ]
    (hLeft : ∀ k : ℕ, μ₁ (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1)))
    (hRight : ∀ k : ℕ, μ₂ (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1))) :
    (∫⁻ z : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))) ∂(μ₁.prod μ₂)) ≤
      ∫⁻ z : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))) ∂(γ.prod γ) := by
  let f (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
  let cost (z : ℕ × ℕ) := ENNReal.ofReal (f z)
  have hMeas : Measurable cost := Measurable.of_discrete
  have hNonneg (z : ℕ × ℕ) : 0 ≤ f z :=
    Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg z.1)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg z.2)))
  have hMono : Monotone f := by
    intro a b hab
    have h₁ : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab.1
    have h₂ : (a.2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast hab.2
    exact Real.log_le_log (by positivity) (by linarith)
  change (∫⁻ z, cost z ∂(μ₁.prod μ₂)) ≤ ∫⁻ z, cost z ∂(γ.prod γ)
  calc
    (∫⁻ z, cost z ∂(μ₁.prod μ₂)) = ∫⁻ b, ∫⁻ a, cost (a, b) ∂μ₁ ∂μ₂ :=
      lintegral_prod_symm cost hMeas.aemeasurable
    _ ≤ ∫⁻ b, ∫⁻ a, cost (a, b) ∂γ ∂μ₂ := by
      apply lintegral_mono
      intro b
      exact lintegral_le_of_nat_tail_le μ₁ γ hLeft (fun a => f (a, b))
        (fun _ _ h => hMono ⟨h, le_rfl⟩) (hNonneg (0, b))
    _ = ∫⁻ z, cost z ∂(γ.prod μ₂) :=
      (lintegral_prod_symm cost hMeas.aemeasurable).symm
    _ = ∫⁻ a, ∫⁻ b, cost (a, b) ∂μ₂ ∂γ :=
      lintegral_prod cost hMeas.aemeasurable
    _ ≤ ∫⁻ a, ∫⁻ b, cost (a, b) ∂γ ∂γ := by
      apply lintegral_mono
      intro a
      exact lintegral_le_of_nat_tail_le μ₂ γ hRight (fun b => f (a, b))
        (fun _ _ h => hMono ⟨le_rfl, h⟩) (hNonneg (a, 0))
    _ = ∫⁻ z, cost z ∂(γ.prod γ) :=
      (lintegral_prod cost hMeas.aemeasurable).symm

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := revealPriorityMeasureWithFixed m x
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 uv.2 m] ≤ geometricLogExpectation x := by
  let μ := revealPriorityMeasureWithFixed m x
  let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  let depth (dir : OutwardDirection) (U : RevealPriority smp) :=
    Cone.maxUnrevealedDepth D dir U m
  let law (dir : OutwardDirection) := μ.map (depth dir)
  have hDepthMeas (dir : OutwardDirection) : Measurable (depth dir) :=
    measurable_maxUnrevealedDepth D dir m
  letI : IsProbabilityMeasure γ := inferInstance
  letI (dir : OutwardDirection) : IsProbabilityMeasure (law dir) := by
    constructor
    change (μ.map (depth dir)) Set.univ = 1
    rw [Measure.map_apply (hDepthMeas dir) MeasurableSet.univ]
    simp
  have hTail (dir : OutwardDirection) (k : ℕ) :
      (law dir) (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1)) := by
    change (μ.map (depth dir)) (Set.Ici (k + 1)) ≤ geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (k + 1))
    rw [Measure.map_apply (hDepthMeas dir) measurableSet_Ici, geometricMeasure_Ici hx,
      ENNReal.ofReal_pow (sub_nonneg.mpr hx.2.le)]
    exact (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx (k + 1) (Nat.zero_lt_succ k)).2
  let sampleDepths := Prod.map (depth .backward) (depth .forward)
  have hSampleMeas : Measurable sampleDepths :=
    (hDepthMeas .backward).prodMap (hDepthMeas .forward)
  have hSampleLaw : (μ.prod μ).map sampleDepths = (law .backward).prod (law .forward) :=
    (Measure.map_prod_map μ μ (hDepthMeas .backward) (hDepthMeas .forward)).symm
  let logSum (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
  have hLogMeas : Measurable logSum := Measurable.of_discrete
  have hLogNonneg (z : ℕ × ℕ) : 0 ≤ logSum z :=
    Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg z.1)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg z.2)))
  have hCompare :
      (∫⁻ uv, ENNReal.ofReal (logSum (sampleDepths uv)) ∂(μ.prod μ)) ≤
        ∫⁻ z, ENNReal.ofReal (logSum z) ∂(γ.prod γ) := by
    rw [← lintegral_map hLogMeas.ennreal_ofReal hSampleMeas, hSampleLaw]
    exact lintegral_prod_logOneAdd_le_of_tails (law .backward) (law .forward) γ
      (hTail .backward) (hTail .forward)
  have hGeometricIntegral : Integrable logSum (γ.prod γ) := integrable_logOneAddGeometric hx
  have hFinite : (∫⁻ z, ENNReal.ofReal (logSum z) ∂(γ.prod γ)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hLogNonneg)).mp
      hGeometricIntegral.hasFiniteIntegral).ne
  rw [geometricLogExpectation, dif_pos hx]
  change (∫ uv, logSum (sampleDepths uv) ∂(μ.prod μ)) ≤ ∫ z, logSum z ∂(γ.prod γ)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun uv => hLogNonneg (sampleDepths uv))
      (hLogMeas.comp hSampleMeas).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hLogNonneg)
      hLogMeas.aestronglyMeasurable]
  exact ENNReal.toReal_mono hFinite hCompare
