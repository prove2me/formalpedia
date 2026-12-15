-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.pure_ensemble_tradeoff
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:23.328152+00:00
-- url     : https://prove2.me/submissions/e4ced337-ba4b-4852-a704-e9b21eade392

import Theorems.hex_bb.hex_70.Thm_QAlgorithms_Papers_Independent_Gap48_P20_strongSubadditivity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Jensen
import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Definitions.hex_13.hex_52.Def_QAlgorithms_Papers_Independent_Gap48_P20

section
namespace RemotePreparation

/-- The Chernoff and covering steps use at most this many unitary samples.
The bound in the conclusion uses the source paper's base-two logarithm. -/
theorem net_budget (D : ℕ) (hD : 0 < D) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ K : ℕ, 0 < K ∧
      (K : ℝ) ≤ (10 / ε) ^ 2 * D * Real.logb 2 (20 * D / ε) ∧
      2 * Real.exp (4 * D * Real.log (1 + 16 * D / ε) - K * ε ^ 2 / 16) < 1 := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have ha : (2:ℝ) < 20 * D / ε := by
    apply (lt_div_iff₀ hε).mpr
    linarith
  have hsmall : 1 + 16 * D / ε ≤ 20 * D / ε := by
    field_simp
    linarith
  let a := Real.log (20 * D / ε)
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlo : Real.log 2 < a := Real.log_lt_log (by norm_num) ha
  have ha0 : 0 < a := hlog2.trans hlo
  have he2 : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]
  let b := D * a / ε ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hda : a ≤ D * a := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) ha0.le]
  have hba : a ≤ b := by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr he2)]
  have hlo2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  let K := ⌈80 * b⌉₊
  have hK : 80 * b ≤ (K : ℝ) := Nat.le_ceil _
  have hK' : (K : ℝ) < 80*b + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨K, ?_, ?_, ?_⟩
  · by_contra! h
    have hzero : K = 0 := by omega
    rw [hzero, Nat.cast_zero] at hK
    linarith
  · have hb' : (K : ℝ) ≤ 100*b := by linarith
    have hlogb : a ≤ Real.logb 2 (20 * D / ε) := by
      change a ≤ a / Real.log 2
      apply (le_div_iff₀ hlog2).mpr
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hlog2')]
    calc
      (K : ℝ) ≤ 100 * b := hb'
      _ = (10 / ε)^2 * D * a := by dsimp [b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogb (by positivity)
  · have hcover : Real.log (1 + 16 * D / ε) ≤ a :=
      Real.log_le_log (by positivity) hsmall
    have hKprod : 80 * (D:ℝ) * a ≤ K * ε^2 := by
      exact (div_le_iff₀ (sq_pos_of_pos hε)).1 (show 80 * (D:ℝ) * a / ε^2 ≤ K by
          calc
            _ = 80 * b := by dsimp [b]; ring
            _ ≤ _ := hK)
    have hnegative : 4 * D * Real.log (1 + 16 * D / ε) - K * ε^2 / 16 < -Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcover (show (0:ℝ) ≤ D by positivity)]
    have hsmallExp := Real.exp_lt_exp.mpr hnegative
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] at hsmallExp
    linarith

end RemotePreparation
end

section
namespace RemotePreparation

open scoped BigOperators InnerProductSpace

/-- Each unitary transition probability is jointly Lipschitz on pairs of unit
vectors. Linear isometries suffice. -/
theorem overlap_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (x y x' y' : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1) :
    |‖⟪y, U x⟫_ℂ‖^2 - ‖⟪y', U x'⟫_ℂ‖^2| ≤ 2 * (‖x - x'‖ + ‖y - y'‖) := by
  have hz : ‖⟪y, U x⟫_ℂ‖ ≤ 1 := by
    simpa [hy, hx] using norm_inner_le_norm y (U x) (𝕜 := ℂ)
  have hz' : ‖⟪y', U x'⟫_ℂ‖ ≤ 1 := by
    simpa [hy', hx'] using norm_inner_le_norm y' (U x') (𝕜 := ℂ)
  have hid : ⟪y, U x⟫_ℂ - ⟪y', U x'⟫_ℂ =
      ⟪y, U (x - x')⟫_ℂ + ⟪y-y', U x'⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    abel
  have hdiff : |‖⟪y, U x⟫_ℂ‖ - ‖⟪y', U x'⟫_ℂ‖| ≤ ‖x - x'‖ + ‖y-y'‖ := by
    calc
      _ ≤ ‖⟪y, U x⟫_ℂ - ⟪y', U x'⟫_ℂ‖ := abs_norm_sub_norm_le ..
      _ ≤ ‖⟪y, U (x-x')⟫_ℂ‖ + ‖⟪y-y', U x'⟫_ℂ‖ := hid ▸ norm_add_le _ _
      _ ≤ ‖y‖ * ‖U (x-x')‖ + ‖y-y'‖ * ‖U x'‖ :=
        add_le_add (norm_inner_le_norm ..) (norm_inner_le_norm ..)
      _ = _ := by rw [hy, U.norm_map, U.norm_map, hx', one_mul, mul_one]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (show ‖⟪y, U x⟫_ℂ‖ + ‖⟪y', U x'⟫_ℂ‖ ≤ 2 by linarith) hdiff (abs_nonneg _) (by norm_num)

end RemotePreparation
end

section
/-
The packing argument generalizes Mathlib's Besicovitch.card_le_of_separated.
That proof is copyright 2021 Sébastien Gouëzel, Apache License 2.0.
-/

open Metric Set Module MeasureTheory
open scoped ENNReal Function

namespace RemotePreparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem unit_ball_packing {r : ℝ} (hr : 0 < r) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ 1) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    (s.card : ℝ) ≤ (1 + 2/r)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let d := r/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : 0 < 1+d := by linarith
  have disj : Set.Pairwise (s : Set E) (Disjoint on fun c => ball c d) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    dsimp [d]
    linarith [hsep x hx y hy hxy]
  have sub : (⋃ x ∈ s, ball x d) ⊆ ball (0:E) (1+d) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have vol := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset disj fun c _ => measurableSet_ball] at vol
  simp only [μ.addHaar_ball_of_pos _ hd, μ.addHaar_ball_of_pos _ hR,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at vol
  have cut := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0:E) zero_lt_one).ne'
    measure_ball_lt_top.ne).1 vol
  have realcut := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) cut
  have h : (s.card : ℝ) * d^finrank ℝ E ≤ (1+d)^finrank ℝ E := by
    simpa [ENNReal.toReal_mul, hd.le] using realcut
  have eq : 1 + 2/r = (1+d)/d := by dsimp [d]; field_simp; ring
  rw [eq, div_pow]
  exact (le_div_iff₀ (pow_pos hd _)).2 h

/-- Internal net, in the same norm and with the cardinality needed for the
ordered-pair union bound. Valid also in real dimension zero. -/
theorem unit_sphere_net {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset E, (∀ z ∈ N, ‖z‖ = 1) ∧
      (∀ x : E, ‖x‖ = 1 → ∃ z ∈ N, ‖x-z‖ ≤ r) ∧
      (N.card : ℝ) ≤ (1 + 2/r)^finrank ℝ E := by
  classical
  let good (s : Finset E) := (∀ x ∈ s, ‖x‖ = 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y)
  let P (m : ℕ) := ∃ s : Finset E, good s ∧ s.card = m
  let b := ⌈(1+2/r)^finrank ℝ E⌉₊
  have bound (s : Finset E) (hs : good s) := unit_ball_packing hr s
    (fun x hx => (hs.1 x hx).le) hs.2
  have hb (s : Finset E) (hs : good s) : s.card ≤ b := by
    exact_mod_cast (bound s hs).trans (Nat.le_ceil _)
  have zero : P 0 := ⟨∅, by simp [good], by simp⟩
  obtain ⟨s, hs, hm⟩ := Nat.findGreatest_spec (Nat.zero_le b) zero
  refine ⟨s, hs.1, ?_, bound s hs⟩
  intro x hx
  by_contra! miss
  have hxout : x ∉ s := by intro h; simpa using (hr.trans (miss x h))
  have ins : good (insert x s) := by
    constructor
    · simpa using And.intro hx hs.1
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hus <;> rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact False.elim (huv rfl)
      · simpa [dist_eq_norm] using (miss v hvs).le
      · rw [dist_comm, dist_eq_norm]; exact (miss u hus).le
      · exact hs.2 u hus v hvs huv
  have := Nat.le_findGreatest (P := P) (hb _ ins) (show P (insert x s).card from ⟨_, ins, rfl⟩)
  rw [Finset.card_insert_of_notMem hxout, hm] at this
  omega

end RemotePreparation
end

section
namespace RemotePreparation

open scoped BigOperators InnerProductSpace

/-- The net is internal to the unit sphere. The ensemble may have arbitrary
nonnegative weights of total mass one. -/
theorem overlap_net_extension {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] (U : I → H →ₗᵢ[ℂ] H) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (N : Set H) (r t μ : ℝ)
    (hunit : ∀ z ∈ N, ‖z‖ = 1)
    (hcover : ∀ z : H, ‖z‖ = 1 → ∃ z' ∈ N, ‖z - z'‖ ≤ r)
    (hnet : ∀ x ∈ N, ∀ y ∈ N, |(∑ i, w i * ‖⟪y, U i x⟫_ℂ‖^2) - μ| ≤ t)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |(∑ i, w i * ‖⟪y, U i x⟫_ℂ‖^2) - μ| ≤ t + 4*r := by
  obtain ⟨x', hxn, hdx⟩ := hcover x hx
  obtain ⟨y', hyn, hdy⟩ := hcover y hy
  let p (x y : H) (i : I) := ‖⟪y, U i x⟫_ℂ‖^2
  let m (x y : H) := ∑ i, w i * p x y i
  have hdiff : m x y - m x' y' = ∑ i, w i * (p x y i - p x' y' i) := by
    simp only [m, mul_sub, Finset.sum_sub_distrib]
  have hmove : |m x y - m x' y'| ≤ 4*r := by
    rw [hdiff]
    calc
      _ ≤ ∑ i, |w i * (p x y i - p x' y' i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i * (4*r) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hw i)]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        exact (overlap_lipschitz (U i) x y x' y' hx hy (hunit _ hxn) (hunit _ hyn)).trans (by linarith)
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]
  have hn : |m x' y' - μ| ≤ t := hnet x' hxn y' hyn
  change |m x y - μ| ≤ _
  calc
    _ = |(m x y - m x' y') + (m x' y' - μ)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (by linarith)

/-- Extension to any finite convex combination of pure-state payoffs. -/
theorem mixed_overlap_bound {J : Type*} [Fintype J] (v p : J → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hone : ∑ j, v j = 1) (μ t : ℝ)
    (hp : ∀ j, |p j - μ| ≤ t) :
    |(∑ j, v j * p j) - μ| ≤ t := by
  have he : (∑ j, v j * p j) - μ = ∑ j, v j * (p j - μ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]
  rw [he]
  calc
    _ ≤ ∑ j, |v j * (p j - μ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, v j * t := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (hv j)]
      exact mul_le_mul_of_nonneg_left (hp j) (hv j)
    _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

/-- The net is chosen before the ensemble. At the mission parameters a
half-error test on every ordered pair implies the full pure-state bound. -/
theorem randomisation_net_reduction (D : ℕ) (hD : 0 < D) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin D)),
      (∀ z ∈ N, ‖z‖ = 1) ∧ (N.card : ℝ)^2 ≤ (1+16*D/ε)^(4*D) ∧
      ∀ (K : ℕ) (U : Fin K → EuclideanSpace ℂ (Fin D) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D))
        (w : Fin K → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ x ∈ N, ∀ y ∈ N, |(∑ i, w i * ‖⟪y, U i x⟫_ℂ‖^2) - 1/D| ≤ ε/(2*D)) →
        ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
          |(∑ i, w i * ‖⟪y, U i x⟫_ℂ‖^2) - 1/D| ≤ ε/D := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨N, hN, hcover, hcard⟩ := unit_sphere_net (E := EuclideanSpace ℂ (Fin D))
    (r := ε/(8*D)) (by positivity)
  refine ⟨N, hN, ?_, ?_⟩
  · rw [finrank_real_of_complex, finrank_euclideanSpace_fin] at hcard
    have he : (2:ℝ)/(ε/(8*D)) = 16*D/ε := by field_simp; ring
    rw [he] at hcard
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ N.card) hcard 2
    rw [← pow_mul] at hh
    convert hh using 1 <;> first | rfl | (congr 1 <;> omega)
  · intro K U w hw hnorm htest x y hx hy
    apply (overlap_net_extension U w hw hnorm (N : Set _) _ _ _ hN hcover htest x y hx hy).trans
    apply le_of_eq
    ring

end RemotePreparation
end

section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace RemotePreparation

private theorem exists_avoiding {Ω T : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset T) (bad : T → Set Ω)
    (b : ℝ) (h : ∀ j ∈ s, μ.real (bad j) ≤ b) (hb : s.card * b < 1) :
    ∃ ω, ∀ j ∈ s, ω ∉ bad j := by
  classical
  by_contra! hn
  have hu : (⋃ j ∈ s, bad j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨j, hj, hm⟩ := hn ω
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hm⟩
  have hm := measureReal_biUnion_finset_le (μ := μ) s bad
  rw [hu] at hm
  have hs := (Finset.sum_le_sum h)
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  simp [Measure.real] at hm
  exact (not_lt_of_ge (hm.trans hs)) hb

/-- At the mission budget, a fixed-pair tail for a sampled ensemble suffices
for one deterministic ensemble to work for all pure inputs and tests. -/
theorem ensemble_of_fixed_pair_tail (D : ℕ) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : (K : ℕ) → Ω → Fin K → EuclideanSpace ℂ (Fin D) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D))
    (tail : ∀ K : ℕ, 0 < K → ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
      μ.real {ω | ε/(2*D) < |(∑ i, (K:ℝ)⁻¹ * ‖⟪y, U K ω i x⟫_ℂ‖^2) - 1/D|} ≤
        2 * Real.exp (-(K:ℝ)*ε^2/16)) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ (10/ε)^2 * D * Real.logb 2 (20*D/ε) ∧
      ∃ ω, ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
        |(∑ i, (K:ℝ)⁻¹ * ‖⟪y, U K ω i x⟫_ℂ‖^2) - 1/D| ≤ ε/D := by
  classical
  obtain ⟨K, hK, hbudget, hsmall⟩ := net_budget D hD ε hε hε₁
  obtain ⟨N, hu, hc, hext⟩ := randomisation_net_reduction D hD ε hε
  let bad (p : EuclideanSpace ℂ (Fin D) × EuclideanSpace ℂ (Fin D)) : Set Ω :=
    {ω | ε/(2*D) < |(∑ i, (K:ℝ)⁻¹ * ‖⟪p.2, U K ω i p.1⟫_ℂ‖^2) - 1/D|}
  have hcount : ((N ×ˢ N).card : ℝ) ≤ Real.exp (4*D*Real.log (1+16*D/ε)) := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    convert hc using 1
    rw [show (4*(D:ℝ)) = ((4*D:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  obtain ⟨ω, hω⟩ := exists_avoiding μ (N ×ˢ N) bad _ (fun p hp =>
    tail K hK p.1 p.2 (hu _ (Finset.mem_product.mp hp).1) (hu _ (Finset.mem_product.mp hp).2))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcount (show 0 ≤ 2 * Real.exp (-(K:ℝ)*ε^2/16) by positivity)) (by
      rw [show 4*D*Real.log (1+16*D/ε) - K*ε^2/16 =
        4*D*Real.log (1+16*D/ε) + (-(K:ℝ)*ε^2/16) by ring, Real.exp_add] at hsmall
      linarith))
  refine ⟨K, hK, hbudget, ω, hext K (U K ω) (fun _ => (K:ℝ)⁻¹)
    (fun _ => by positivity) (by simp [Nat.ne_of_gt hK]) ?_⟩
  intro x hx y hy
  exact le_of_not_gt (hω (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩))

end RemotePreparation
end

section
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder InnerProductSpace BigOperators

namespace RemotePreparation
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "V" => EuclideanSpace ℂ n
local notation "M" => Matrix n n ℂ

/-- Every density operator is a convex combination of projectors onto unit vectors. -/
theorem density_projector_decomposition (A : M) (h : A.PosSemidef) (ht : A.trace = 1) :
    ∃ (w : n → ℝ) (x : n → V), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      (∀ j, ‖x j‖ = 1) ∧ A = ∑ j, (w j : ℂ) • vecMulVec (x j) (star (x j : n → ℂ)) := by
  let b := h.1.eigenvectorBasis
  refine ⟨h.1.eigenvalues, b, h.eigenvalues_nonneg, ?_, b.norm_eq_one, ?_⟩
  · have H := h.1.trace_eq_sum_eigenvalues
    rw [ht] at H
    simpa using congrArg Complex.re H.symm
  · conv_lhs => rw [h.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply,
      Pi.star_apply, b]
    apply Finset.sum_congr rfl
    intro j _
    change (_ * (h.1.eigenvalues j : ℂ)) * _ = (h.1.eigenvalues j : ℂ) * (_ * _)
    ac_rfl

/-- Testing a Hermitian matrix on unit vectors suffices for positivity.
Testing just its orthonormal eigenbasis suffices in the proof. -/
theorem psd_of_unit_tests (A : M) (h : A.IsHermitian)
    (ht : ∀ x : V, ‖x‖ = 1 → 0 ≤ (dotProduct (star (x : n → ℂ)) (A *ᵥ x)).re) :
    A.PosSemidef := by
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  rw [h.eigenvalues_eq]
  exact ht _ (h.eigenvectorBasis.norm_eq_one i)

/-- A linear map satisfying a common Loewner interval on unit projectors
satisfies the same interval on every density matrix. -/
theorem density_interval_of_projector_interval (T : M →ₗ[ℂ] M) (L H : M)
    (hp : ∀ x : V, ‖x‖ = 1 → L ≤ T (vecMulVec x (star (x : n → ℂ))) ∧
      T (vecMulVec x (star (x : n → ℂ))) ≤ H)
    (A : M) (hA : A.PosSemidef) (ht : A.trace = 1) : L ≤ T A ∧ T A ≤ H := by
  obtain ⟨w, x, hw, hsum, hx, hdecomp⟩ := density_projector_decomposition A hA ht
  have hn : (∑ j, (w j : ℂ)) = 1 := by exact_mod_cast hsum
  have constSum (B : M) : (∑ j, (w j : ℂ) • B) = B := by rw [← Finset.sum_smul, hn, one_smul]
  have mono (j : n) {B C : M} (h : B ≤ C) : (w j : ℂ) • B ≤ (w j : ℂ) • C := by
    rw [Matrix.le_iff, ← smul_sub]
    exact h.smul (show (0:ℂ) ≤ (w j : ℂ) by exact_mod_cast hw j)
  rw [hdecomp, map_sum]
  simp only [map_smul]
  constructor
  · rw [← constSum L]
    exact Finset.sum_le_sum fun j _ => mono j (hp _ (hx j)).1
  · rw [← constSum H]
    exact Finset.sum_le_sum fun j _ => mono j (hp _ (hx j)).2

/-- Quadratic-form bounds on unit vectors give the two Loewner inequalities. -/
theorem interval_of_unit_tests (A : M) (h : A.IsHermitian) (l u : ℝ)
    (ht : ∀ x : V, ‖x‖ = 1 →
      let q := (dotProduct (star (x : n → ℂ)) (A *ᵥ x)).re
      l ≤ q ∧ q ≤ u) :
    (l : ℂ) • (1 : M) ≤ A ∧ A ≤ (u : ℂ) • (1 : M) := by
  have he (x : V) (hx : ‖x‖ = 1) :
      dotProduct (star (x : n → ℂ)) (x : n → ℂ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct x x,
      inner_self_eq_norm_sq_to_K, hx]
    norm_num
  constructor
  · apply psd_of_unit_tests _ (h.sub (isHermitian_one.smul (by simp [IsSelfAdjoint])))
    intro x hx
    simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, he x hx, (ht x hx).1]
  · apply psd_of_unit_tests _ ((isHermitian_one.smul (by simp [IsSelfAdjoint])).sub h)
    intro x hx
    simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, he x hx, (ht x hx).2]

omit [DecidableEq n] in
private theorem projector_payoff (z y : n → ℂ) :
    (dotProduct (star y) ((vecMulVec z (star z)) *ᵥ y)).re =
      ‖dotProduct z (star y)‖^2 := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    star_dotProduct z y, dotProduct_comm (star y) z]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

/-- For a fixed matrix ensemble, scalar squared-overlap estimates on all
unit input and test vectors imply Loewner bounds for every density matrix. -/
theorem twirl_interval_of_overlap {K : ℕ} (U : Fin K → Matrix.unitaryGroup n ℂ)
    (l u : ℝ) (hp : ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 →
      let p := ∑ i, (K:ℝ)⁻¹ * ‖dotProduct ((U i).val *ᵥ x) (star (y : n → ℂ))‖^2
      l ≤ p ∧ p ≤ u)
    (A : M) (hA : A.PosSemidef) (ht : A.trace = 1) :
    let B := (K:ℂ)⁻¹ • ∑ i, (U i).val * A * (U i).valᴴ
    (l : ℂ) • (1 : M) ≤ B ∧ B ≤ (u : ℂ) • (1 : M) := by
  let T : M →ₗ[ℂ] M := (K:ℂ)⁻¹ • ∑ i, (Unitary.conjStarAlgAut ℂ M (U i)).toAlgEquiv.toLinearMap
  have hT (B : M) : T B = (K:ℂ)⁻¹ • ∑ i, (U i).val * B * (U i).valᴴ := by
    simp [T, LinearMap.sum_apply, Matrix.star_eq_conjTranspose]
  rw [← hT]
  apply density_interval_of_projector_interval T _ _ _ A hA ht
  intro x hx
  rw [hT]
  let z (i : Fin K) := (U i).val *ᵥ x
  simp only [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  apply interval_of_unit_tests
  · unfold Matrix.IsHermitian
    simp [conjTranspose_smul, conjTranspose_sum, conjTranspose_vecMulVec]
  · intro y hy
    have he : ∀ i, (dotProduct (star (y : n → ℂ))
        ((vecMulVec (z i) (star (z i))) *ᵥ y)).re = ‖dotProduct (z i) (star (y : n → ℂ))‖^2 :=
      fun i => projector_payoff _ _
    simpa [smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, ← Finset.mul_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_sum, he, z] using hp x y hx hy

/-- A linear isometry on this finite-dimensional space has a unitary matrix
in the computational basis, with the same action on coordinates. -/
private theorem exists_unitary_matrix (f : V →ₗᵢ[ℂ] V) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ x : V, U.val *ᵥ x = (f x : n → ℂ) := by
  let e := LinearIsometryEquiv.ofSurjective f (f.toLinearMap.surjective_of_injective f.injective)
  let b := EuclideanSpace.basisFun n ℂ
  refine ⟨⟨_, e.toMatrix_mem_unitaryGroup b b⟩, ?_⟩
  intro x
  exact e.toLinearEquiv.toLinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis x

open MeasureTheory in
/-- The full matrix conclusion and the paper's budget, conditional only on
a sampler satisfying the stated fixed-pair concentration estimate. -/
theorem density_randomisation_of_fixed_pair_tail (D : ℕ) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : (K : ℕ) → Ω → Fin K → EuclideanSpace ℂ (Fin D) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D))
    (tail : ∀ K : ℕ, 0 < K → ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
      μ.real {ω | ε/(2*D) < |(∑ i, (K:ℝ)⁻¹ * ‖⟪y, U K ω i x⟫_ℂ‖^2) - 1/D|} ≤
        2 * Real.exp (-(K:ℝ)*ε^2/16)) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ (10/ε)^2 * D * Real.logb 2 (20*D/ε) ∧
      ∃ W : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        ∀ A : Matrix (Fin D) (Fin D) ℂ, A.PosSemidef → A.trace = 1 →
          let B := (K:ℂ)⁻¹ • ∑ i, (W i).val * A * (W i).valᴴ
          ((1-(ε:ℂ))/D) • 1 ≤ B ∧ B ≤ ((1+(ε:ℂ))/D) • 1 := by
  obtain ⟨K, hk, hb, ω, hω⟩ := ensemble_of_fixed_pair_tail D hD ε hε hε₁ μ U tail
  choose W hW using fun i => exists_unitary_matrix (U K ω i)
  refine ⟨K, hk, hb, W, ?_⟩
  intro A hA ht
  have hp := twirl_interval_of_overlap W ((1-ε)/D) ((1+ε)/D) (by
    intro x y hx hy
    simp only [hW]
    obtain ⟨hl,hu⟩ := abs_le.mp (hω x y hx hy)
    simp only [EuclideanSpace.inner_eq_star_dotProduct] at hl hu
    constructor <;> simp only [sub_div, add_div] <;> linarith) A hA ht
  simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one] using hp

end RemotePreparation
end
end

section
open MeasureTheory Real
namespace RemotePreparation

/-- For dimension n+2 the scaled Beta(1,n+1) overlap is dominated in MGF
by a mean-one exponential on the entire half-line t < 1. -/
theorem scaled_beta_mgf_le (n : ℕ) (t : ℝ) (ht : t < 1) :
    (∫ x : ℝ in 0..1, exp (t*((n:ℝ)+2)*x) * ((n:ℝ)+1) * (1-x)^n) ≤ (1-t)⁻¹ := by
  let D := (n:ℝ)+2
  let f (x : ℝ) := exp (t*D*x) * ((n:ℝ)+1) * (1-x)^n
  let r (x : ℝ) := exp (t*D*x) * t^2 * D * x * (1-x)^(n+1)
  let F (x : ℝ) := -(exp (t*D*x) * (1-x)^(n+1) * (1-t*x))
  have hd (x : ℝ) : HasDerivAt F ((1-t)*f x + r x) x := by
    have h₁ := ((hasDerivAt_id x).const_mul (t*D)).exp
    have h₂ := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (n+1))
    have h₃ := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul t)
    convert ((h₁.mul h₂).mul h₃).neg using 1 <;> first | rfl | (simp [f, r, D, pow_succ, id_eq] <;> ring)
  have hf : Continuous f := by unfold f; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((hf.const_mul (1-t)).add hr).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add ((hf.const_mul _).intervalIntegrable ..)
    (hr.intervalIntegrable ..), intervalIntegral.integral_const_mul] at hh
  have hrem : 0 ≤ ∫ x in (0:ℝ)..1, r x := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    dsimp [r,D]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))
      (by positivity)) hx.1) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  change (∫ x in (0:ℝ)..1, f x) ≤ _
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr ht)]
  simp [F] at hh
  linarith

end RemotePreparation
end

section
namespace RemotePreparation

/-- The two exponential Markov optimizers for normalized overlaps give
these rates. The lower-tail rate has the sharper coefficient one-half. -/
theorem overlap_chernoff_rates (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    a^2/4 ≤ a - Real.log (1+a) ∧ a^2/2 ≤ -a - Real.log (1-a) := by
  have aux (s c : ℝ) (hpos : ∀ x ∈ Set.Icc 0 a, 0 < 1+s*x)
      (hslope : ∀ x ∈ Set.Icc 0 a, 0 ≤ s - s/(1+s*x) - c*(2*x)) :
      c*a^2 ≤ s*a - Real.log (1+s*a) := by
    let f (x : ℝ) := s*x - Real.log (1+s*x) - c*x^2
    have hd (x : ℝ) (hx : x ∈ Set.Icc 0 a) :
        HasDerivAt f (s - s/(1+s*x) - c*(2*x)) x := by
      have hl := ((hasDerivAt_id x).const_mul s).const_add 1
      have hd' := (((hasDerivAt_id x).const_mul s).sub (hl.log (hpos x hx).ne')).sub
        (((hasDerivAt_id x).pow 2).const_mul c)
      simpa [f, id_eq, Pi.sub_def] using hd'
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ hslope x (interior_subset hx))
    have he := hm (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha⟩)
      (show a ∈ Set.Icc 0 a from ⟨ha, le_rfl⟩) ha
    simp [f] at he
    linarith
  constructor
  · have h := aux 1 (1/4) (fun x hx => by linarith [hx.1]) (fun x hx => by
      have h : 0 < 1+x := by linarith [hx.1]
      simp only [one_mul]
      field_simp [h]
      nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith [hx.2])])
    simpa [div_eq_inv_mul] using h
  · have h := aux (-1) (1/2) (fun x hx => by linarith [hx.2]) (fun x hx => by
      have h : 0 < 1+ -x := by linarith [hx.2]
      simp only [neg_one_mul]
      field_simp [h]
      nlinarith [sq_nonneg x])
    simpa [div_eq_inv_mul, sub_eq_add_neg] using h

end RemotePreparation
end

section
open MeasureTheory ProbabilityTheory Real
namespace RemotePreparation

/-- A mean-one exponential MGF envelope for each independent summand
implies the two-sided relative-deviation estimate used by the net. -/
theorem fixed_pair_chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} (X : Fin K → Ω → ℝ)
    (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (henv : ∀ i t, t < 1 → Integrable (fun ω => exp (t * X i ω)) μ ∧
      mgf (X i) μ t ≤ (1-t)⁻¹) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    μ.real {ω | (K:ℝ)*a < |(∑ i, X i ω) - K|} ≤ 2 * exp (-(K:ℝ)*a^2/4) := by
  let S := ∑ i, X i
  have hi (t : ℝ) (ht : t < 1) : Integrable (fun ω => exp (t * S ω)) μ :=
    hind.integrable_exp_mul_sum hm (fun i _ => (henv i t ht).1)
  have mg (t : ℝ) (ht : t < 1) : mgf S μ t ≤ ((1-t)⁻¹)^K := by
    rw [show mgf S μ t = _ from hind.mgf_sum hm Finset.univ]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => show 0 ≤ mgf (X i) μ t from mgf_nonneg)
      (fun i _ => (henv i t ht).2)
  have bound (b : ℝ) (hb : 0 < b) :
      exp (-((b-1)/b) * ((K:ℝ)*b)) * mgf S μ ((b-1)/b) ≤
        exp (-(K:ℝ)*(b-1-log b)) := by
    have ht : (b-1)/b < 1 := (div_lt_iff₀ hb).mpr (by linarith)
    have he : (1-(b-1)/b)⁻¹ = b := by field_simp; ring
    calc
      _ ≤ exp _ * ((1-(b-1)/b)⁻¹)^K := mul_le_mul_of_nonneg_left (mg _ ht) (exp_pos _).le
      _ = _ := by
        rw [he, ← exp_log hb, ← exp_nat_mul, ← exp_add]
        simp only [exp_log hb]
        congr 1
        field_simp
        ring
  obtain ⟨hr,hl⟩ := overlap_chernoff_rates a ha.le ha'
  have eU := (measure_ge_le_exp_mul_mgf ((K:ℝ)*(1+a))
    (show 0 ≤ ((1+a)-1)/(1+a) by exact div_nonneg (by linarith) (by linarith)) (hi _ (by
      apply (div_lt_iff₀ (by positivity)).mpr; linarith))).trans (bound (1+a) (by linarith))
  have eL := (measure_le_le_exp_mul_mgf ((K:ℝ)*(1-a))
    (show ((1-a)-1)/(1-a) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    (hi _ (by apply (div_lt_iff₀ (by linarith)).mpr; linarith))).trans (bound (1-a) (by linarith))
  let U := {ω | (K:ℝ)*(1+a) ≤ S ω}
  let L := {ω | S ω ≤ (K:ℝ)*(1-a)}
  have sub : {ω | (K:ℝ)*a < |(∑ i, X i ω) - K|} ⊆ U ∪ L := by
    intro ω h
    change (K:ℝ)*a < |(∑ i, X i ω) - K| at h
    change _ ≤ S ω ∨ S ω ≤ _
    simp only [S, Finset.sum_apply]
    rcases lt_abs.mp h with h|h
    · left; linarith
    · right; linarith
  apply (measureReal_mono sub).trans ((measureReal_union_le U L).trans _)
  apply (add_le_add eU eL).trans
  have hk : (0:ℝ) ≤ K := by positivity
  have up : exp (-(K:ℝ)*(1+a-1-log (1+a))) ≤ exp (-(K:ℝ)*a^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hr)]
  have low : exp (-(K:ℝ)*(1-a-1-log (1-a))) ≤ exp (-(K:ℝ)*a^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hl), mul_nonneg hk (sq_nonneg a)]
  linarith

end RemotePreparation
end

section
open MeasureTheory ProbabilityTheory Real
namespace RemotePreparation

/-- Squared-coordinate density of a complex Haar unit vector in dimension n+2. -/
noncomputable def overlapBetaLaw (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 1)).withDensity
    (fun x => ENNReal.ofReal (((n:ℝ)+1)*(1-x)^n))

/-- From the single-coordinate law to the fixed-pair tail, with the
normalization and exponent required by density_randomisation_of_fixed_pair_tail. -/
theorem fixed_pair_tail_of_beta_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n K : ℕ) (hk : 0 < K)
    (Y : Fin K → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hy : ∀ i ω, Y i ω ∈ Set.Icc 0 1)
    (hlaw : ∀ i, μ.map (Y i) = overlapBetaLaw n)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    let D := (n:ℝ)+2
    μ.real {ω | ε/(2*D) < |(∑ i, (K:ℝ)⁻¹ * Y i ω) - 1/D|} ≤
      2*exp (-(K:ℝ)*ε^2/16) := by
  let D := (n:ℝ)+2
  have hd : 0 < D := by dsimp [D]; positivity
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  let X (i : Fin K) (ω : Ω) := D*Y i ω
  have hme (i : Fin K) : Measurable (X i) := (hm i).const_mul D
  have henv (i : Fin K) (t : ℝ) (ht : t < 1) :
      Integrable (fun ω => exp (t * X i ω)) μ ∧ mgf (X i) μ t ≤ (1-t)⁻¹ := by
    constructor
    · apply Integrable.of_bound (by fun_prop) (exp (|t| * D))
      apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      calc
        _ ≤ |t| * X i ω := mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hd.le (hy i ω).1)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          dsimp [X]; simpa using mul_le_mul_of_nonneg_left (hy i ω).2 hd.le) (abs_nonneg _)
    · let g (x : ℝ) := exp (t*D*x)
      have heq : mgf (X i) μ t = ∫ x, g x ∂μ.map (Y i) := by
        rw [integral_map (hm i).aemeasurable (show AEStronglyMeasurable g _ by unfold g; fun_prop)]
        simp [mgf, X, g, mul_assoc]
      rw [heq, hlaw i, overlapBetaLaw, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      refine le_trans ?_ (scaled_beta_mgf_le n t ht)
      apply le_of_eq
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have hpos : 0 ≤ ((n:ℝ)+1)*(1-x)^n :=
        mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) _)
      simp only [ENNReal.toReal_ofReal hpos, smul_eq_mul, g, D]
      ring
  have h := fixed_pair_chernoff μ X (hind.comp (fun _ y => D*y) (by intro i; fun_prop))
    hme henv (ε/2) (by linarith) (by linarith)
  have sub : {ω | ε/(2*D) < |(∑ i, (K:ℝ)⁻¹ * Y i ω) - 1/D|} ⊆
      {ω | (K:ℝ)*(ε/2) < |(∑ i, X i ω) - K|} := by
    intro ω hω
    change ε/(2*D) < |(∑ i, (K:ℝ)⁻¹ * Y i ω) - 1/D| at hω
    change _ < |(∑ i, X i ω) - K|
    have heq : (∑ i, X i ω) - K = (D*K)*((∑ i, (K:ℝ)⁻¹ * Y i ω) - 1/D) := by
      simp only [X, ← Finset.mul_sum]
      field_simp
    rw [heq, abs_mul, abs_of_pos (mul_pos hd hk')]
    have hh := mul_lt_mul_of_pos_left hω (mul_pos hd hk')
    convert hh using 1 <;> first | rfl | field_simp
  refine (measureReal_mono sub).trans (h.trans_eq ?_)
  congr 2
  ring

end RemotePreparation
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder InnerProductSpace ComplexOrder

namespace RemotePreparation

/-- The only probabilistic input required is a distribution on single isometries
with the complex squared-coordinate law for every fixed pair of unit vectors.
Independent repetitions are constructed in the proof. -/
theorem density_randomisation_of_single_sample_law (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℂ (Fin (n+2)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
    (hlaw : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
      let q := fun ω => ‖⟪y, U ω x⟫_ℂ‖^2
      Measurable q ∧ μ.map q = overlapBetaLaw n)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    let D := n+2
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ (10/ε)^2 * D * Real.logb 2 (20*D/ε) ∧
      ∃ W : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        ∀ A : Matrix (Fin D) (Fin D) ℂ, A.PosSemidef → A.trace = 1 →
          let B := (K:ℂ)⁻¹ • ∑ i, (W i).val * A * (W i).valᴴ
          ((1-(ε:ℂ))/D) • 1 ≤ B ∧ B ≤ ((1+(ε:ℂ))/D) • 1 := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  apply density_randomisation_of_fixed_pair_tail (n+2) (by omega) ε he he' P
    (fun _ ω i => U (ω (i:ℕ)))
  intro K hk x y hx hy
  let q := fun ω => ‖⟪y, U ω x⟫_ℂ‖^2
  obtain ⟨hm, hq⟩ := hlaw x y hx hy
  have hprob := fixed_pair_tail_of_beta_law P n K hk (fun i ω => q (ω (i:ℕ)))
    (fun i => hm.comp (measurable_pi_apply _))
    (iIndepFun.precomp Fin.val_injective
      (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => q) (fun _ => hm)))
    (fun i ω => by
      refine ⟨sq_nonneg _, ?_⟩
      have h : ‖⟪y, U (ω (i:ℕ)) x⟫_ℂ‖ ≤ 1 := by
        simpa [hy, hx] using norm_inner_le_norm y (U (ω (i:ℕ)) x) (𝕜 := ℂ)
      simpa only [q, one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2)
    (fun i => by
      change P.map (q ∘ Function.eval (i:ℕ)) = _
      dsimp only [P]
      rw [← Measure.map_map hm (measurable_pi_apply _), Measure.infinitePi_map_eval]
      exact hq) ε he he'
  simpa only [Nat.cast_add, Nat.cast_ofNat, q] using hprob

end RemotePreparation
end

section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder
namespace RemotePreparation
variable {n : ℕ}
abbrev StateSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n+2))
abbrev UnitarySample (n : ℕ) := unitary (StateSpace n →L[ℂ] StateSpace n)

local instance : ContinuousStar (StateSpace n →L[ℂ] StateSpace n) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

local instance compactUnitary : CompactSpace (UnitarySample n) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_unitary, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩⟩
  intro A hA
  exact (CStarRing.norm_coe_unitary (⟨A, hA⟩ : UnitarySample n)).le

instance haarSampleMeasurable (n : ℕ) : MeasurableSpace (UnitarySample n) :=
  borel _
instance haarSampleBorel (n : ℕ) : BorelSpace (UnitarySample n) := ⟨rfl⟩

def unitaryHaar (n : ℕ) : Measure (UnitarySample n) :=
  haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _)

instance haarSampleProb (n : ℕ) : IsProbabilityMeasure (unitaryHaar n) :=
  ⟨by simpa only [unitaryHaar, TopologicalSpace.PositiveCompacts.coe_top] using
    (haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (UnitarySample n))))⟩

private theorem haar_right (B : UnitarySample n) :
    (unitaryHaar n).map (· * B) = unitaryHaar n := by
  unfold unitaryHaar
  symm
  apply (haarMeasure_eq_iff _ _).mpr
  simp [TopologicalSpace.PositiveCompacts.coe_top, Measure.map_apply (measurable_mul_const _),
    ← show (unitaryHaar n) = haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _) from rfl]

/-- The distinguished basis vector used to fix a single Haar matrix entry. -/
def firstKet (n : ℕ) : StateSpace n := EuclideanSpace.basisFun _ ℂ 0

private theorem rotate_ket (x : StateSpace n) (hx : ‖x‖ = 1) :
    ∃ A : UnitarySample n, A.val (firstKet n) = x := by
  let s : Set (Fin (n+2)) := {0}
  let v : Fin (n+2) → StateSpace n := fun _ => x
  have orth : Orthonormal ℂ (s.domRestrict v) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hij : i = j := Subtype.ext ((mem_singleton_iff.mp i.property).trans
      (mem_singleton_iff.mp j.property).symm)
    subst j
    simp [s, v, Set.domRestrict, inner_self_eq_norm_sq_to_K, hx]
  obtain ⟨b,hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [StateSpace])
  let e := (EuclideanSpace.basisFun (Fin (n+2)) ℂ).equiv b (Equiv.refl _)
  refine ⟨Unitary.linearIsometryEquiv.symm e, ?_⟩
  change e (firstKet n) = x
  rw [firstKet, OrthonormalBasis.equiv_apply_basis]
  exact hb 0 (by simp [s])

def overlapEntry (x y : StateSpace n) (A : UnitarySample n) : ℝ :=
  ‖⟪y, A.val x⟫_ℂ‖^2

theorem measurable_overlapEntry (x y : StateSpace n) : Measurable (overlapEntry x y) := by
  apply Continuous.measurable
  unfold overlapEntry
  fun_prop

/-- Under normalized Haar measure, every fixed pair of unit vectors gives
the same squared-overlap law as the first diagonal entry. -/
theorem haar_overlap_orbit (x y : StateSpace n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (unitaryHaar n).map (overlapEntry x y) =
    (unitaryHaar n).map (overlapEntry (firstKet n) (firstKet n)) := by
  obtain ⟨B,hB⟩ := rotate_ket x hx
  obtain ⟨C,hC⟩ := rotate_ket y hy
  let q := overlapEntry (firstKet n) (firstKet n)
  have h : overlapEntry x y = q ∘ (fun A => C⁻¹ * A) ∘ (fun A => A * B) := by
    funext A
    let c := Unitary.linearIsometryEquiv C
    change ‖⟪y, A.val x⟫_ℂ‖^2 = ‖⟪firstKet n, c.symm (A.val (B.val (firstKet n)))⟫_ℂ‖^2
    rw [hB, ← c.inner_map_eq_flip]
    rw [← hC]
    rfl
  have hl : (unitaryHaar n).map (C⁻¹ * ·) = unitaryHaar n :=
    map_mul_left_eq_self (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _)) _
  rw [h, ← Function.comp_assoc, ← Measure.map_map ((measurable_overlapEntry _ _).comp
    (measurable_const_mul _)) (measurable_mul_const _), haar_right,
    ← Measure.map_map (measurable_overlapEntry _ _) (measurable_const_mul _), hl]

open ProbabilityTheory

private theorem gaussian_ae_nonzero :
    ∀ᵐ z ∂stdGaussian (StateSpace n), z ≠ 0 := by
  let L := innerSL ℝ (firstKet n)
  have hm : (stdGaussian (StateSpace n)).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm, firstKet]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := (gaussianReal 0 1).ae_ne (0:ℝ)
  rw [← hm] at h
  have h := (ae_map_iff (p := fun x : ℝ => x ≠ 0) L.continuous.aemeasurable
    (measurableSet_singleton 0).compl).mp h
  filter_upwards [h] with z hz
  rintro rfl
  exact hz (map_zero L)

private def direction (z : StateSpace n) : StateSpace n := ‖z‖⁻¹ • z

/-- The first squared entry of a Haar unitary has exactly the law of the
first coordinate energy divided by the total energy of a real-isotropic
Gaussian on the underlying complex space. -/
theorem haar_entry_eq_gaussian_ratio :
    (unitaryHaar n).map (overlapEntry (firstKet n) (firstKet n)) =
    (stdGaussian (StateSpace n)).map (fun z => ‖z 0‖^2 / ‖z‖^2) := by
  let γ := stdGaussian (StateSpace n)
  let e := firstKet n
  let q (z : StateSpace n) := ‖⟪e, direction z⟫_ℂ‖^2
  have hdir : Measurable (direction (n := n)) := by unfold direction; fun_prop
  have hq : Measurable q := by unfold q; fun_prop
  have hid (z : StateSpace n) : q z = ‖z 0‖^2 / ‖z‖^2 := by
    have he (v : StateSpace n) : ⟪e,v⟫_ℂ = v 0 :=
      ((EuclideanSpace.basisFun _ ℂ).repr_apply_apply v 0).symm
    simp [q, he, direction,
      div_eq_mul_inv, mul_pow, mul_comm]
  simp_rw [← hid]
  let f (p : UnitarySample n × StateSpace n) := overlapEntry (direction p.2) e p.1
  have hf : Measurable f := by unfold f overlapEntry direction; fun_prop
  ext s hs
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun _ ℂ).norm_eq_one _
  let m := unitaryHaar n
  haveI : IsProbabilityMeasure m := haarSampleProb n
  haveI : SigmaFinite m := IsFiniteMeasure.toSigmaFinite m
  haveI : SFinite m := inferInstance
  have hleft : m.prod γ (f ⁻¹' s) = m.map (overlapEntry e e) s := by
    rw [Measure.prod_apply_symm (hf hs)]
    calc
      _ = ∫⁻ _ : StateSpace n, m.map (overlapEntry e e) s ∂γ := by
        apply lintegral_congr_ae
        filter_upwards [gaussian_ae_nonzero (n := n)] with z hz
        have hd : ‖direction z‖ = 1 := by simp [direction, norm_smul, hz]
        rw [← haar_overlap_orbit (direction z) e hd he, Measure.map_apply (measurable_overlapEntry _ _) hs]
        rfl
      _ = _ := by simp [γ]
  rw [← hleft, Measure.prod_apply (hf hs)]
  calc
    _ = ∫⁻ _ : UnitarySample n, γ.map q s ∂m := by
      apply lintegral_congr
      intro A
      let u := Unitary.linearIsometryEquiv A
      let g : StateSpace n ≃ₗᵢ[ℝ] StateSpace n :=
        { u.toLinearEquiv.restrictScalars ℝ with norm_map' := u.norm_map }
      have hinv : γ.map g = γ := stdGaussian_map g
      conv_rhs => rw [← hinv]
      rw [Measure.map_map hq g.continuous.measurable,
        Measure.map_apply (hq.comp g.continuous.measurable) hs]
      apply congrArg γ
      ext z
      change ‖⟪e, A.val (direction z)⟫_ℂ‖^2 ∈ s ↔ q (g z) ∈ s
      have hd : A.val (direction z) = direction (g z) := by
        change g (‖z‖⁻¹ • z) = ‖g z‖⁻¹ • g z
        rw [g.map_smul, g.norm_map]
      rw [hd]
    _ = _ := by simp [m, γ]

/-- Reduction with an explicit Haar sampler. The only remaining hypothesis
is a scalar identity for the standard Gaussian on complex Euclidean space. -/
theorem density_randomisation_of_gaussian_ratio (n : ℕ)
    (hratio : (stdGaussian (StateSpace n)).map (fun z => ‖z 0‖^2 / ‖z‖^2) = overlapBetaLaw n)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    let D := n+2
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ (10/ε)^2 * D * Real.logb 2 (20*D/ε) ∧
      ∃ W : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        ∀ A : Matrix (Fin D) (Fin D) ℂ, A.PosSemidef → A.trace = 1 →
          let B := (K:ℂ)⁻¹ • ∑ i, (W i).val * A * (W i).valᴴ
          ((1-(ε:ℂ))/D) • 1 ≤ B ∧ B ≤ ((1+(ε:ℂ))/D) • 1 := by
  apply density_randomisation_of_single_sample_law n (unitaryHaar n)
    (fun A => (Unitary.linearIsometryEquiv A).toLinearIsometry) _ ε he he'
  intro x y hx hy
  exact ⟨measurable_overlapEntry x y, (haar_overlap_orbit x y hx hy).trans
    (haar_entry_eq_gaussian_ratio.trans hratio)⟩

end RemotePreparation
end
end

section
open MeasureTheory ProbabilityTheory
namespace RemotePreparation

/-- Under normalized unitary Haar measure, the fixed-pair squared overlap
has the law of one pair of independent real Gaussian squares divided by the
sum of all pairs. The right side is an explicit finite product law. -/
theorem haar_overlap_eq_product_gaussian (n : ℕ) (x y : StateSpace n) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    (unitaryHaar n).map (overlapEntry x y) =
    (Measure.pi (fun _ : (_i : Fin (n+2)) × Fin 2 => gaussianReal 0 1)).map
      (fun g => (g ⟨0,0⟩^2 + g ⟨0,1⟩^2) / ∑ i : Fin (n+2), (g ⟨i,0⟩^2 + g ⟨i,1⟩^2)) := by
  classical
  rw [haar_overlap_orbit x y hx hy, haar_entry_eq_gaussian_ratio]
  let I := (i : Fin (n+2)) × Fin 2
  let b := Pi.orthonormalBasis (fun _ : Fin (n+2) => Complex.orthonormalBasisOneI)
  let p (g : I → ℝ) := (g ⟨0,0⟩^2 + g ⟨0,1⟩^2) / ∑ i : Fin (n+2), (g ⟨i,0⟩^2 + g ⟨i,1⟩^2)
  have hp : Measurable p := by unfold p; fun_prop
  let g := fun z : StateSpace n => (b.repr z).ofLp
  have hg : Measurable g := by unfold g; fun_prop
  have hc (z : StateSpace n) (i : Fin (n+2)) :
      g z ⟨i,0⟩^2 + g z ⟨i,1⟩^2 = ‖z i‖^2 := by
    change ((Complex.orthonormalBasisOneI.repr (z i)) 0)^2 +
      ((Complex.orthonormalBasisOneI.repr (z i)) 1)^2 = _
    rw [Complex.orthonormalBasisOneI_repr_apply, Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  have heq : (fun z : StateSpace n => ‖z 0‖^2 / ‖z‖^2) = p ∘ g := by
    funext z
    dsimp only [Function.comp_apply, p]
    simp only [hc, PiLp.norm_sq_eq_of_L2]
  rw [heq, ← Measure.map_map hp hg]
  congr 1
  change ((stdGaussian (StateSpace n)).map (WithLp.ofLp ∘ b.repr)) = _
  rw [← Measure.map_map (by fun_prop) b.repr.continuous.measurable, stdGaussian_map,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- MGF of one half-squared standard real Gaussian. -/
theorem gaussian_half_square_mgf (t : ℝ) (ht : t < 1) :
    (∫ x : ℝ, Real.exp (t*x^2/2) ∂gaussianReal 0 1) = (Real.sqrt (1-t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
    mul_assoc, ← Real.exp_add]
  simp_rw [show ∀ x : ℝ, -x^2/2 + t*x^2/2 = -((1-t)/2)*x^2 by intro x; ring]
  rw [integral_const_mul, integral_gaussian]
  have hh : Real.pi / ((1-t)/2) = (2*Real.pi)/(1-t) := by field_simp
  rw [hh, Real.sqrt_div (by positivity)]
  field_simp

/-- The half-energy of m independent complex coordinate pairs has the
Gamma(m,1) MGF, including the Laplace-transform range t ≤ 0. -/
theorem gaussian_pair_energy_mgf (m : ℕ) (t : ℝ) (ht : t < 1) :
    (∫ g : ((_i : Fin m) × Fin 2) → ℝ, Real.exp (t*(∑ j, (g j)^2)/2)
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = (1-t)⁻¹ ^ m := by
  have E (g : ((_i : Fin m) × Fin 2) → ℝ) :
      t*(∑ j, (g j)^2)/2 = ∑ j, t*(g j)^2/2 := by rw [Finset.mul_sum, Finset.sum_div]
  simp_rw [E, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun _ (x : ℝ) => Real.exp (t*x^2/2))]
  simp only [gaussian_half_square_mgf t ht, Finset.prod_const, Finset.card_univ,
    Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  change (Real.sqrt (1-t))⁻¹ ^ (m*2) = _
  rw [mul_comm m 2, pow_mul, inv_pow, Real.sq_sqrt (by linarith)]

/-- Conditioning on the remaining Gaussian pairs reduces the ratio tail to
the exponential survival function of one half-energy. -/
theorem ratio_tail_of_exponential_head {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hm : Measurable X) (hX : ∀ ω, 0 ≤ X ω)
    (hexp : ∀ a : ℝ, 0 ≤ a → μ {ω | a < X ω} = ENNReal.ofReal (Real.exp (-a)))
    (m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) [SFinite μ] :
    let G := Measure.pi (fun _ : (_i : Fin m) × Fin 2 => gaussianReal 0 1)
    let S := fun g : ((_i : Fin m) × Fin 2) → ℝ => (∑ i, (g i)^2)/2
    μ.prod G {p | u < X p.1 / (X p.1 + S p.2)} = ENNReal.ofReal ((1-u)^m) := by
  intro G S
  have hS : Measurable S := by dsimp [S]; fun_prop
  have hpos (g) : 0 ≤ S g := by dsimp [S]; positivity
  let c := u/(1-u)
  have hc : 0 ≤ c := div_nonneg hu (by linarith)
  have hmset : MeasurableSet {p : Ω × (((_i : Fin m) × Fin 2) → ℝ) | u < X p.1 / (X p.1 + S p.2)} :=
    measurableSet_lt measurable_const ((hm.comp measurable_fst).div ((hm.comp measurable_fst).add (hS.comp measurable_snd)))
  rw [Measure.prod_apply_symm hmset]
  have heq (g) : μ ((fun x => (x,g)) ⁻¹' {p | u < X p.1 / (X p.1 + S p.2)}) =
      ENNReal.ofReal (Real.exp (-c * S g)) := by
    rw [neg_mul, ← hexp _ (mul_nonneg hc (hpos g))]
    apply congrArg μ
    ext x
    change (u < X x / (X x + S g)) ↔ c * S g < X x
    by_cases hz : X x + S g = 0
    · have h1 : X x = 0 := by linarith [hX x, hpos g]
      have h2 : S g = 0 := by linarith
      simp [h1, h2, hu.not_gt]
    have hp : 0 < X x + S g := lt_of_le_of_ne (add_nonneg (hX x) (hpos g)) (Ne.symm hz)
    rw [lt_div_iff₀ hp]
    dsimp [c]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 1-u)]
    constructor <;> intro h <;> linarith
  simp_rw [heq]
  have hi : Integrable (fun g => Real.exp (-c * S g)) G := by
    apply Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hpos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have he : ∀ g, -c * S g = (-c)*(∑ j, (g j)^2)/2 := fun g => by dsimp [S]; ring
  simp_rw [he]
  rw [gaussian_pair_energy_mgf m (-c) (by linarith)]
  have hc' : (1- -c)⁻¹ = 1-u := by
    have hd : 1-u ≠ 0 := by linarith
    calc
      _ = (((1-u)+u)/(1-u))⁻¹ := by rw [add_div, div_self hd, sub_neg_eq_add]
      _ = _ := by rw [sub_add_cancel, one_div, inv_inv]
  rw [hc']

end RemotePreparation
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace RemotePreparation

private theorem radial_tail (a : ℝ) (ha : 0 ≤ a) :
    (∫ r in Ioi (√(2*a)), r * exp (-(r^2/2))) = exp (-a) := by
  have hd (x : ℝ) : HasDerivAt (fun r : ℝ => -exp (-(r^2/2))) (x*exp (-(x^2/2))) x := by
    convert (((((hasDerivAt_id x).pow 2).div_const 2).neg).exp.neg) using 1 <;> first | rfl | (simp <;> ring)
  have hh : Tendsto (fun r : ℝ => r^2/2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hh' := (tendsto_exp_neg_atTop_nhds_zero.comp hh).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r)
    (fun r (hr : √(2*a) < r) => mul_nonneg ((sqrt_nonneg _).trans hr.le) (exp_pos _).le) hh'
  change _ = -0 - -exp (-((√(2*a))^2/2)) at h
  rw [Real.sq_sqrt (by positivity)] at h
  convert h using 1
  ring_nf

/-- Two independent standard normal coordinates have Exp(1) half-energy. -/
theorem gaussian_pair_survival (a : ℝ) (ha : 0 ≤ a) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | a < (p.1^2+p.2^2)/2} = ENNReal.ofReal (exp (-a)) := by
  let B := {p : ℝ × ℝ | a < (p.1^2+p.2^2)/2}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  let d := gaussianPDFReal 0 1
  have hd : Integrable (fun p : ℝ × ℝ => d p.1 * d p.2) volume :=
    (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)) B = _
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity
    (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), withDensity_apply _ hB]
  simp_rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  change (∫⁻ p in B, ENNReal.ofReal (d p.1 * d p.2) ∂volume) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hd.integrableOn (s := B)) (ae_of_all _ fun p =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
  apply congrArg ENNReal.ofReal
  change (∫ p in B, d p.1 * d p.2) = _
  rw [← integral_indicator hB, ← integral_comp_polarCoord_symm]
  let h (r : ℝ) := (Ioi (√(2*a))).indicator (fun v => v*exp (-(v^2/2))) r
  let c := (2*π)⁻¹
  have hpolar :
      (∫ p in polarCoord.target, p.1 • B.indicator (fun z => d z.1 * d z.2) (polarCoord.symm p)) =
      (∫ r in Ioi (0:ℝ), h r) * (∫ θ in Ioo (-π) π, c) := by
    rw [← setIntegral_prod_mul]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hs : (p.1*cos p.2)^2+(p.1*sin p.2)^2 = p.1^2 := by
      nlinarith [show p.1^2*(cos p.2^2 + sin p.2^2)=p.1^2 by rw [cos_sq_add_sin_sq, mul_one]]
    have he : polarCoord.symm p ∈ B ↔ √(2*a) < p.1 := by
      change a < ((p.1*cos p.2)^2+(p.1*sin p.2)^2)/2 ↔ _
      rw [hs, Real.sqrt_lt' hr]
      constructor <;> intro h <;> linarith
    change p.1 • B.indicator _ (polarCoord.symm p) = h p.1 * c
    by_cases hm : √(2*a) < p.1
    · rw [indicator_of_mem (he.mpr hm)]
      dsimp only [h]
      rw [indicator_of_mem (show p.1 ∈ Ioi (√(2*a)) from hm)]
      simp only [polarCoord_symm_apply, d, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
      have hE : exp (-(p.1*cos p.2)^2/2) * exp (-(p.1*sin p.2)^2/2) = exp (-(p.1^2/2)) := by
        rw [← exp_add]; congr 1; linarith
      have hC : (√(2*π))⁻¹ * (√(2*π))⁻¹ = c := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      linear_combination p.1 * (√(2*π))⁻¹ ^ 2 * hE + p.1 * exp (-(p.1^2/2)) * hC
    · rw [indicator_of_notMem (fun h => hm (he.mp h))]
      simp only [h, indicator_of_notMem (show p.1 ∉ Ioi (√(2*a)) from hm), smul_zero, zero_mul]
  rw [hpolar]
  have hh : (∫ r in Ioi (0:ℝ), h r) = exp (-a) := by
    dsimp only [h]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (sqrt_nonneg _))]
    exact radial_tail a ha
  rw [hh, integral_const]
  simp [c, Real.volume_real_Ioo_of_le (show -π ≤ π by linarith [pi_pos])]
  field_simp [pi_ne_zero]
  ring

end RemotePreparation
end
end

section
open MeasureTheory Real Set
namespace RemotePreparation

private lemma overlap_beta_mass (n : ℕ) (a : ℝ) (_ha : 0 ≤ a) (hb : a ≤ 1) :
    (∫⁻ x in Ioc a 1, ENNReal.ofReal (((n:ℝ)+1)*(1-x)^n) ∂volume) =
      ENNReal.ofReal ((1-a)^(n+1)) := by
  let f (x : ℝ) := ((n:ℝ)+1)*(1-x)^n
  have hf : Continuous f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  rw [← ofReal_integral_eq_lintegral_ofReal ((hf.intervalIntegrable a 1).1) hn,
    ← intervalIntegral.integral_of_le hb]
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => -(1-z)^(n+1)) (f x) x := by
    convert ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (n+1)).neg) using 1 <;> first | rfl | simp [f]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hf.intervalIntegrable ..)]
  simp

theorem overlapBetaLaw_survival (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    overlapBetaLaw n (Ioi u) = ENNReal.ofReal ((1-u)^(n+1)) := by
  rw [overlapBetaLaw, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have h : Ioi u ∩ Ioc (0:ℝ) 1 = Ioc u 1 := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, hu.trans_lt h.1,h.2⟩⟩
  rw [h]
  exact overlap_beta_mass n u hu hu'

instance (n : ℕ) : IsProbabilityMeasure (overlapBetaLaw n) := by
  constructor
  rw [overlapBetaLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    overlap_beta_mass n 0 le_rfl zero_le_one]
  simp

/-- A probability on the closed unit interval is determined by its strict
upper tails at thresholds in [0,1). -/
theorem eq_overlapBetaLaw_of_survival (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ u, 0 ≤ u → u < 1 → μ (Ioi u) = ENNReal.ofReal ((1-u)^(n+1)))
    (h1 : μ (Ioi 1) = 0) : μ = overlapBetaLaw n := by
  have eqtail (a : ℝ) : μ (Ioi a) = overlapBetaLaw n (Ioi a) := by
    by_cases ha : a < 0
    · have aux (ν : Measure ℝ) [IsProbabilityMeasure ν] (hzero : ν (Ioi 0) = 1) :
          ν (Ioi a) = 1 := by
        apply le_antisymm prob_le_one
        rw [← hzero]
        exact measure_mono (Ioi_subset_Ioi ha.le)
      rw [aux μ (by simpa using h 0 le_rfl zero_lt_one),
        aux _ (by simpa using overlapBetaLaw_survival n 0 le_rfl zero_le_one)]
    · by_cases hb : a < 1
      · rw [h a (le_of_not_gt ha) hb, overlapBetaLaw_survival n a (le_of_not_gt ha) hb.le]
      · have hs := Ioi_subset_Ioi (le_of_not_gt hb)
        rw [measure_mono_null hs h1, measure_mono_null hs (by simpa using overlapBetaLaw_survival n 1 zero_le_one le_rfl)]
  apply Measure.ext_of_Iic
  intro a
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), eqtail, measure_univ, measure_univ]

end RemotePreparation
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace RemotePreparation
private abbrev Ix (m : ℕ) := (_i : Fin m) × Fin 2

private def splitIndex (m : ℕ) : Fin 2 ⊕ Ix m ≃ Ix (m+1) where
  toFun := Sum.elim (fun j => ⟨0,j⟩) fun p => ⟨p.1.succ,p.2⟩
  invFun := fun ⟨i,j⟩ => Fin.cases (Sum.inl j) (fun k => Sum.inr ⟨k,j⟩) i
  left_inv := by rintro (j|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨i,j⟩; refine Fin.cases ?_ (fun k => ?_) i <;> rfl

private abbrev γ := gaussianReal 0 1
private abbrev block (m : ℕ) := Measure.pi (fun _ : Ix m => γ)
private def headEnergy (p : ℝ × ℝ) := (p.1^2+p.2^2)/2
private def restEnergy {m : ℕ} (g : Ix m → ℝ) := (∑ j, (g j)^2)/2
private def split (m : ℕ) (g : Ix (m+1) → ℝ) :
    (ℝ × ℝ) × (Ix m → ℝ) := ((g ⟨0,0⟩, g ⟨0,1⟩),fun j => g ⟨j.1.succ,j.2⟩)

private theorem split_preserving (m : ℕ) : MeasurePreserving (split m) (block (m+1))
    ((γ.prod γ).prod (block m)) := by
  let e := splitIndex m
  have hf := measurePreserving_arrowCongr' (fun _ : Ix (m+1) => γ)
    (fun _ : Fin 2 ⊕ Ix m => γ) e.symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)
  have hg := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Ix m => γ)
  have hh := (measurePreserving_finTwoArrow γ).prod (MeasurePreserving.id (block m))
  exact hh.comp (hg.comp hf)

private def ratio {m : ℕ} (g : Ix (m+1) → ℝ) :=
  (g ⟨0,0⟩^2+g ⟨0,1⟩^2) / ∑ i : Fin (m+1), (g ⟨i,0⟩^2+g ⟨i,1⟩^2)

private theorem ratio_split {m : ℕ} (g : Ix (m+1) → ℝ) :
    ratio g = headEnergy (split m g).1 / (headEnergy (split m g).1 + restEnergy (split m g).2) := by
  unfold ratio headEnergy restEnergy split
  simp only [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_succ (n := m)]
  generalize g ⟨0,0⟩^2+g ⟨0,1⟩^2 = a
  rw [← add_div, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem gaussian_ratio_law_of_head (n : ℕ)
    (ht : ∀ a : ℝ, 0 ≤ a → (γ.prod γ) {p | a < (p.1^2+p.2^2)/2} = ENNReal.ofReal (Real.exp (-a))) :
    (block (n+2)).map ratio = overlapBetaLaw n := by
  have hmeas : Measurable (ratio (m := n+1)) := by unfold ratio; fun_prop
  letI : IsProbabilityMeasure ((block (n+2)).map ratio) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply eq_overlapBetaLaw_of_survival
  · intro u hu hu'
    rw [Measure.map_apply hmeas measurableSet_Ioi]
    let B := {p : (ℝ × ℝ) × (Ix (n+1) → ℝ) | u < headEnergy p.1 / (headEnergy p.1 + restEnergy p.2)}
    have hB : MeasurableSet B := by exact measurableSet_lt measurable_const (by dsimp [headEnergy,restEnergy]; fun_prop)
    have he : ratio ⁻¹' Ioi u = split (n+1) ⁻¹' B := by
      ext g
      change u < ratio g ↔ u < _
      rw [ratio_split]
    rw [he, (split_preserving (n+1)).measure_preimage hB.nullMeasurableSet]
    exact ratio_tail_of_exponential_head (γ.prod γ) headEnergy (by unfold headEnergy; fun_prop)
      (by intro p; unfold headEnergy; positivity) ht _ u hu hu'
  · rw [Measure.map_apply hmeas measurableSet_Ioi]
    suffices (ratio (m := n+1) ⁻¹' Ioi 1) = ∅ by rw [this, measure_empty]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g
    change ¬ 1 < ratio g
    rw [ratio_split]
    apply not_lt_of_ge
    have hN : 0 ≤ headEnergy (split (n+1) g).1 := by unfold headEnergy; positivity
    have hS : 0 ≤ restEnergy (split (n+1) g).2 := by unfold restEnergy; positivity
    rcases (add_nonneg hN hS).eq_or_lt with h|h
    · rw [← h]; simp
    · apply (div_le_iff₀ h).mpr; linarith

end RemotePreparation
end
end

section
noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open Matrix

namespace WeylDepolarisation

variable {D : ℕ} [NeZero D]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem star_character (x : ZMod D) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem character_sum (t : ZMod D) :
    ∑ b : ZMod D, ZMod.stdAddChar (t*b) = if t = 0 then (D:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D h)

/-- The Weyl shift and phase operator in a basis labelled by the cyclic group. -/
def weyl (e : ι ≃ ZMod D) (a b : ZMod D) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if j = e.symm (e i + a) then ZMod.stdAddChar (e i * b) else 0

private theorem conjugate_entry (e : ι ≃ ZMod D) (a b : ZMod D) (A : Matrix ι ι ℂ)
    (i j : ι) :
    (weyl e a b * A * (weyl e a b)ᴴ) i j =
      ZMod.stdAddChar ((e i - e j)*b) * A (e.symm (e i+a)) (e.symm (e j+a)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weyl, Matrix.of_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_zero,
    mul_ite, mul_zero]
  rw [star_character]
  rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

theorem weyl_unitary (e : ι ≃ ZMod D) (a b : ZMod D) :
    weyl e a b ∈ Matrix.unitaryGroup ι ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  have h := conjugate_entry e a b (1:Matrix ι ι ℂ) i j
  rw [Matrix.mul_one] at h
  rw [Matrix.star_eq_conjTranspose, h, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i=j
  · simp [hij]
  · simp [hij]

/-- Exact cyclic Weyl twirl as an unnormalised sum, for arbitrary matrices. -/
theorem weyl_double_sum (e : ι ≃ ZMod D) (A : Matrix ι ι ℂ) :
    ∑ a : ZMod D, ∑ b : ZMod D, weyl e a b * A * (weyl e a b)ᴴ =
      ((D:ℂ) * A.trace) • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, conjugate_entry, ← Finset.sum_mul, character_sum,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i=j
  · subst j
    simp only [sub_self, ite_true, mul_one, ← Finset.mul_sum]
    congr 1
    let shift : ZMod D ≃ ι := (Equiv.addLeft (e i)).trans e.symm
    exact Fintype.sum_equiv shift _ _ (fun _ => rfl)
  · simp [sub_ne_zero.mpr (e.injective.ne hij), hij]

/-- An explicit family of dimension-squared unitaries, indexed by Fin (D²),
whose uniform twirl is the completely depolarising channel. -/
theorem exists_exact_family (D : ℕ) (hD : 0 < D) :
    ∃ U : Fin (D^2) → Matrix.unitaryGroup (Fin D) ℂ,
      ∀ A : Matrix (Fin D) (Fin D) ℂ,
        ((D^2 : ℕ) : ℂ)⁻¹ • (∑ k, (U k).val * A * (U k).valᴴ) =
        ((D:ℂ)⁻¹ * A.trace) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  let : NeZero D := ⟨hD.ne'⟩
  let e := (ZMod.finEquiv D).toEquiv
  let idx : Fin (D^2) ≃ ZMod D × ZMod D :=
    Fintype.equivOfCardEq (by simp [ZMod.card, pow_two])
  refine ⟨fun k => ⟨weyl e (idx k).1 (idx k).2, weyl_unitary ..⟩, ?_⟩
  intro A
  let f := fun k : ZMod D × ZMod D => weyl e k.1 k.2 * A * (weyl e k.1 k.2)ᴴ
  change _ • (∑ k, f (idx k)) = _
  rw [Equiv.sum_comp idx f, Fintype.sum_prod_type, show (∑ a, ∑ b, f (a,b)) = _ from weyl_double_sum e A,
    smul_smul]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hD.ne']

open scoped ComplexOrder MatrixOrder

/-- If the budget can afford D² unitaries, exact Weyl depolarisation gives
the Loewner bounds for every trace-one input, even without a positivity
assumption on the input. The budget B and error ε are real. -/
theorem randomisation_of_sq_le_budget (D : ℕ) (hD : 0 < D) (ε B : ℝ) (hε : 0 ≤ ε)
    (hB : (D:ℝ)^2 ≤ B) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ B ∧
      ∃ U : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        ∀ A : Matrix (Fin D) (Fin D) ℂ, A.trace = 1 →
          let M := (K:ℂ)⁻¹ • (∑ k, (U k).val * A * (U k).valᴴ)
          ((1 - (ε:ℂ))/(D:ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ M ∧
          M ≤ ((1 + (ε:ℂ))/(D:ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  obtain ⟨U,hU⟩ := exists_exact_family D hD
  refine ⟨D^2, pow_pos hD _, by exact_mod_cast hB, U, ?_⟩
  intro A hA
  dsimp only
  rw [hU, hA, mul_one, Matrix.le_iff, Matrix.le_iff, ← sub_smul, ← sub_smul]
  have hpos : (0:ℂ) ≤ (ε:ℂ)/(D:ℂ) := by
    exact_mod_cast (div_nonneg hε (by positivity : (0:ℝ) ≤ D))
  have hPSD : (((ε:ℂ)/(D:ℂ)) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hpos
  constructor
  · rw [show (D:ℂ)⁻¹ - (1-(ε:ℂ))/D = ε/D by ring]
    exact hPSD
  · rw [show (1+(ε:ℂ))/D - (D:ℂ)⁻¹ = ε/D by ring]
    exact hPSD

end WeylDepolarisation
end
end

section
open MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder

namespace RemotePreparation

/-- Squared Haar overlaps in complex dimension n+2 have the Beta(1,n+1) law. -/
theorem haar_overlap_beta (n : ℕ) (x y : StateSpace n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (unitaryHaar n).map (overlapEntry x y) = overlapBetaLaw n :=
  (haar_overlap_eq_product_gaussian n x y hx hy).trans
    (gaussian_ratio_law_of_head n gaussian_pair_survival)

/-- Approximate universal randomisation, with the base-two sample budget
and the simultaneous Loewner bounds for all density matrices. -/
theorem approximate_universal_randomisation (D : ℕ) (hD : 0 < D)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ (10/ε)^2 * D * Real.logb 2 (20*D/ε) ∧
      ∃ W : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        ∀ A : Matrix (Fin D) (Fin D) ℂ, A.PosSemidef → A.trace = 1 →
          let B := (K:ℂ)⁻¹ • ∑ i, (W i).val * A * (W i).valᴴ
          ((1-(ε:ℂ))/D) • 1 ≤ B ∧ B ≤ ((1+(ε:ℂ))/D) • 1 := by
  match D with
  | 0 => omega
  | 1 =>
    obtain ⟨k, hk, hb, _⟩ := net_budget 1 (by decide) ε he he'
    have h1 : ((1:ℕ):ℝ)^2 ≤ (k:ℝ) := by norm_num; exact_mod_cast hk
    obtain ⟨K,hK,hbudget,W,hW⟩ := WeylDepolarisation.randomisation_of_sq_le_budget
      1 (by decide) ε _ he.le (h1.trans hb)
    exact ⟨K,hK,hbudget,W,fun A _ ht => hW A ht⟩
  | n+2 =>
    apply density_randomisation_of_single_sample_law n (unitaryHaar n)
      (fun A => (Unitary.linearIsometryEquiv A).toLinearIsometry) _ ε he he'
    intro x y hx hy
    exact ⟨measurable_overlapEntry _ _, haar_overlap_beta _ x y hx hy⟩

end RemotePreparation
end

open QAlgorithms.Papers.Independent.Intakenext100.P54
open scoped MatrixOrder ComplexOrder

private theorem randomising_family (D : ℕ) (hD : 0 < D) (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ randomisingBound D eps ∧
      ∃ U : Fin K → Matrix.unitaryGroup (Fin D) ℂ, Randomising U eps := by
  obtain ⟨K, hk, hb, U, hU⟩ := RemotePreparation.approximate_universal_randomisation D hD eps heps hepsOne
  refine ⟨K, hk, hb, U, ?_⟩
  intro A hA
  have h := hU A hA.1 hA.2
  simpa only [Matrix.le_iff, randomise, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast] using h
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

namespace RemotePreparationPi

theorem branches_of_randomising {D K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) {eps : ℝ} (he : 0 < eps)
    (hU : Randomising U eps) (psi : RSPVector (Fin D)) :
    IsPOVM (piEffect U eps psi) ∧
      (∀ k, piBranch U eps psi (some k) =
        ((1 / ((K : ℝ) * (1 + eps)) : ℝ) : ℂ) • pureDensity psi.val) ∧
      (piBranch U eps psi none).trace.re = eps / (1 + eps) ∧ eps / (1 + eps) ≤ eps := by
  let R := pureDensity psi.val
  let B := bar R
  let c : ℂ := D / (K * (1 + (eps : ℂ)))
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hep : (0:ℝ) < 1 + eps := by linarith
  have h1 : (1+(eps:ℂ)) ≠ 0 := by exact_mod_cast hep.ne'
  have hr : R.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (psi.val : Fin D → ℂ)
  have ht : R.trace = 1 := by
    calc
      R.trace = inner ℂ psi.val psi.val := by rw [PiLp.inner_apply]; rfl
      _ = (‖psi.val‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
      _ = 1 := by rw [psi.property]; norm_num
  have hb : B = R.transpose := by
    ext i j
    simp [B, R, pureDensity, bar, mul_comm]
  have hB : IsDensityMatrix B := ⟨hb ▸ Matrix.posSemidef_transpose_iff.mpr hr, by rw [hb, trace_transpose, ht]⟩
  have hc : (0:ℂ) ≤ c := by
    dsimp [c]
    exact_mod_cast (show 0 ≤ (D:ℝ) / (K * (1+eps)) by positivity)
  let A (k : Fin K) := (U k).val * B * (U k).valᴴ
  have hA (k) : (A k).PosSemidef := hB.1.mul_mul_conjTranspose_same _
  have hgood (k) : piGood U eps psi k = c • A k := rfl
  have huc (k) : (U k).valᴴ * (U k).val = 1 := Matrix.UnitaryGroup.star_mul_self _
  have hTrA (k) : (A k).trace = 1 := by
    dsimp only [A]
    rw [trace_mul_cycle, huc, one_mul, hB.2]
  have hscale : (0:ℂ) ≤ (D:ℂ)/(1+(eps:ℂ)) := by
    exact_mod_cast (show 0 ≤ (D:ℝ)/(1+eps) by positivity)
  have hfail : (piEffect U eps psi none).PosSemidef := by
    have h := ((hU B hB).2).smul hscale
    simp only [randomise, smul_sub, smul_smul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one] at h
    change (1 - ∑ k, c • A k).PosSemidef
    rw [← Finset.smul_sum]
    have hs : ((D:ℂ)/(1+(eps:ℂ))) * ((1+(eps:ℂ))/D) = 1 := by field_simp
    have hs' : ((D:ℂ)/(1+(eps:ℂ))) * (K:ℂ)⁻¹ = c := by dsimp [c]; field_simp
    simpa only [hs, one_smul, hs'] using h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, (div_le_iff₀ hep).mpr (by nlinarith [sq_nonneg eps])⟩
  · rintro (_|k)
    · exact hfail
    · exact (hA k).smul hc
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  · intro k
    change (U k).valᵀ * ((D:ℂ)⁻¹ • (c • A k)ᵀ) * (U k).valᵀᴴ = _
    have hu : (U k).valᵀ * (U k).valᴴᵀ = 1 := by rw [← transpose_mul, huc, transpose_one]
    have hmat : (U k).valᵀ * (A k)ᵀ * (U k).valᵀᴴ = R := by
      dsimp only [A]
      rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc, hu, one_mul,
        Matrix.mul_assoc, conjTranspose_transpose_eq_transpose_conjTranspose, hu, mul_one, hb, transpose_transpose]
    rw [transpose_smul, smul_smul, Matrix.mul_smul, Matrix.smul_mul, hmat]
    congr 1
    push_cast
    dsimp [c]
    field_simp
  · have hsum : (∑ k, piGood U eps psi k).trace = (K:ℂ)*c := by
      rw [Matrix.trace_sum]
      simp [hgood, trace_smul, hTrA, nsmul_eq_mul]
    change (((D:ℂ)⁻¹ • (1 - ∑ k, piGood U eps psi k)ᵀ).trace).re = _
    rw [trace_smul, trace_transpose, trace_sub, trace_one, hsum, Fintype.card_fin, smul_eq_mul]
    have hx : (D:ℂ)⁻¹ * (D - K*c) = ((eps/(1+eps) : ℝ) : ℂ) := by
      push_cast
      dsimp [c]
      field_simp
      <;> ring
    rw [hx, Complex.ofReal_re]
end RemotePreparationPi

private theorem finite_pi_for_corner (D : ℕ) (hD : 0 < D)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ randomisingBound D eps ∧
      Real.logb 2 (K + 1 : ℝ) ≤ Real.logb 2 (randomisingBound D eps + 1) ∧
      ∃ U : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        Randomising U eps ∧ ∀ psi : RSPVector (Fin D),
          IsPOVM (piEffect U eps psi) ∧
          (∀ k, piBranch U eps psi (some k) =
            ((1 / ((K : ℝ) * (1 + eps)) : ℝ) : ℂ) • pureDensity psi.val) ∧
          (piBranch U eps psi none).trace.re = eps / (1 + eps) ∧
          eps / (1 + eps) ≤ eps := by
  obtain ⟨K, hk, hb, U, hU⟩ := randomising_family D hD eps heps hepsOne
  refine ⟨K, hk, hb, ?_, U, hU, ?_⟩
  · exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  · exact RemotePreparationPi.branches_of_randomising hD hk U heps hU


noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix Filter

namespace RemotePreparationCorner

/-- The decoder conjugates by the transpose of the announced unitary.
The extra message leaves the steered state unchanged. -/
private def decode {K D : ℕ} (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) :
    Option (Fin K) → Superop (Fin D) (Fin D)
  | none => id
  | some k => conjSuperop (U k).val.transpose

private theorem decoder_channel {K D : ℕ} (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ)
    (o : Option (Fin K)) : IsChannel (decode U o) := by
  cases o with
  | none => exact ⟨1, fun _ => 1, by simp [IsKrausFamily], fun X => by simp [decode, krausApply]⟩
  | some k =>
    have hu : (U k).val * (U k).valᴴ = 1 := (U k).property.2
    refine ⟨1, fun _ => (U k).val.transpose, ?_, fun X => by simp [decode, conjSuperop, krausApply]⟩
    simpa only [IsKrausFamily, Fin.sum_univ_one, conjTranspose_transpose_eq_transpose_conjTranspose,
      ← transpose_mul, hu, transpose_one]

/-- Build a single code for all input states. Label zero records the common failure event. -/
theorem code_of_pi {D K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) (η : ℝ) (hη : 0 < η)
    (hpi : ∀ psi : RSPVector (Fin D), IsPOVM (piEffect U η psi) ∧
      ∀ k, piBranch U η psi (some k) =
        ((1 / ((K : ℝ) * (1 + η)) : ℝ) : ℂ) • pureDensity psi.val) :
    ∃ P : RSPCode (RSPVector (Fin D)) (Fin D),
      P.S = D ∧ P.K = K+1 ∧ P.ExactWithError η := by
  classical
  let e := finSuccEquiv K
  let P : RSPCode (RSPVector (Fin D)) (Fin D) :=
    { S := D, Spos := hD, K := K+1, Kpos := by omega
      effect := fun psi j => piEffect U η psi (e j)
      povm := fun psi => ⟨fun j => (hpi psi).1.1 (e j),
        (e.sum_comp (piEffect U η psi)).trans (hpi psi).1.2⟩
      decoder := fun j => decode U (e j)
      channel := fun j => decoder_channel U (e j) }
  refine ⟨P, rfl, rfl, Finset.univ.map (Fin.succEmb K), ?_⟩
  intro psi
  let c : ℝ := 1 / ((K:ℝ)*(1+η))
  have hb (k : Fin K) : P.branch psi k.succ = (c:ℂ) • pureDensity psi.val := by
    change decode U (finSuccEquiv K k.succ) (_ • (piEffect U η psi (finSuccEquiv K k.succ)).transpose) = _
    rw [finSuccEquiv_succ]
    exact (hpi psi).2 k
  have ht : (pureDensity psi.val).trace = 1 := by
    calc
      _ = inner ℂ psi.val psi.val := by rw [PiLp.inner_apply]; rfl
      _ = (‖psi.val‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
      _ = 1 := by rw [psi.property]; norm_num
  have htr (k : Fin K) : (P.branch psi k.succ).trace.re = c := by
    rw [hb, trace_smul, ht, smul_eq_mul, mul_one, Complex.ofReal_re]
  constructor
  · intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact (hb k).trans (by rw [show (P.branch psi ((Fin.succEmb K) k)).trace.re = c from htr k])
  · rw [Finset.sum_map]
    change 1 - η ≤ ∑ k : Fin K, (P.branch psi k.succ).trace.re
    simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [c]
    have hk : (0:ℝ) < K := by exact_mod_cast hK
    rw [show (K:ℝ) * (1 / ((K:ℝ)*(1+η))) = 1/(1+η) by field_simp]
    apply (le_div_iff₀ (by linarith : 0 < 1+η)).mpr
    nlinarith [sq_nonneg η]

/-- The support bound, with one additional message, fits every fixed
positive rate slack once the dimension is sufficiently large. -/
theorem eventual_support_bound (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, randomisingBound D η + 1 ≤ (D:ℝ) ^ (1+δ) := by
  let a := 20 / η
  let C := (10/η)^2 / Real.log 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim : Tendsto (fun x : ℝ => (C * Real.log a + 1) / x^δ + C * (Real.log x / x^δ))
      atTop (nhds 0) := by
    have h₁ := (tendsto_const_nhds (x := C * Real.log a + 1)).div_atTop (tendsto_rpow_atTop hδ)
    have h₂ := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.const_mul C
    simpa using h₁.add h₂
  have hev := (hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hev, Filter.eventually_ge_atTop (1:ℕ)] with D hd hD
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hd0 : (0:ℝ) < D := by linarith
  have hdδ : (0:ℝ) < (D:ℝ)^δ := Real.rpow_pos_of_pos hd0 _
  change (C * Real.log a + 1) / (D:ℝ)^δ + C * (Real.log D / (D:ℝ)^δ) < 1 at hd
  have haux : C * (Real.log a + Real.log D) + 1 ≤ (D:ℝ)^δ := by
    field_simp [hdδ.ne'] at hd
    linarith
  have heq : randomisingBound D η = (D:ℝ) * (C * (Real.log a + Real.log D)) := by
    unfold randomisingBound Real.logb
    rw [show (20:ℝ)*D/η = a*D by dsimp [a]; ring, Real.log_mul ha.ne' hd0.ne']
    dsimp [C]; ring
  rw [heq, Real.rpow_add hd0, Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left haux hd0.le]

end RemotePreparationCorner

end

theorem universal_corner_code :
    ∀ eps : ℝ, 0 < eps → ∀ delta : ℝ, 0 < delta →
      ∃ Dzero : ℕ, 2 ≤ Dzero ∧ ∀ D ≥ Dzero,
        ∃ P : RSPCode (RSPVector (Fin D)) (Fin D),
          P.S = D ∧ Real.logb 2 P.K ≤ (1 + delta) * Real.logb 2 D ∧
          P.ExactWithError eps := by
  intro eps he delta hd
  let η := min eps 1
  have hη : 0 < η := lt_min he zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (RemotePreparationCorner.eventual_support_bound η delta hη hd)
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro D hD
  have hpos : 0 < D := by omega
  obtain ⟨K, hk, hb, _, U, _, hpi⟩ := finite_pi_for_corner D hpos η hη (min_le_right _ _)
  obtain ⟨P, hs, hm, good, hgood⟩ := RemotePreparationCorner.code_of_pi hpos hk U η hη
    (fun psi => ⟨(hpi psi).1, (hpi psi).2.1⟩)
  refine ⟨P, hs, ?_, good, ?_⟩
  · rw [hm, Nat.cast_add, Nat.cast_one, ← Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast hpos)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact (add_le_add hb (le_refl (1:ℝ))).trans (hN D (by omega))
  · intro psi
    exact ⟨(hgood psi).1, (sub_le_sub_left (min_le_left eps 1) 1).trans (hgood psi).2⟩

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
open scoped ENNReal Matrix.Norms.L2Operator
namespace AuxAttainment
private abbrev Dist (m : ℕ) := stdSimplex ℝ (Fin m)
private abbrev Space (m : ℕ) := (Fin m → ℝ) × ℝ × ℝ
private abbrev States (m d : ℕ) := Fin m → Matrix (Fin d) (Fin d) ℂ
private def mix {m d} (ρ : States m d) (q : Dist m) := ∑ i, (q.val i : ℂ) • ρ i
private def point {m d} (ρ : States m d) (q : Dist m) : Space m :=
  (q.val, classicalEntropy q.val, vnEntropy (mix ρ q))
private def moment {m d} (ρ : States m d) (k : ℕ) (z : Dist k × (Fin k → Dist m)) : Space m :=
  ∑ j, z.1.val j • point ρ (z.2 j)
private def hull {m d} (ρ : States m d) := convexHull ℝ (Set.range (point ρ))

-- The posterior coordinates sum to one, saving one affine dimension.
private theorem small {m d} (ρ : States m d) {v : Space m} (hv : v ∈ hull ρ) :
    ∃ k ≤ m+2, ∃ z, moment ρ k z = v := by
  classical
  obtain ⟨I,inst,f,w,hs,hi,hw,hw1,he⟩ := eq_pos_convex_span_of_mem_convexHull hv
  let _ := inst
  let e := Fintype.equivFin I
  have hf (i : I) : ∃ q, point ρ q = f i := hs ⟨i,rfl⟩
  choose q hq using hf
  let L : Space m →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i, z.1 i
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => (Finset.mul_sum ..).symm }
  have one (i : I) : L (f i) = 1 := by rw [← hq i]; exact (q i).property.2
  have sub : vectorSpan ℝ (Set.range f) ≤ LinearMap.ker L := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change L (f i-f j) = 0
    rw [map_sub,one,one,sub_self]
  have sne : vectorSpan ℝ (Set.range f) ≠ ⊤ := by
    intro h
    have i : Nonempty I := by
      by_contra! hi'
      haveI : IsEmpty I := hi'
      simp at hw1
    obtain ⟨i⟩ := i
    have hz : L (f i) = 0 := sub (h ▸ Submodule.mem_top)
    linarith [one i]
  have hcard := hi.card_le_finrank_succ
  have hlt := Submodule.finrank_lt sne
  have hdim : Module.finrank ℝ (Space m) = m+2 := by simp [Space,Module.finrank_prod]
  refine ⟨Fintype.card I,hcard.trans (Nat.succ_le_of_lt (hlt.trans_eq hdim)),⟨⟨fun j => w (e.symm j),fun _ => (hw _).le, (e.symm.sum_comp w).trans hw1⟩,fun j => q (e.symm j)⟩,?_⟩
  unfold moment
  simp_rw [hq]
  exact (e.symm.sum_comp (fun i => w i • f i)).trans he

private theorem in_hull {m d k} (ρ : States m d) (z : Dist k × (Fin k → Dist m)) :
    moment ρ k z ∈ hull ρ :=
  (convex_convexHull ℝ _).sum_mem (fun j _ => z.1.property.1 j) z.1.property.2
    (fun j _ => subset_convexHull ℝ _ ⟨z.2 j,rfl⟩)

private theorem cont_entropy {X : Type*} [TopologicalSpace X] {d : ℕ}
    (A : X → Matrix (Fin d) (Fin d) ℂ) (hc : Continuous A) (hh : ∀ x, (A x).IsHermitian) :
    Continuous (fun x => vnEntropy (A x)) := by
  have hf : Continuous (fun x : ℝ => x * Real.logb 2 x) := by
    simpa [Real.logb,mul_div_assoc] using Real.continuous_mul_log.div_const (Real.log 2)
  have h := hc.cfc_of_mem_nhdsSet (s := Set.univ) (fun x : ℝ => x * Real.logb 2 x)
    (by simp) (fun x => hh x) hf.continuousOn
  unfold vnEntropy
  fun_prop

private theorem compact_hull {m d} (ρ : States m d) (hρ : ∀ i, (ρ i).IsHermitian) : IsCompact (hull ρ) := by
  have hg : Continuous (point ρ) := by
    apply Continuous.prodMk continuous_subtype_val
    apply Continuous.prodMk
    · apply cont_entropy
      · apply Continuous.matrix_diagonal
        apply continuous_pi; intro i
        exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
      · intro q; exact isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
    · apply cont_entropy
      · unfold mix; apply continuous_finsetSum; intro i _
        exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)).smul continuous_const
      · intro q
        apply isSelfAdjoint_sum
        intro i _
        exact (hρ i).smul (by simp [IsSelfAdjoint])
  have h (k) : Continuous (moment ρ k) := by
    unfold moment; apply continuous_finsetSum; intro j _
    exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).smul (hg.comp ((continuous_apply j).comp continuous_snd))
  have he : hull ρ = ⋃ k ∈ Finset.range (m+3), Set.range (moment ρ k) := by
    ext v
    simp only [Set.mem_iUnion,Finset.mem_range,Set.mem_range,exists_prop]
    constructor
    · intro hv; obtain ⟨k,hk,z,hz⟩ := small ρ hv; exact ⟨k,by omega,z,hz⟩
    · rintro ⟨k,_,z,rfl⟩; exact in_hull ρ z
  rw [he]
  exact (Finset.range _).finite_toSet.isCompact_biUnion (fun k _ => isCompact_range (h k))

private theorem first {m d k} (ρ : States m d) (w : Dist k) (q : Fin k → Dist m) (i) :
    (moment ρ k (w,q)).1 i = ∑ j, w.val j * (q j).val i := by
  simp [moment,point,Prod.fst_sum,Finset.sum_apply]

private theorem joint_features {m d k} (p : Dist m) (ρ : States m d) (c : AuxChannel m k)
    (w : Dist k) (q : Fin k → Dist m)
    (joint : ∀ i j, p.val i * c.prob i j = w.val j * (q j).val i) :
    (moment ρ k (w,q)).1 = p.val ∧
    auxiliaryBobEntropy p.val ρ c = (moment ρ k (w,q)).2.2 ∧
    labelBobAuxInfo p.val ρ c = classicalEntropy p.val - (moment ρ k (w,q)).2.1 +
      (moment ρ k (w,q)).2.2 - ∑ i, p.val i * vnEntropy (ρ i) := by
  have weight (j) : auxWeight p.val c j = w.val j := by
    simp [auxWeight,joint,← Finset.mul_sum,(q j).property.2]
  have post (j) (h : w.val j ≠ 0) (i) :
      p.val i*c.prob i j / auxWeight p.val c j = (q j).val i := by rw [weight,joint]; field_simp
  have bob : auxiliaryBobEntropy p.val ρ c = (moment ρ k (w,q)).2.2 := by
    simp only [auxiliaryBobEntropy,moment,Prod.snd_sum,Prod.snd_smul,point,smul_eq_mul]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : w.val j = 0
    · simp [weight,h]
    · simp only [conditionalBob,weight,if_neg h,mix]
      congr 2
      apply Finset.sum_congr rfl; intro i _
      rw [joint,mul_div_cancel_left₀ _ h]
  refine ⟨?_,bob,?_⟩
  · ext i
    rw [first]; simp_rw [← joint]; rw [← Finset.mul_sum,c.total,mul_one]
  · unfold labelBobAuxInfo labelAuxInfo
    rw [bob]
    congr 3
    simp only [moment,Prod.fst_sum,Prod.snd_sum,Prod.fst_smul,Prod.snd_smul,point,smul_eq_mul]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : w.val j = 0
    · simp [weight,h]
    · rw [show (fun i => p.val i*c.prob i j/auxWeight p.val c j) = (q j).val from funext (post j h),weight]; rfl

private theorem from_channel {m d k} (p : Dist m) (ρ : States m d) (c : AuxChannel m k) :
    ∃ v ∈ hull ρ, v.1 = p.val ∧ auxiliaryBobEntropy p.val ρ c = v.2.2 ∧
      labelBobAuxInfo p.val ρ c = classicalEntropy p.val - v.2.1 + v.2.2 -
        ∑ i, p.val i * vnEntropy (ρ i) := by
  classical
  let w := auxWeight p.val c
  have hnon (i j) : 0 ≤ p.val i * c.prob i j := mul_nonneg (p.property.1 _) (c.nonneg _ _)
  let W : Dist k := ⟨w,fun _ => Finset.sum_nonneg (fun i _ => hnon i _),by
    unfold w auxWeight; rw [Finset.sum_comm]; simp [← Finset.mul_sum,c.total,p.property.2]⟩
  let q (j : Fin k) : Dist m := if h : w j = 0 then p else
    ⟨fun i => p.val i * c.prob i j / w j,fun i => div_nonneg (hnon i j) (W.property.1 j),
      by rw [← Finset.sum_div]; exact div_self h⟩
  refine ⟨_,in_hull ρ (W,q), joint_features p ρ c W q ?_⟩
  intro i j
  by_cases h : w j = 0
  · have le : p.val i * c.prob i j ≤ w j := Finset.single_le_sum (fun l _ => hnon l j) (Finset.mem_univ i)
    simpa [W,h] using le_antisymm (le.trans_eq h) (hnon i j)
  · simp [W,q,h]; field_simp

private theorem to_channel {m d k} (p : Dist m) (ρ : States m d) (w : Dist k)
    (q : Fin k → Dist m) (h : (moment ρ k (w,q)).1 = p.val) :
    ∃ c : AuxChannel m k, auxiliaryBobEntropy p.val ρ c = (moment ρ k (w,q)).2.2 ∧
      labelBobAuxInfo p.val ρ c = classicalEntropy p.val - (moment ρ k (w,q)).2.1 +
        (moment ρ k (w,q)).2.2 - ∑ i, p.val i * vnEntropy (ρ i) := by
  classical
  have mass (i) : ∑ j, w.val j * (q j).val i = p.val i := (first ρ w q i).symm.trans (congrFun h i)
  have hnon (i j) : 0 ≤ w.val j * (q j).val i := mul_nonneg (w.property.1 _) ((q j).property.1 _)
  let c : AuxChannel m k :=
    { prob := fun i j => if p.val i = 0 then w.val j else w.val j * (q j).val i / p.val i
      nonneg := fun i j => by split <;> first | exact w.property.1 j | exact div_nonneg (hnon i j) (p.property.1 i)
      total := fun i => by
        by_cases hz : p.val i = 0
        · simpa [hz] using w.property.2
        · simp [hz,← Finset.sum_div,mass] }
  refine ⟨c,(joint_features p ρ c w q ?_).2⟩
  intro i j
  by_cases hz : p.val i = 0
  · have le := Finset.single_le_sum (fun l _ => hnon i l) (Finset.mem_univ j)
    simpa [c,hz] using le_antisymm (hnon i j) (le.trans ((mass i).trans hz).le)
  · simp [c,hz]; field_simp


/-- Linear lower bounds on the posterior entropy expression, tested at the prior. -/
def posteriorTests {m d : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (R e : ℝ) : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ (L : (Fin m → ℝ) →ₗ[ℝ] ℝ) (t : ℝ),
    (∀ q : stdSimplex ℝ (Fin m), t + L q.val ≤
      a * (classicalEntropy p - ∑ i, p i * vnEntropy (ρ i) - classicalEntropy q.val) +
      (a+b) * vnEntropy (∑ i, (q.val i : ℂ) • ρ i)) →
    t + L p ≤ a*R+b*e

/-- Exact separation of the finite-auxiliary tradeoff, including its boundary. -/
theorem bounded_channel_iff_posteriorTests {m d : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ i, (ρ i).IsHermitian) (R e : ℝ) :
    (∃ k ≤ m+2, ∃ c : AuxChannel m k, labelBobAuxInfo p ρ c ≤ R ∧
      auxiliaryBobEntropy p ρ c ≤ e) ↔ posteriorTests p ρ R e := by
  let prior : Dist m := ⟨p,hp,hs⟩
  let H := classicalEntropy p - ∑ i, p i * vnEntropy (ρ i)
  let box : Set (Space m) := {z | z.1 = p ∧ z.2.2-z.2.1 ≤ R-H ∧ z.2.2 ≤ e}
  constructor
  · rintro ⟨k,_,c,hr,he⟩ a b ha hb L t htest
    obtain ⟨z,hz,hp',hs',hr'⟩ := from_channel prior ρ c
    let F : Space m →ₗ[ℝ] ℝ :=
      { toFun := fun v => -L v.1 - a*v.2.1 + (a+b)*v.2.2
        map_add' := by intro x y; simp; ring
        map_smul' := by intro r x; simp; ring }
    have inc : hull ρ ⊆ {v | t-a*H ≤ F v} := by
      apply convexHull_min
      · rintro _ ⟨q,rfl⟩
        change t-a*H ≤ -L q.val - a*classicalEntropy q.val + (a+b)*vnEntropy (mix ρ q)
        have hq := htest q
        change t+L q.val ≤ a*(H-classicalEntropy q.val)+(a+b)*vnEntropy (mix ρ q) at hq
        linarith
      · exact convex_halfSpace_ge F.isLinear _
    have hz' := inc hz
    change t-a*H ≤ -L z.1-a*z.2.1+(a+b)*z.2.2 at hz'
    change z.1 = p at hp'
    rw [hp'] at hz'
    have h1 : H-z.2.1+z.2.2 ≤ R := by dsimp [H]; linarith
    have h2 : z.2.2 ≤ e := hs'.ge.trans he
    linarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb]
  · intro tests
    by_contra hno
    have disj : Disjoint box (hull ρ) := by
      apply Set.disjoint_left.mpr
      intro z ⟨hfix,hR,he⟩ hz
      obtain ⟨k,hk,⟨w,q⟩,hrep⟩ := small ρ hz
      obtain ⟨c,hc,hi⟩ := to_channel prior ρ w q ((congrArg Prod.fst hrep).trans hfix)
      rw [hrep] at hc hi
      apply hno
      refine ⟨k,hk,c,?_,hc.trans_le he⟩
      change labelBobAuxInfo p ρ c = classicalEntropy p - z.2.1 + z.2.2 -
        ∑ i, p i * vnEntropy (ρ i) at hi
      dsimp [H] at hR
      linarith
    have closed : IsClosed box :=
      (isClosed_eq continuous_fst continuous_const).inter
        ((isClosed_le (show Continuous (fun z : Space m => z.2.2-z.2.1) by fun_prop) continuous_const).inter
          (isClosed_le (show Continuous (fun z : Space m => z.2.2) by fun_prop) continuous_const))
    have convex : Convex ℝ box := by
      intro x hx y hy a b ha hb hab
      obtain ⟨hx1,hx2,hx3⟩ := hx
      obtain ⟨hy1,hy2,hy3⟩ := hy
      change a • x.1 + b • y.1 = p ∧ a*x.2.2+b*y.2.2-(a*x.2.1+b*y.2.1) ≤ R-H ∧
        a*x.2.2+b*y.2.2 ≤ e
      refine ⟨by rw [hx1,hy1,← add_smul,hab,one_smul],?_,?_⟩
      · nlinarith only [mul_le_mul_of_nonneg_left hx2 ha,mul_le_mul_of_nonneg_left hy2 hb,
          congrArg (fun s : ℝ => s*(R-H)) hab]
      · nlinarith only [mul_le_mul_of_nonneg_left hx3 ha,mul_le_mul_of_nonneg_left hy3 hb,
          congrArg (fun s : ℝ => s*e) hab]
    obtain ⟨f,u,v,hlo,huv,hhi⟩ := geometric_hahn_banach_closed_compact convex closed
      (convex_convexHull ℝ _) (compact_hull ρ hρ) disj
    let G : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => f (x,0,0)
        map_add' := by intro x y; simpa using f.map_add (x,0,0) (y,0,0)
        map_smul' := by intro r x; simpa using f.map_smul r (x,0,0) }
    let c := f (0,1,0)
    let s := f (0,0,1)
    have expand (x : Fin m → ℝ) (y z : ℝ) : f (x,y,z) = G x + y*c + z*s := by
      have eq : (x,y,z) = ((x,0,0) : Space m) + y • (0,1,0) + z • (0,0,1) := by
        ext <;> simp
      rw [eq,map_add,map_add,map_smul,map_smul]
      rfl
    have bound (r h : ℝ) (hr : r ≤ R) (hh : h ≤ e) :
        G p + (H+h-r)*c + h*s < u := by
      rw [← expand]
      apply hlo
      exact ⟨rfl,by linarith,hh⟩
    have center := bound R e le_rfl le_rfl
    let B := G p + (H+e-R)*c + e*s
    have gap : 0 < u-B := by dsimp [B]; linarith
    have hc : 0 ≤ -c := by
      by_contra! hn
      have pos : 0 < c := by linarith
      let D := (u-B)/c
      have hd : 0 ≤ D := (div_pos gap pos).le
      have hval : D*c = u-B := div_mul_cancel₀ _ pos.ne'
      have hlt := bound (R-D) e (by linarith) le_rfl
      dsimp [B] at hval
      linarith
    have hb : 0 ≤ c+s := by
      by_contra! hn
      have pos : 0 < -(c+s) := by linarith
      let D := (u-B)/(-(c+s))
      have hd : 0 ≤ D := (div_pos gap pos).le
      have hval : D*(-(c+s)) = u-B := div_mul_cancel₀ _ pos.ne'
      have hlt := bound R (e-D) le_rfl (by linarith)
      dsimp [B] at hval
      linarith
    have test := tests (-c) (c+s) hc hb (-G) (v+(-c)*H) (by
      intro q
      have h := hhi (point ρ q) (subset_convexHull ℝ _ ⟨q,rfl⟩)
      change v < f (q.val,classicalEntropy q.val,vnEntropy (mix ρ q)) at h
      rw [expand] at h
      change v+(-c)*H + -G q.val ≤ (-c)*(H-classicalEntropy q.val) +
        (-c+(c+s))*vnEntropy (mix ρ q)
      linarith)
    change v+(-c)*H + -G p ≤ (-c)*R + (c+s)*e at test
    linarith

/-- A single slope in [0,1] and an affine minorant of S(B_q) − θ H(q) suffice. -/
def entropyTests {m d : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (R e : ℝ) : Prop :=
  ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ (L : (Fin m → ℝ) →ₗ[ℝ] ℝ) (t : ℝ),
    (∀ q : stdSimplex ℝ (Fin m), t + L q.val ≤
      vnEntropy (∑ i, (q.val i : ℂ) • ρ i) - θ*classicalEntropy q.val) →
    t + L p + θ*(classicalEntropy p - ∑ i, p i * vnEntropy (ρ i)) ≤ θ*R+(1-θ)*e

theorem channel_iff_entropyTests {m d : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ i, (ρ i).IsHermitian) (R e : ℝ) :
    (∃ k ≤ m+2, ∃ c : AuxChannel m k, labelBobAuxInfo p ρ c ≤ R ∧
      auxiliaryBobEntropy p ρ c ≤ e) ↔ entropyTests p ρ R e := by
  rw [bounded_channel_iff_posteriorTests p hp hs ρ hρ R e]
  let H := classicalEntropy p - ∑ i, p i * vnEntropy (ρ i)
  constructor
  · intro tests θ hθ hθ' L t hminor
    have hb := tests θ (1-θ) hθ (by linarith) L (t+θ*H) (by
      intro q
      change t+θ*H+L q.val ≤ θ*(H-classicalEntropy q.val) +
        (θ+(1-θ))*vnEntropy (mix ρ q)
      have h := hminor q
      change t+L q.val ≤ vnEntropy (mix ρ q)-θ*classicalEntropy q.val at h
      linarith)
    change t+L p+θ*H ≤ _
    linarith
  · intro tests a b ha hb L t hminor
    by_cases hzero : a+b = 0
    · have az : a = 0 := by linarith
      have bz : b = 0 := by linarith
      simpa [az,bz] using hminor (⟨p,hp,hs⟩ : Dist m)
    have hpos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hzero)
    have test := tests (a/(a+b)) (div_nonneg ha hpos.le) ((div_le_one hpos).mpr (by linarith))
      ((a+b)⁻¹ • L) ((t-a*H)/(a+b)) (by
        intro q
        have h := hminor q
        change t+L q.val ≤ a*(H-classicalEntropy q.val)+(a+b)*vnEntropy (mix ρ q) at h
        change (t-a*H)/(a+b)+(a+b)⁻¹*L q.val ≤ vnEntropy (mix ρ q)-a/(a+b)*classicalEntropy q.val
        field_simp
        linarith)
    change (t-a*H)/(a+b)+(a+b)⁻¹*L p + a/(a+b)*H ≤ a/(a+b)*R+(1-a/(a+b))*e at test
    field_simp at test
    linarith

/-- Preserve both coordinates of an arbitrary channel with at most m+2 auxiliary labels. -/
theorem compress_aux {m d k : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ) (c : AuxChannel m k) :
    ∃ l ≤ m+2, ∃ c' : AuxChannel m l, labelBobAuxInfo p ρ c' = labelBobAuxInfo p ρ c ∧
      auxiliaryBobEntropy p ρ c' = auxiliaryBobEntropy p ρ c := by
  let prior : Dist m := ⟨p,hp,hs⟩
  obtain ⟨v,hv,hpv,hb,hi⟩ := from_channel prior ρ c
  obtain ⟨l,hl,⟨w,q⟩,hz⟩ := small ρ hv
  obtain ⟨c',hb',hi'⟩ := to_channel prior ρ w q ((congrArg Prod.fst hz).trans hpv)
  rw [hz] at hb' hi'
  exact ⟨l,hl,c',hi'.trans hi.symm,hb'.trans hb.symm⟩

/-- A finite feasible single-letter optimum is attained on a bounded auxiliary alphabet. -/
theorem minimum_bounded {m d : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : States m d) (hρ : ∀ i, (ρ i).IsHermitian) (R : ℝ) (hfin : rspSingleLetter p ρ R ≠ ⊤) :
    ∃ k ≤ m+2, ∃ c : AuxChannel m k, labelBobAuxInfo p ρ c ≤ R ∧
      ENNReal.ofReal (auxiliaryBobEntropy p ρ c) = rspSingleLetter p ρ R := by
  let prior : Dist m := ⟨p,hp,hs⟩
  let cost (v : Space m) := classicalEntropy p - v.2.1 + v.2.2 - ∑ i, p i * vnEntropy (ρ i)
  let S := hull ρ ∩ {v : Space m | v.1 = p ∧ cost v ≤ R}
  have hcost : Continuous cost := by unfold cost; fun_prop
  have comp : IsCompact S := (compact_hull ρ hρ).inter_right
    ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le hcost continuous_const))
  have valid {k} (c : AuxChannel m k) (hc : labelBobAuxInfo p ρ c ≤ R) :
      ∃ v ∈ S, auxiliaryBobEntropy p ρ c = v.2.2 := by
    obtain ⟨v,hv,hp',hb,hi⟩ := from_channel prior ρ c
    exact ⟨v,⟨hv,hp',hi.ge.trans hc⟩,hb⟩
  obtain ⟨_,⟨k,c,hc,_⟩,_⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hfin)
  obtain ⟨v,hv,_⟩ := valid c hc
  obtain ⟨u,hu,hmin⟩ := comp.exists_isMinOn ⟨v,hv⟩ (f := fun v : Space m => v.2.2) (by fun_prop)
  obtain ⟨k,hk,⟨w,q⟩,hz⟩ := small ρ hu.1
  obtain ⟨c,hb,hi⟩ := to_channel prior ρ w q ((congrArg Prod.fst hz).trans hu.2.1)
  rw [hz] at hb hi
  have hc' : labelBobAuxInfo p ρ c ≤ R := hi.trans_le hu.2.2
  refine ⟨k,hk,c,hc',le_antisymm ?_ (sInf_le ⟨k,c,hc',rfl⟩)⟩
  apply le_sInf
  rintro y ⟨k',c',hc'',rfl⟩
  obtain ⟨v,hv,he⟩ := valid c' hc''
  rw [hb,he]
  exact ENNReal.ofReal_le_ofReal (hmin hv)

theorem minimum {m d : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : States m d) (hρ : ∀ i, (ρ i).IsHermitian) (R : ℝ) : rspMinimumAttained p ρ R := by
  intro hf; obtain ⟨k,_,h⟩ := minimum_bounded p hp hs ρ hρ R hf; exact ⟨k,h⟩

private theorem near (Ach : ℝ → Prop) (v : ℝ≥0∞)
    (hv : v = sInf {y | ∃ e : ℝ, Ach e ∧ y = ENNReal.ofReal e}) (hf : v ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) : ∃ e, Ach e ∧ e < v.toReal + δ := by
  have hp : 0 < v.toReal+δ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ
  have hlt : v < ENNReal.ofReal (v.toReal+δ) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hf]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)
  nth_rw 1 [hv] at hlt
  obtain ⟨y,⟨e,he,rfl⟩,hy⟩ := sInf_lt_iff.mp hlt
  exact ⟨e,he,(ENNReal.ofReal_lt_ofReal_iff hp).mp hy⟩

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

theorem pure_endpoint {d : ℕ} (E : PureEnsemble (Fin d)) (R : ℝ) (hR : 0 ≤ R)
    (hf : pureOperational E R ≠ ⊤) : RSPPureAchievable E R (pureOperational E R).toReal := by
  refine ⟨hR,ENNReal.toReal_nonneg,?_⟩
  intro ε he δ hδ
  obtain ⟨e,ha,hle⟩ := near (RSPPureAchievable E R) (pureOperational E R) rfl hf (δ := δ/2) (by linarith)
  obtain ⟨n₀,hn,h⟩ := ha.2.2 ε he (δ/2) (by linarith)
  refine ⟨n₀,hn,?_⟩; intro n hN
  obtain ⟨P,hov,hc,hs⟩ := h n hN
  exact ⟨P,hov,by linarith,by linarith⟩

theorem bip_endpoint {m a b : ℕ} (E : BipartiteEnsemble m a b) (R : ℝ) (hR : 0 ≤ R)
    (hf : bipOperational E R ≠ ⊤) : BipartiteAchievable E R (bipOperational E R).toReal := by
  refine ⟨hR,ENNReal.toReal_nonneg,?_⟩
  intro ε he δ hδ
  obtain ⟨e,ha,hle⟩ := near (BipartiteAchievable E R) (bipOperational E R) rfl hf (δ := δ/2) (by linarith)
  obtain ⟨n₀,hn,h⟩ := ha.2.2 ε he (δ/2) (by linarith)
  refine ⟨n₀,hn,?_⟩; intro n hN
  obtain ⟨P,hov,hc,hs⟩ := h n hN
  exact ⟨P,hov,by linarith,by linarith⟩

private theorem herm_pure {I : Type*} [Fintype I] (z : EuclideanSpace ℂ I) :
    (pureDensity z).IsHermitian := by
  ext i j; simp [pureDensity,conjTranspose_apply,mul_comm]

private theorem herm_bob {m a b : ℕ} (E : BipartiteEnsemble m a b) (i : Fin m) :
    (bobStates E i).IsHermitian := by
  ext r s
  simp [bobStates,traceLeft,pureDensity,conjTranspose_apply,mul_comm]

theorem pure_reduction {d : ℕ} (E : PureEnsemble (Fin d)) (R : ℝ) (hR : 0 ≤ R) :
    rspMinimumAttained E.weight (fun i => pureDensity (E.vector i)) R ∧
    (pureOperational E R ≠ ⊤ → RSPPureAchievable E R (pureOperational E R).toReal) :=
  ⟨minimum _ E.nonnegative E.total _ (fun i => herm_pure _) _,pure_endpoint E R hR⟩

theorem entangled_reduction {m a b : ℕ} (E : BipartiteEnsemble m a b) (R : ℝ) (hR : 0 ≤ R) :
    rspMinimumAttained E.prob (bobStates E) R ∧
    (bipOperational E R ≠ ⊤ → BipartiteAchievable E R (bipOperational E R).toReal) :=
  ⟨minimum _ E.nonneg E.total _ (herm_bob E) _,bip_endpoint E R hR⟩
end AuxAttainment
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal Matrix.Norms.L2Operator
namespace HighRate
private theorem channel_facts {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {T : Superop n m} (ht : IsChannel T) (X Y : Matrix n n ℂ) :
    T (X+Y) = T X + T Y ∧ (T X).trace = X.trace ∧ (X.PosSemidef → (T X).PosSemidef) := by
  obtain ⟨l,E,he,h⟩ := ht
  simp only [h, krausApply]
  refine ⟨by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], ?_, ?_⟩
  · rw [trace_sum]
    simp_rw [trace_mul_cycle (E _) X _]
    rw [← trace_sum, ← Finset.sum_mul, show ∑ j, (E j)ᴴ * E j = 1 from he, one_mul]
  · intro hx
    exact posSemidef_sum _ (fun j _ => hx.mul_mul_conjTranspose_same _)


open scoped MatrixOrder
/-- A single input-independent positive operator dominates every decoded output. -/
theorem decoding_envelope {I O : Type} [Fintype O] [DecidableEq O] (P : RSPCode I O) :
    ∃ D : Matrix O O ℂ, D.PosSemidef ∧ D.trace = (P.K:ℂ) ∧ ∀ w, P.output w ≤ D := by
  classical
  let c := (P.S : ℂ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (by exact_mod_cast (Nat.zero_le P.S))
  let M (w : I) (j : Fin P.K) := c • (P.effect w j).transpose
  have pm w j : (M w j).PosSemidef := ((P.povm w).1 j).transpose.smul hc
  have sm (w) : ∑ j, M w j = c • 1 := by
    simp [M,← Finset.smul_sum,← Matrix.transpose_sum,(P.povm w).2]
  have tr : (c • (1 : Matrix (Fin P.S) (Fin P.S) ℂ)).trace = 1 := by
    simp [c,Matrix.trace_smul,(show (P.S : ℂ) ≠ 0 by exact_mod_cast P.Spos.ne')]
  let B j := P.decoder j (c • 1)
  have hB j : (B j).PosSemidef := (channel_facts (P.channel j) (c • 1) 0).2.2 (Matrix.PosSemidef.one.smul hc)
  have ht j : (B j).trace = 1 := (channel_facts (P.channel j) (c • 1) 0).2.1.trans tr
  refine ⟨∑ j, B j,posSemidef_sum _ (fun j _ => hB j),by simp [trace_sum,ht],?_⟩
  intro w
  apply Finset.sum_le_sum
  intro j _
  let Z := ∑ l ∈ Finset.univ.erase j, M w l
  have hZ : Z.PosSemidef := posSemidef_sum _ (fun l _ => pm w l)
  have add : M w j + Z = c • 1 := (Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans (sm w)
  have ha := (channel_facts (P.channel j) (M w j) Z).1
  change P.decoder j (M w j) ≤ P.decoder j (c • 1)
  rw [← add,ha]
  exact le_add_of_nonneg_right ((channel_facts (P.channel j) Z 0).2.2 hZ).nonneg

private theorem trace_pair_pos {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

theorem trace_pair_mono {O : Type} [Fintype O] [DecidableEq O] {A B C : Matrix O O ℂ}
    (hA : A.PosSemidef) (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have hn := trace_pair_pos hA (Matrix.le_iff.mp h)
  simpa [Matrix.mul_sub,trace_sub] using hn

def ensembleMean {d : ℕ} (E : PureEnsemble (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (E.weight i : ℂ) • pureDensity (E.vector i)

theorem mean_pos {d : ℕ} (E : PureEnsemble (Fin d)) : (ensembleMean E).PosSemidef :=
  posSemidef_sum _ (fun i _ => (Matrix.posSemidef_vecMulVec_self_star (E.vector i : Fin d → ℂ)).smul
    (show 0 ≤ (E.weight i : ℂ) by exact_mod_cast E.nonnegative i))

def tensor {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := fun x y => ∏ j, A j (x j) (y j)

private lemma tensor_pos {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).PosSemidef) : (tensor A).PosSemidef := by
  choose X hX using fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA j).nonneg
  have eq : tensor A = (tensor X)ᴴ * tensor X := by
    ext x y
    simp only [tensor,Matrix.mul_apply,Matrix.conjTranspose_apply,map_prod]
    simp_rw [hX,Matrix.mul_apply]
    rw [Fintype.prod_sum]; simp [tensor,Finset.prod_mul_distrib,Matrix.star_eq_conjTranspose]
  exact eq ▸ Matrix.posSemidef_conjTranspose_mul_self _

private lemma tensor_mono {n d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (h : A ≤ B) :
    tensor (fun _ : Fin n => A) ≤ tensor (fun _ : Fin n => B) := by
  classical
  let F (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then B else A
  have hB := (hA.nonneg.trans h).posSemidef
  have inc (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
      tensor (F s) ≤ tensor (F (insert i s)) := by
    let G (j : Fin n) := if j = i then B-A else F s j
    have hg (j) : (G j).PosSemidef := by
      unfold G F; split <;> first | exact Matrix.le_iff.mp h | split <;> assumption
    apply Matrix.le_iff.mpr
    have he : tensor (F (insert i s)) - tensor (F s) = tensor G := by
      ext x y
      change (∏ j, F (insert i s) j (x j) (y j)) - (∏ j, F s j (x j) (y j)) =
        ∏ j, G j (x j) (y j)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ (fun j => F s j (x j) (y j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => G j (x j) (y j)) (Finset.mem_univ i)]
      have eq1 : (∏ j ∈ Finset.univ.erase i, F (insert i s) j (x j) (y j)) =
          ∏ j ∈ Finset.univ.erase i, F s j (x j) (y j) := by
        apply Finset.prod_congr rfl; intro j hj; simp [F,(Finset.mem_erase.mp hj).1]
      have eq2 : (∏ j ∈ Finset.univ.erase i, G j (x j) (y j)) =
          ∏ j ∈ Finset.univ.erase i, F s j (x j) (y j) := by
        apply Finset.prod_congr rfl; intro j hj; simp [G,(Finset.mem_erase.mp hj).1]
      rw [eq1,eq2]; simp [G,F,hi,sub_mul]
    rw [he]; exact tensor_pos G hg
  have all (s : Finset (Fin n)) : tensor (F ∅) ≤ tensor (F s) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => exact ih.trans (inc s i hi)
  simpa [F] using all Finset.univ

private lemma word_mean {d n : ℕ} (E : PureEnsemble (Fin d)) :
    (∑ w, (wordProb E.weight n w : ℂ) • pureDensity (pureWordVector E n w)) =
      tensor (fun _ : Fin n => ensembleMean E) := by
  ext x y
  simp only [tensor,ensembleMean,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pureDensity,Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro w _
  change ((∏ j, E.weight (w j) : ℝ) : ℂ) * ((∏ j, E.vector (w j) (x j)) *
    star (∏ j, E.vector (w j) (y j))) = _
  simp [Finset.prod_mul_distrib]

lemma tensor_scalar {n d : ℕ} (u : ℝ) :
    tensor (fun _ : Fin n => (u:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((u:ℂ)^n) • 1 := by
  classical
  ext x y
  simp only [tensor,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Matrix.one_apply,Fintype.prod_boole,funext_iff]
  by_cases h : ∀ j, x j = y j <;> simp [h]

/-- Spectral strong converse for arbitrary pure ensembles and arbitrary shared entanglement. -/
theorem spectral_overlap_bound {d n : ℕ} (E : PureEnsemble (Fin d)) (u : ℝ)
    (hu : ensembleMean E ≤ (u:ℂ) • 1)
    (P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d)) :
    pureAverageOverlap E n P ≤ P.K * u^n := by
  classical
  obtain ⟨D,hD,ht,hout⟩ := decoding_envelope P
  let T w := pureDensity (pureWordVector E n w)
  let q := wordProb E.weight n
  have hn w : 0 ≤ q w := Finset.prod_nonneg (fun j _ => E.nonnegative (w j))
  have hT w : (T w).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have step : pureAverageOverlap E n P ≤ ∑ w, q w * (T w * D).trace.re :=
    Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (trace_pair_mono (hT w) (hout w)) (hn w))
  have lin : ∑ w, q w * (T w * D).trace.re = ((∑ w, (q w : ℂ) • T w) * D).trace.re := by
    simp [Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum]
  rw [lin] at step
  have cap : (∑ w, (q w : ℂ) • T w) ≤ ((u:ℂ)^n) • 1 := by
    rw [← tensor_scalar (n := n) (d := d) u]
    change (∑ w, (wordProb E.weight n w : ℂ) • pureDensity (pureWordVector E n w)) ≤ _
    rw [word_mean]
    exact tensor_mono _ _ (mean_pos E) hu
  have bnd := trace_pair_mono hD cap
  apply step.trans
  rw [Matrix.trace_mul_comm _ D]
  apply bnd.trans
  rw [Matrix.trace_mul_comm D _,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,ht]
  simp [mul_comm,← Complex.ofReal_pow]

theorem spectral_infeasible {d : ℕ} (E : PureEnsemble (Fin d)) {u R : ℝ}
    (hu0 : 0 < u) (hu : ensembleMean E ≤ (u:ℂ) • 1) (hR : R < -Real.logb 2 u) :
    pureOperational E R = ⊤ := by
  apply top_unique; apply le_sInf
  rintro y ⟨ent,ha,rfl⟩
  exfalso
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let D := (-Real.logb 2 u-R)/2
  have hd : 0 < D := by dsimp [D]; linarith
  let t := Real.exp ((R+D)*L + Real.log u)
  have small : t < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have h : R+D < -Real.logb 2 u := by dsimp [D]; linarith
    rw [Real.logb,← neg_div] at h
    linarith [(lt_div_iff₀ hL).mp h]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le small).eventually_lt_const
      (by norm_num : (0:ℝ)<1/2))
  obtain ⟨M,hM,hcode⟩ := ha.2.2 (1/2) (by norm_num) D hd
  let n := max M N
  have hn : 0 < n := lt_of_lt_of_le hM (le_max_left ..)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨P,hO,hK,_⟩ := hcode n (le_max_left ..)
  have hKl : Real.log P.K ≤ ((R+D)*n)*L := (div_le_iff₀ hL).mp ((div_le_iff₀ hn').mp hK)
  have hk := (Real.log_le_iff_le_exp (by exact_mod_cast P.Kpos : (0:ℝ) < P.K)).mp hKl
  have hpow : P.K*u^n ≤ t^n := by
    apply (mul_le_mul_of_nonneg_right hk (pow_nonneg hu0.le n)).trans_eq
    conv_lhs => rhs; rw [← Real.exp_log hu0, ← Real.exp_nat_mul]
    change _ = (Real.exp _)^n
    rw [← Real.exp_add,← Real.exp_nat_mul]
    congr 1; ring
  have h := (spectral_overlap_bound E u hu P).trans hpow
  linarith [hN n (le_max_right M N)]

/-- A bound on every one-copy eigenvalue supplies the operator inequality used above. -/
theorem mean_le_of_eigenvalues {d : ℕ} (E : PureEnsemble (Fin d)) {u : ℝ}
    (h : ∀ i, (mean_pos E).1.eigenvalues i ≤ u) :
    ensembleMean E ≤ (u:ℂ) • 1 := by
  let A := ensembleMean E
  let H : A.IsHermitian := (mean_pos E).1
  let U := H.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℂ := U.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have hu : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  have hd : (diagonal (fun i => ((u-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (h i)
  have eq : diagonal (fun i => ((u-e i : ℝ):ℂ)) =
      (u:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  apply Matrix.le_iff.mpr
  change ((u:ℂ) • 1 - A).PosSemidef
  have hc := hd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu,← spec] at hc

theorem spectral_eigen_converse {d : ℕ} (E : PureEnsemble (Fin d)) {u R : ℝ}
    (hpos : 0 < u) (h : ∀ i, (mean_pos E).1.eigenvalues i ≤ u) (hR : R < -Real.logb 2 u) :
    pureOperational E R = ⊤ := spectral_infeasible E hpos (mean_le_of_eigenvalues E h) hR

open Filter Topology
lemma entropy_formula {m : ℕ} (p : Fin m → ℝ) :
    classicalEntropy p * Real.log 2 = ∑ i, p i * (-Real.log (p i)) := by
  let A : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => (p i : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have roots : Multiset.map (fun i => (hA.eigenvalues i : ℂ)) Finset.univ.val =
      Multiset.map (fun i => (p i : ℂ)) Finset.univ.val := by
    change Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) _ = _
    rw [← hA.roots_charpoly_eq_eigenvalues]
    unfold A
    rw [charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have eq := congrArg (fun s : Multiset ℂ => (s.map (fun z => z.re * Real.log z.re)).sum) roots
  change vnEntropy A * Real.log 2 = _
  rw [vnEntropy,hA.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul,trace_diagonal]
  change -(∑ i, ((hA.eigenvalues i * Real.logb 2 (hA.eigenvalues i) : ℝ) : ℂ)).re * _ = _
  simp only [Complex.re_sum,Complex.ofReal_re,Real.logb,← mul_div_assoc,← Finset.sum_div,
    neg_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',mul_neg,Finset.sum_neg_distrib]
  congr 1
  simpa only [Multiset.map_map,Function.comp_def,Complex.ofReal_re,Finset.sum] using eq

private lemma tilt {m : ℕ} (p a : Fin m → ℝ) (ht : ∑ i, p i = 1) {b : ℝ}
    (hb : ∑ i, p i * a i < b) :
    ∃ s : ℝ, 0 < s ∧ (∑ i, p i * Real.exp (s*(a i-b))) < 1 := by
  let F (s : ℝ) := ∑ i, p i * Real.exp (s*(a i-b))
  have hD : HasDerivAt F (∑ i, p i * (a i-b)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (a i-b)).exp).const_mul (p i))
  have hneg : ∑ i, p i * (a i-b) < 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul]; linarith
  obtain ⟨s,hs,h⟩ := (Filter.Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)
    (hD.tendsto_slope_zero_right.eventually_lt_const hneg)).exists
  have h0 : F 0 = 1 := by simp [F,ht]
  simp only [zero_add,smul_eq_mul,h0] at h
  exact ⟨s,hs,by change F s < 1; nlinarith [inv_pos.mpr hs]⟩

lemma density_le_one {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (hp.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have cap i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc

lemma output_density {I O : Type} [Fintype O] [DecidableEq O] (P : RSPCode I O) (w : I) :
    (P.output w).PosSemidef ∧ (P.output w).trace = 1 := by
  let c := (P.S : ℂ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (by exact_mod_cast (Nat.zero_le P.S))
  let M (j : Fin P.K) := c • (P.effect w j).transpose
  have pm j : (M j).PosSemidef := ((P.povm w).1 j).transpose.smul hc
  have hb j : (P.branch w j).PosSemidef := (channel_facts (P.channel j) (M j) 0).2.2 (pm j)
  have htr j : (P.branch w j).trace = (M j).trace := (channel_facts (P.channel j) (M j) 0).2.1
  refine ⟨posSemidef_sum _ (fun j _ => hb j),?_⟩
  rw [RSPCode.output,trace_sum]; simp_rw [htr]; rw [← trace_sum]
  simp [M,← Finset.smul_sum,← Matrix.transpose_sum,(P.povm w).2,c,Matrix.trace_smul,
    (show (P.S : ℂ) ≠ 0 by exact_mod_cast P.Spos.ne')]

/-- Split each target amplitude into two parts. The first uses the uniform decoding envelope;
the second pays only its ensemble-average squared norm. -/
theorem split_overlap {I O : Type} [Fintype I] [Fintype O] [DecidableEq O]
    (P : RSPCode I O) (p : I → ℝ) (hp : ∀ w, 0 ≤ p w)
    (A : I → Matrix O O ℂ) (hA : ∀ w, (A w).PosSemidef)
    (Q Z : Matrix O O ℂ) (hs : Q+Z=1) {t : ℝ}
    (hc : Q * (∑ w, (p w:ℂ) • A w) * Qᴴ ≤ (t:ℂ) • 1) :
    (∑ w, p w * (A w * P.output w).trace.re) ≤
      2*(P.K*t + (Z * (∑ w, (p w:ℂ) • A w) * Zᴴ).trace.re) := by
  obtain ⟨D,hD,ht,henv⟩ := decoding_envelope P
  let C (X : Matrix O O ℂ) (w : I) := X*A w*Xᴴ
  have split w : A w ≤ C Q w + C Z w + (C Q w + C Z w) := by
    apply Matrix.le_iff.mpr
    have h := (hA w).mul_mul_conjTranspose_same (Q-Z)
    have id : (Q+Z)*A w*(Q+Z)ᴴ = A w := by rw [hs]; simp
    have eq : C Q w + C Z w + (C Q w + C Z w) - ((Q+Z)*A w*(Q+Z)ᴴ) =
        (Q-Z)*A w*(Q-Z)ᴴ := by
      unfold C
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sub]
      noncomm_ring
    rw [id] at eq
    rw [eq]; exact h
  have bound w : (A w * P.output w).trace.re ≤ 2*((C Q w * D).trace.re + (C Z w).trace.re) := by
    obtain ⟨hpos,htr⟩ := output_density P w
    have h := trace_pair_mono hpos (split w)
    rw [Matrix.trace_mul_comm (P.output w) (A w),Matrix.trace_mul_comm (P.output w) _] at h
    simp only [Matrix.add_mul,trace_add,Complex.add_re] at h
    have hq := trace_pair_mono ((hA w).mul_mul_conjTranspose_same Q) (henv w)
    have hz := trace_pair_mono ((hA w).mul_mul_conjTranspose_same Z) (density_le_one hpos htr)
    change (C Q w * P.output w).trace.re ≤ (C Q w * D).trace.re at hq
    change (C Z w * P.output w).trace.re ≤ (C Z w * 1).trace.re at hz
    rw [Matrix.mul_one] at hz
    linarith
  have lin (X) : ∑ w, (p w:ℂ) • C X w = X * (∑ w, (p w:ℂ) • A w) * Xᴴ := by
    simp [C,Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hq := trace_pair_mono hD hc
  rw [Matrix.trace_mul_comm D _, Matrix.trace_mul_comm D ((t:ℂ) • 1),Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_smul,ht] at hq
  rw [← lin Q] at hq
  simp [Finset.sum_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum] at hq
  rw [← lin Z]
  simp only [trace_sum,Complex.re_sum,Matrix.trace_smul]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => mul_le_mul_of_nonneg_left (bound w) (hp w))
  simp_rw [show ∀ (x y z : ℝ), x*(2*(y+z)) = 2*(x*y+x*z) by intros; ring] at h
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  simp [smul_eq_mul] at hq ⊢
  linarith

private def tp {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :=
  tensor (fun _ : Fin n => A)

private lemma tp_mul {n d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    tp (n:=n) (A*B) = tp A * tp B := by
  ext x y
  change (∏ j, ∑ k, A (x j) k * B k (y j)) =
    ∑ z : Fin n → Fin d, (∏ j, A (x j) (z j)) * ∏ j, B (z j) (y j)
  rw [Fintype.prod_sum]; simp [Finset.prod_mul_distrib]

private lemma tp_star {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    tp (n:=n) Aᴴ = (tp A)ᴴ := by ext; simp [tp,tensor,Matrix.conjTranspose_apply]

private lemma tp_diag {n d : ℕ} (e : Fin d → ℂ) :
    tp (n:=n) (diagonal e) = diagonal (fun w => ∏ i, e (w i)) := by
  classical
  ext x y
  change (∏ i, diagonal e (x i) (y i)) = _
  by_cases h : x = y
  · subst y; simp
  · simp [Matrix.diagonal_apply,h,Fintype.prod_ite_zero,← funext_iff]

private lemma spectral_blocks {n d : ℕ} (E : PureEnsemble (Fin d)) :
    ∃ U : Matrix.unitaryGroup (Fin n → Fin d) ℂ,
    tp (n:=n) (ensembleMean E) = Unitary.conjStarAlgAut ℂ _ U
      (diagonal (fun w => ((wordProb (mean_pos E).1.eigenvalues n w : ℝ) : ℂ))) := by
  let H := (mean_pos E).1
  let V := H.eigenvectorUnitary.val
  let U := tp (n:=n) V
  have hun : U * Uᴴ = 1 := by
    change tp V * (tp V)ᴴ = _
    rw [← tp_star, ← tp_mul,show V * Vᴴ = 1 from Unitary.coe_mul_star_self H.eigenvectorUnitary]
    simpa [tp] using tensor_scalar (n:=n) (d:=d) 1
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff.mpr hun⟩,?_⟩
  have h : ensembleMean E = V * diagonal (fun i => (H.eigenvalues i : ℂ)) * Vᴴ := H.spectral_theorem
  conv_lhs => rw [h,tp_mul,tp_mul,tp_star,tp_diag]
  simp [Unitary.conjStarAlgAut_apply,U,wordProb,H,Matrix.star_eq_conjTranspose]

private theorem cutoff {O : Type} [Fintype O] [DecidableEq O] (U : Matrix.unitaryGroup O ℂ)
    (e : O → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let M := Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (e i : ℂ)))
    ∃ Q Z : Matrix O O ℂ, Q+Z=1 ∧ Q*M*Qᴴ ≤ (t:ℂ) • 1 ∧
      (Z*M*Zᴴ).trace.re = ∑ i, if t < e i then e i else 0 := by
  classical
  let F := Unitary.conjStarAlgAut ℂ _ U
  let q i : ℂ := if e i ≤ t then 1 else 0
  let z i : ℂ := if t < e i then 1 else 0
  let B := diagonal (fun i => (e i : ℂ))
  let Q := diagonal q
  let Z := diagonal z
  have hs : Q+Z=1 := by
    ext i j; by_cases hij : i=j
    · subst j; by_cases he : e i ≤ t <;> simp_all [Q,Z,q,z,not_lt]
    · simp [Q,Z,Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hQ : Qᴴ=Q := by ext i j; by_cases hij : i=j <;> simp [Q,q,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,eq_comm,apply_ite]
  have hZ : Zᴴ=Z := by ext i j; by_cases hij : i=j <;> simp [Z,z,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,eq_comm,apply_ite]
  have cap : Q*B*Q ≤ (t:ℂ) • 1 := by
    apply Matrix.le_iff.mpr
    have eq : (t:ℂ) • 1 - Q*B*Q = diagonal (fun i => (t:ℂ) - q i*(e i:ℂ)*q i) := by
      ext i j; by_cases hij : i=j <;> simp [Q,B,Matrix.diagonal_apply,Matrix.one_apply,diagonal_mul_diagonal,hij]
    rw [eq,posSemidef_diagonal_iff]
    intro i
    by_cases he : e i ≤ t <;> simp [q,he,sub_nonneg,ht]
    all_goals exact_mod_cast ‹_›
  have pos := (Matrix.le_iff.mp cap).mul_mul_conjTranspose_same U.val
  refine ⟨F Q,F Z,by rw [← map_add,hs,map_one],?_,?_⟩
  · change F Q * F B * star (F Q) ≤ _
    rw [← map_star,← map_mul,← map_mul,Matrix.star_eq_conjTranspose,hQ,Matrix.le_iff]
    have hu : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
    simpa [F,Matrix.star_eq_conjTranspose,hu,Unitary.conjStarAlgAut_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Unitary.coe_mul_star_self] using pos
  · change (F Z * F B * star (F Z)).trace.re = _
    rw [← map_star,← map_mul,← map_mul,Matrix.star_eq_conjTranspose,hZ]
    simp only [F,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,
      Z,B,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : t < e i <;> simp [z,h]

private lemma eigen_tail {d : ℕ} (E : PureEnsemble (Fin d)) {b : ℝ}
    (hb : b < vnEntropy (ensembleMean E)*Real.log 2) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ,
      (∑ w, if Real.exp (-(n*b)) < wordProb (mean_pos E).1.eigenvalues n w
        then wordProb (mean_pos E).1.eigenvalues n w else 0) ≤ r^n := by
  let H := (mean_pos E).1
  let e := H.eigenvalues
  have hp i : 0 ≤ e i := (mean_pos E).eigenvalues_nonneg i
  have trp i : (pureDensity (E.vector i)).trace = 1 := by
    have hn : ‖E.vector i‖^2 = 1 := by rw [show ‖E.vector i‖ = 1 from E.normalized i,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp [pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,hn]
    exact_mod_cast hn
  have tr : (ensembleMean E).trace = 1 := by simp [ensembleMean,trace_sum,Matrix.trace_smul,trp,← Complex.ofReal_sum,E.total]
  have total : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (H.trace_eq_sum_eigenvalues.symm.trans tr)
  have he : vnEntropy (ensembleMean E)*Real.log 2 = -(∑ i, e i * Real.log (e i)) := by
    rw [vnEntropy,H.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
      Unitary.coe_star_mul_self,one_mul,trace_diagonal]
    change -(∑ i, ((e i * Real.logb 2 (e i) : ℝ) : ℂ)).re * _ = _
    simp only [Complex.re_sum,Complex.ofReal_re,Real.logb,← mul_div_assoc,← Finset.sum_div,
      neg_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  obtain ⟨s,hs,hr⟩ := tilt e (fun i => Real.log (e i)) total (b := -b) (by linarith)
  let f i := e i * Real.exp (s*(Real.log (e i)- -b))
  have hf i : 0 ≤ f i := mul_nonneg (hp i) (Real.exp_pos _).le
  refine ⟨∑ i, f i, Finset.sum_nonneg (fun i _ => hf i),hr,?_⟩
  intro n
  let P := wordProb e n
  have bound w : (if Real.exp (-(n*b)) < P w then P w else 0) ≤ ∏ j, f (w j) := by
    split
    · rename_i hw
      have hpos : 0 < P w := (Real.exp_pos _).trans hw
      have hi (j) : e (w j) ≠ 0 := (Finset.prod_ne_zero_iff.mp hpos.ne') j (Finset.mem_univ j)
      have hlog := (Real.lt_log_iff_exp_lt hpos).mpr hw
      have eq : (∏ j, f (w j)) = P w * Real.exp (s*(Real.log (P w) + n*b)) := by
        simp [f,P,wordProb,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
          Finset.sum_add_distrib,Real.log_prod (fun j _ => hi j)]
      rw [eq]; exact le_mul_of_one_le_right hpos.le (Real.one_le_exp (mul_nonneg hs.le (by linarith)))
    · exact Finset.prod_nonneg (fun j _ => hf (w j))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)
  rwa [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin d) => f i),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h

theorem entropy_overlap_bound {d : ℕ} (E : PureEnsemble (Fin d)) {b : ℝ}
    (hb : b < vnEntropy (ensembleMean E)*Real.log 2) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ)
      (P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d)),
      pureAverageOverlap E n P ≤ 2*(P.K*Real.exp (-(n*b)) + r^n) := by
  obtain ⟨r,h0,h1,tail⟩ := eigen_tail E hb
  refine ⟨r,h0,h1,?_⟩; intro n P
  obtain ⟨U,hspec⟩ := spectral_blocks (n:=n) E
  obtain ⟨Q,Z,hs,hcap,ht⟩ := cutoff U (wordProb (mean_pos E).1.eigenvalues n) (Real.exp_pos (-(n*b))).le
  rw [← hspec] at hcap ht
  change Q*tensor _*Qᴴ ≤ _ at hcap
  change (Z*tensor _*Zᴴ).trace.re = _ at ht
  rw [← word_mean E] at hcap ht
  have h := split_overlap P (wordProb E.weight n) (fun w => Finset.prod_nonneg (fun j _ => E.nonnegative (w j)))
    (fun w => pureDensity (pureWordVector E n w)) (fun w => Matrix.posSemidef_vecMulVec_self_star _) Q Z hs hcap
  rw [ht] at h
  exact h.trans (by linarith [tail n])

theorem entropy_infeasible {d : ℕ} (E : PureEnsemble (Fin d)) {R : ℝ}
    (hR : R < vnEntropy (ensembleMean E)) : pureOperational E R = ⊤ := by
  apply top_unique; apply le_sInf
  rintro y ⟨ent,ha,rfl⟩
  exfalso
  let D := (vnEntropy (ensembleMean E)-R)/3
  have hD : 0 < D := by dsimp [D]; linarith
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let b := (R+2*D)*L
  have hb : b < vnEntropy (ensembleMean E) * Real.log 2 :=
    mul_lt_mul_of_pos_right (by dsimp [D]; linarith) hL
  obtain ⟨r,hr0,hr1,hbound⟩ := entropy_overlap_bound E hb
  let t := Real.exp (-D*L)
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le ht1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (tend.eventually_lt_const (by norm_num : (0:ℝ)+0 < 1/4))
  obtain ⟨M,hM,hcode⟩ := ha.2.2 (1/2) (by norm_num) D hD
  let n := max M N
  have hn : 0 < n := lt_of_lt_of_le hM (le_max_left ..)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨P,hO,hK,_⟩ := hcode n (le_max_left ..)
  have hKl : Real.log P.K ≤ ((R+D)*n)*L := (div_le_iff₀ hL).mp ((div_le_iff₀ hn').mp hK)
  have hk := (Real.log_le_iff_le_exp (by exact_mod_cast P.Kpos : (0:ℝ) < P.K)).mp hKl
  have hpow : P.K*Real.exp (-(n*b)) ≤ t^n := by
    apply (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq
    change Real.exp _ * Real.exp _ = (Real.exp (-D*L))^n
    rw [← Real.exp_add,← Real.exp_nat_mul]
    congr 1; dsimp [b]; ring
  have hx : r^n+t^n < 1/4 := hN n (le_max_right ..)
  linarith [hbound n P]

private def column {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O) : Matrix O (Fin 1) ℂ :=
  fun i _ => x i

private lemma column_gram {O : Type} [Fintype O] [DecidableEq O] (x y : EuclideanSpace ℂ O) (i j : Fin 1) :
    ((column x)ᴴ * column y) i j = inner ℂ x y := by
  simp [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, column, mul_comm]

private lemma pure_column {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O) :
    pureDensity x = column x * (column x)ᴴ := by
  ext i j
  simp [pureDensity, column, Matrix.mul_apply, Fin.sum_univ_one]

private lemma prepare_channel {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O) : IsChannel (conjSuperop (column x.val)) := by
  refine ⟨1, fun _ => column x.val, ?_, fun X => by simp [conjSuperop, krausApply]⟩
  simp only [IsKrausFamily, Fin.sum_univ_one]
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp [Matrix.one_apply, column_gram, inner_self_eq_norm_sq_to_K, x.property]

private lemma gram_one {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O) :
    (column x.val)ᴴ * column x.val = 1 := by
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp [column_gram, inner_self_eq_norm_sq_to_K, x.property]

lemma idem {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O) :
    IsIdempotentElem (pureDensity x.val) := by
  change pureDensity x.val * pureDensity x.val = _
  rw [pure_column, Matrix.mul_assoc, ← Matrix.mul_assoc (column x.val)ᴴ, gram_one, Matrix.one_mul]

lemma normalized_word {d n : ℕ} (E : PureEnsemble (Fin d)) (w : Fin n → Fin E.count) :
    ‖pureWordVector E n w‖ = 1 := by
  have hs (t : Fin n) : ∑ j, ‖E.vector (w t) j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, show ‖E.vector (w t)‖ = 1 from E.normalized _, one_pow]
  have h : ‖pureWordVector E n w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ x : Fin n → Fin d, ‖∏ t, E.vector (w t) (x t)‖ ^ 2) = 1
    simp_rw [norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun t j => ‖E.vector (w t) j‖ ^ 2)]
    simp_rw [hs]
    simp
  nlinarith [norm_nonneg (pureWordVector E n w)]

private lemma post_channel {S O B : Type} [Fintype S] [Fintype O] [Fintype B] [DecidableEq S]
    [DecidableEq O] (T : Superop S O) (hT : IsChannel T) (V : Matrix B O ℂ)
    (hV : Vᴴ*V=1) : IsChannel (fun M => V*T M*Vᴴ) := by
  obtain ⟨k,L,hL,h⟩ := hT
  refine ⟨k,fun j => V*L j,?_,?_⟩
  · change ∑ j, (V*L j)ᴴ*(V*L j)=1
    simpa [IsKrausFamily,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hV] using hL
  · intro M
    simp [h,krausApply,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Postcompose a probabilistic exact protocol with an isometry. On every input
the output dominates the desired embedded projector times the success probability. -/
theorem transport_exact {I A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : RSPCode (RSPVector A) A) {ε : ℝ} (hex : P.ExactWithError ε)
    (f : I → RSPVector A) (V : Matrix B A ℂ) (hV : Vᴴ*V=1) :
    ∃ C : RSPCode I B, C.S=P.S ∧ C.K=P.K ∧ ∀ i,
      ((1-ε:ℝ):ℂ) • (V*pureDensity (f i).val*Vᴴ) ≤ C.output i := by
  classical
  let C : RSPCode I B :=
    { S := P.S, Spos := P.Spos, K := P.K, Kpos := P.Kpos
      effect := fun i => P.effect (f i), povm := fun i => P.povm (f i)
      decoder := fun j M => V*P.decoder j M*Vᴴ
      channel := fun j => post_channel _ (P.channel j) V hV }
  refine ⟨C,rfl,rfl,?_⟩; intro i
  obtain ⟨G,hG⟩ := hex
  let A0 := V*pureDensity (f i).val*Vᴴ
  have hA : A0.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).mul_mul_conjTranspose_same V
  have hb j : (P.branch (f i) j).PosSemidef := (channel_facts (P.channel j) _ 0).2.2
    (((P.povm (f i)).1 j).transpose.smul (inv_nonneg.mpr (by exact_mod_cast Nat.zero_le P.S)))
  have good j (hj : j ∈ G) : C.branch i j = (((P.branch (f i) j).trace.re : ℂ)) • A0 := by
    change V*P.branch (f i) j*Vᴴ = _
    conv_lhs => rw [(hG (f i)).1 j hj,Matrix.mul_smul,Matrix.smul_mul]
  have scale : ((1-ε : ℝ):ℂ) • A0 ≤ (∑ j ∈ G, ((P.branch (f i) j).trace.re : ℂ)) • A0 := by
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    apply hA.smul
    rw [← Complex.ofReal_sum]
    exact_mod_cast sub_nonneg.mpr (hG (f i)).2
  apply scale.trans
  rw [Finset.sum_smul]
  exact (Finset.sum_congr rfl good).symm.le.trans (Finset.sum_le_univ_sum_of_nonneg
    (fun j => ((hb j).mul_mul_conjTranspose_same V).nonneg))

def restrictVec {A B : Type} [Fintype B] (V : Matrix B A ℂ)
    (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ A := WithLp.toLp 2 (Vᴴ *ᵥ x.ofLp)

private lemma projected_overlap {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (V : Matrix B A ℂ) (x : EuclideanSpace ℂ B) (y : EuclideanSpace ℂ A) :
    (pureDensity x*(V*pureDensity y*Vᴴ)).trace =
      inner ℂ (restrictVec V x) y * inner ℂ y (restrictVec V x) := by
  let X := column x
  let Y := V*column y
  have hy : V*pureDensity y*Vᴴ = Y*Yᴴ := by simp [Y,pure_column,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have cut : Vᴴ*X=column (restrictVec V x) := by ext; rfl
  have hg : Yᴴ*X=(column y)ᴴ*column (restrictVec V x) := by
    rw [show Y=V*column y from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,cut]
  have hh := congrArg Matrix.conjTranspose hg
  rw [pure_column,hy]
  change ((X*Xᴴ)*(Y*Yᴴ)).trace=_
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm X _,← Matrix.mul_assoc Xᴴ,Matrix.mul_assoc (Xᴴ*Y),hg,
    show Xᴴ*Y=(column (restrictVec V x))ᴴ*column y by simpa using hh,
    Matrix.trace,Fin.sum_univ_one,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_one]
  exact congrArg₂ (·*·) (column_gram ..) (column_gram ..)

theorem projected_code {I A B : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : RSPCode (RSPVector A) A) {ε : ℝ} (hex : P.ExactWithError ε)
    (x : I → EuclideanSpace ℂ B) (V : Matrix B A ℂ) (hV : Vᴴ*V=1) :
    ∃ C : RSPCode I B, C.S=P.S ∧ C.K=P.K ∧ ∀ i,
      (1-ε)*‖restrictVec V (x i)‖^2 ≤ (pureDensity (x i)*C.output i).trace.re := by
  classical
  let v i := restrictVec V (x i)
  let y (i : I) : RSPVector A := if h : ‖v i‖=0 then
      ⟨EuclideanSpace.single (Classical.arbitrary A) 1,by simp⟩
    else ⟨((‖v i‖:ℂ)⁻¹) • v i,by simp [norm_smul,h]⟩
  obtain ⟨C,hs,hk,ho⟩ := transport_exact P hex y V hV
  refine ⟨C,hs,hk,?_⟩; intro i
  have h := trace_pair_mono (Matrix.posSemidef_vecMulVec_self_star ((x i).ofLp)) (ho i)
  change (pureDensity (x i)*(((1-ε:ℝ):ℂ) • (V*pureDensity (y i).val*Vᴴ))).trace.re ≤ (pureDensity (x i)*C.output i).trace.re at h
  rw [Matrix.mul_smul,Matrix.trace_smul,projected_overlap] at h
  have eq : inner ℂ (v i) (y i).val * inner ℂ (y i).val (v i) = (‖v i‖^2 : ℝ) := by
    by_cases hz : ‖v i‖=0
    · simp [norm_eq_zero.mp hz]
    · simp only [y,dif_neg hz,inner_smul_right,inner_smul_left,inner_self_eq_norm_sq_to_K,
        map_inv₀, Complex.conj_ofReal,Complex.ofReal_pow]
      have hh : (‖v i‖ : ℂ) ≠ 0 := by exact_mod_cast hz
      change ((‖v i‖ : ℂ)⁻¹ * (‖v i‖ : ℂ)^2) * ((‖v i‖ : ℂ)⁻¹ * (‖v i‖ : ℂ)^2) = _
      field_simp
  simpa only [← show v i=restrictVec V (x i) from rfl,eq,smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re] using h

def inc9 {O A : Type} [DecidableEq O] (e : A ↪ O) : Matrix O A ℂ :=
  fun i j => if i = e j then 1 else 0

theorem select_gram {O A : Type} [Fintype O] [DecidableEq O] [DecidableEq A] (e : A ↪ O) :
    (inc9 e)ᴴ * inc9 e = 1 := by
  ext i j; simp [inc9,Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite,Matrix.one_apply,eq_comm]

lemma mass_trace {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (V : Matrix B A ℂ) (x : EuclideanSpace ℂ B) :
    (Vᴴ*pureDensity x*V).trace.re = ‖restrictVec V x‖^2 := by
  have h : Vᴴ*column x = column (restrictVec V x) := by ext; rfl
  rw [pure_column,← Matrix.mul_assoc,Matrix.mul_assoc (Vᴴ*column x),
    show (column x)ᴴ*V = (column (restrictVec V x))ᴴ by simpa using congrArg Matrix.conjTranspose h,
    h,Matrix.trace_mul_comm,Matrix.trace,Fin.sum_univ_one,Matrix.diag_apply,column_gram]
  simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

private lemma select_mass {d n : ℕ} (E : PureEnsemble (Fin d)) (T : Finset (Fin n → Fin d)) :
    ∃ V : Matrix (Fin n → Fin d) (Fin T.card) ℂ, Vᴴ*V=1 ∧
      (∑ w, wordProb E.weight n w * ‖restrictVec V (pureWordVector E n w)‖^2) =
        ∑ j ∈ T, wordProb (mean_pos E).1.eigenvalues n j := by
  classical
  obtain ⟨U,hu⟩ := spectral_blocks (n:=n) E
  let e := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let J := inc9 e
  let V := U.val * J
  have un : U.valᴴ*U.val=1 := Unitary.coe_star_mul_self U
  have gram : Vᴴ*V=1 := by simp [V,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,un,J,select_gram]
  refine ⟨V,gram,?_⟩
  let p := wordProb E.weight n
  let q := wordProb (mean_pos E).1.eigenvalues n
  have eq : (∑ w, p w * ‖restrictVec V (pureWordVector E n w)‖^2) =
      (Vᴴ*(tp (n:=n) (ensembleMean E))*V).trace.re := by
    unfold tp
    rw [← word_mean E]
    simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,mass_trace,p]
  rw [eq,hu]
  change ((U.val*J)ᴴ*(U.val*diagonal (fun i => (q i : ℂ))*U.valᴴ)*(U.val*J)).trace.re = _
  simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,un,Matrix.one_mul]
  have diag j : (Jᴴ*(diagonal (fun i => (q i : ℂ))*J)) j j = (q (e j):ℂ) := by
    simp [J,inc9,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite]
  simp only [Matrix.trace,Matrix.diag_apply,diag,Complex.re_sum,Complex.ofReal_re]
  exact (T.equivFin.symm.sum_comp (fun j : T => q j.val)).trans (Finset.sum_coe_sort T q)

lemma eigen_source {d : ℕ} (E : PureEnsemble (Fin d)) :
    let e := (mean_pos E).1.eigenvalues
    (∑ i, e i = 1) ∧ classicalEntropy e = vnEntropy (ensembleMean E) ∧ 0 ≤ vnEntropy (ensembleMean E) := by
  let H := (mean_pos E).1
  let e := H.eigenvalues
  have hp i : 0 ≤ e i := (mean_pos E).eigenvalues_nonneg i
  have trp i : (pureDensity (E.vector i)).trace = 1 := by
    have hn : ‖E.vector i‖^2 = 1 := by rw [show ‖E.vector i‖ = 1 from E.normalized i,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp [pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,hn]
    exact_mod_cast hn
  have tr : (ensembleMean E).trace = 1 := by simp [ensembleMean,trace_sum,Matrix.trace_smul,trp,← Complex.ofReal_sum,E.total]
  have total : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (H.trace_eq_sum_eigenvalues.symm.trans tr)
  have he : vnEntropy (ensembleMean E)*Real.log 2 = -(∑ i, e i * Real.log (e i)) := by
    rw [vnEntropy,H.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
      Unitary.coe_star_mul_self,one_mul,trace_diagonal]
    change -(∑ i, ((e i * Real.logb 2 (e i) : ℝ) : ℂ)).re * _ = _
    simp only [Complex.re_sum,Complex.ofReal_re,Real.logb,← mul_div_assoc,← Finset.sum_div,
      neg_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc := entropy_formula e
  simp only [mul_neg,Finset.sum_neg_distrib] at hc
  refine ⟨total,by change classicalEntropy e = _; nlinarith,?_⟩
  have hall i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans_eq total
  have hnon : ∑ i, e i * Real.log (e i) ≤ 0 := Finset.sum_nonpos (fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.log_nonpos (hp i) (hall i)))
  nlinarith
theorem typical_words {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {b : ℝ} (hb : classicalEntropy p * Real.log 2 < b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ∃ T : Finset (Fin n → Fin m),
      (T.card : ℝ) ≤ Real.exp (n*b) ∧ 1-r^n ≤ ∑ w ∈ T, wordProb p n w := by
  classical
  let a i := -Real.log (p i)
  obtain ⟨s,hs,hr⟩ := tilt p a ht ((entropy_formula p).symm.trans_lt hb)
  let f i := p i * Real.exp (s*(a i-b))
  refine ⟨∑ i, f i,Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le),hr,?_⟩
  intro n
  let P := wordProb p n
  let S (w : Fin n → Fin m) := ∑ j, a (w j)
  let T := Finset.univ.filter (fun w => 0 < P w ∧ S w ≤ n*b)
  have hn (w) : 0 ≤ P w := Finset.prod_nonneg (fun j _ => hp (w j))
  have total : ∑ w, P w = 1 := by simp [P,wordProb,← Fintype.prod_sum,ht]
  have exactP (w) (h : 0 < P w) : P w = Real.exp (-S w) := by
    have hi (j) : p (w j) ≠ 0 := (Finset.prod_ne_zero_iff.mp h.ne') j (Finset.mem_univ j)
    simp only [S,a,Finset.sum_neg_distrib,neg_neg,← Real.log_prod (fun j _ => hi j)]
    exact (Real.exp_log h).symm
  have lower (w) (hw : w ∈ T) : Real.exp (-(n*b)) ≤ P w := by
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hw).2
    rw [exactP w h1]; exact Real.exp_le_exp.mpr (neg_le_neg h2)
  have cap := (Finset.sum_le_sum lower).trans (Finset.sum_le_univ_sum_of_nonneg (fun w => hn w))
  rw [total,Finset.sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv] at cap
  refine ⟨T,(div_le_iff₀ (Real.exp_pos _)).mp cap |>.trans_eq (one_mul _),?_⟩
  have tilted (w) : ∏ j, f (w j) = P w * Real.exp (s*(S w-n*b)) := by
    simp [f,P,wordProb,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,S]
  have bad (w) (hw : w ∈ Tᶜ) : P w ≤ ∏ j, f (w j) := by
    rw [tilted]
    by_cases hz : P w = 0
    · simp [hz]
    have hnb : n*b < S w := by simpa [T,(hn w).lt_of_ne (Ne.symm hz)] using hw
    exact le_mul_of_one_le_right (hn w) (Real.one_le_exp (by positivity : 0 ≤ s*(S w-n*b)))
  have tail := (Finset.sum_le_sum bad).trans (Finset.sum_le_univ_sum_of_nonneg
    (fun w => Finset.prod_nonneg (fun j _ => mul_nonneg (hp (w j)) (Real.exp_pos _).le)))
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin m) => f i)] at tail
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at tail
  have h := T.sum_add_sum_compl P
  change 1 - _ ≤ ∑ w ∈ T, P w
  linarith

/-- Combine typical spectral compression with universal remote preparation. -/
theorem entropy_corner_of_universal {d : ℕ} (hd : 1 < d) (E : PureEnsemble (Fin d))
    (univCode : ∀ eps : ℝ, 0 < eps → ∀ delta : ℝ, 0 < delta →
      ∃ Dzero : ℕ, 2 ≤ Dzero ∧ ∀ D ≥ Dzero,
        ∃ P : RSPCode (RSPVector (Fin D)) (Fin D),
          P.S = D ∧ Real.logb 2 P.K ≤ (1 + delta) * Real.logb 2 D ∧ P.ExactWithError eps) :
    RSPPureAchievable E (vnEntropy (ensembleMean E)) (vnEntropy (ensembleMean E)) := by
  classical
  let e := (mean_pos E).1.eigenvalues
  let H := vnEntropy (ensembleMean E)
  have epos i : 0 ≤ e i := (mean_pos E).eigenvalues_nonneg i
  obtain ⟨et,eqH,hH⟩ := eigen_source E
  refine ⟨hH,hH,?_⟩
  intro eps he δ hdlt
  let η := min (eps/2) (1/2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hsmall : η ≤ eps/2 := min_le_left _ _
  have hhalf : η ≤ 1/2 := min_le_right _ _
  let c := H+δ/2
  have hc : 0 < c := by dsimp [c,H]; linarith
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let b := c*L
  have hb : classicalEntropy e*Real.log 2 < b := by
    apply mul_lt_mul_of_pos_right _ hL
    change classicalEntropy (mean_pos E).1.eigenvalues < H+δ/2
    rw [eqH]; dsimp [H]; linarith
  obtain ⟨r,r0,r1,typ⟩ := typical_words e epos et hb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).eventually_lt_const hη)
  let α := (δ/2)/c
  have hα : 0 < α := div_pos (by linarith) hc
  obtain ⟨D0,hD0,code⟩ := univCode η hη α hα
  obtain ⟨M,hM⟩ := exists_nat_ge (Real.log D0 / b)
  refine ⟨max D0 (max M N),by omega,?_⟩
  intro n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  obtain ⟨T,hT,hprob⟩ := typ n
  have hcap : max D0 T.card ≤ Fintype.card (Fin n → Fin d) := by
    apply max_le _ (Finset.card_le_univ _)
    simp; exact (show D0 ≤ n by omega).trans (Nat.lt_pow_self hd).le
  obtain ⟨T',hsub,hcard⟩ := Finset.exists_superset_card_eq (le_max_right D0 T.card) hcap
  have hT' : D0 ≤ T'.card := hcard ▸ le_max_left _ _
  haveI : NeZero T'.card := ⟨by omega⟩
  have hp' : (T'.card:ℝ) ≤ Real.exp (n*b) := by
    rw [hcard,Nat.cast_max]; apply max_le _ hT
    apply (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < D0))).mp
    apply (div_le_iff₀ (mul_pos hc hL)).mp
    exact hM.trans (by exact_mod_cast (by omega : M ≤ n))
  have prob : 1-η ≤ ∑ j ∈ T', wordProb e n j := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Finset.prod_nonneg (fun k _ => epos (j k))))
    exact (sub_le_sub_left (hN n (by omega)).le 1).trans hprob
  obtain ⟨P,hS,hK,hX⟩ := code T'.card hT'
  obtain ⟨V,hV,hmass⟩ := select_mass E T'
  obtain ⟨C,hCS,hCK,hout⟩ := projected_code P hX (pureWordVector E n) V hV
  have hlog := Real.log_le_log (show 0 < (T'.card:ℝ) by exact_mod_cast (by omega : 0 < T'.card)) hp'
  rw [Real.log_exp] at hlog
  have hbits : Real.logb 2 T'.card ≤ n*c := by
    apply (div_le_iff₀ hL).mpr
    dsimp [b] at hlog; linarith
  have hbudget : (1+α)*c=H+δ := by rw [add_mul,one_mul,show α*c=δ/2 from div_mul_cancel₀ _ hc.ne']; dsimp [c]; ring
  refine ⟨C,?_,?_,?_⟩
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
      mul_le_mul_of_nonneg_left (hout w) (show 0 ≤ wordProb E.weight n w from Finset.prod_nonneg (fun j _ => E.nonnegative (w j))))
    simp_rw [show ∀ a x : ℝ, a*((1-η)*x) = (1-η)*(a*x) by intros; ring] at hh
    rw [← Finset.mul_sum,hmass] at hh
    apply le_trans _ hh
    have hsq := mul_le_mul_of_nonneg_left prob (show 0 ≤ 1-η by linarith)
    change 1-eps ≤ (1-η)*(∑ j ∈ T', wordProb e n j)
    nlinarith [sq_nonneg η]
  · rw [hCK]; apply (div_le_iff₀ hn').2
    apply (hK.trans (mul_le_mul_of_nonneg_left hbits (by linarith))).trans_eq
    rw [← hbudget]; ring
  · rw [hCS,hS]; apply (div_le_iff₀ hn').2
    apply hbits.trans
    dsimp [c]; nlinarith

lemma trivial_corner (E : PureEnsemble (Fin 1)) :
    RSPPureAchievable E (vnEntropy (ensembleMean E)) (vnEntropy (ensembleMean E)) := by
  classical
  have hH := (eigen_source E).2.2
  refine ⟨hH,hH,?_⟩
  intro ε he δ hd
  refine ⟨1,by decide,?_⟩; intro n hn
  let O := Fin n → Fin 1
  let V : Matrix O (Fin 1) ℂ := fun _ _ => 1
  have hV : Vᴴ*V=1 := by
    ext i j; have hij := Subsingleton.elim i j; subst j
    rw [Matrix.mul_apply]; simp [V,Matrix.conjTranspose_apply,O]
    change star (1:ℂ) = 1; simp
  let P : RSPCode (Fin n → Fin E.count) O :=
    { S := 1, Spos := by decide, K := 1, Kpos := by decide
      effect := fun _ _ => 1
      povm := fun _ => ⟨fun _ => Matrix.PosSemidef.one,by simp⟩
      decoder := fun _ => conjSuperop V
      channel := fun _ => ⟨1,fun _ => V,by simp [IsKrausFamily,hV],fun _ => by simp [conjSuperop,krausApply]⟩ }
  have ho w : P.output w=1 := by
    ext i j; have hij := Subsingleton.elim i j; subst j
    simp [RSPCode.output,RSPCode.branch,P,V,conjSuperop,Matrix.mul_apply,Matrix.conjTranspose_apply]
    change (V*(1:Matrix (Fin 1) (Fin 1) ℂ)) i 0 * star (1:ℂ) = 1
    rw [Matrix.mul_one]; simp [V]
  have ht w : (pureDensity (pureWordVector E n w)).trace = 1 := by
    have h := normalized_word E w
    have hsq : ‖pureWordVector E n w‖^2=1 := by rw [h,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    change (∑ j, (pureWordVector E n w j)*star (pureWordVector E n w j)) = 1
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,hsq,Complex.ofReal_one]
  refine ⟨P,?_,?_,?_⟩
  · have h : pureAverageOverlap E n P = 1 := by simp [pureAverageOverlap,ho,ht,wordProb,← Fintype.prod_sum,E.total]
    linarith
  · simp [P]; linarith
  · simp [P]; linarith

theorem entropy_corner {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d)) :
    RSPPureAchievable E (vnEntropy (ensembleMean E)) (vnEntropy (ensembleMean E)) := by
  by_cases h : 1 < d
  · exact entropy_corner_of_universal h E _root_.universal_corner_code
  · obtain rfl : d = 1 := by omega
    exact trivial_corner E

/-- Exact communication feasibility threshold, with a finite entanglement witness at equality. -/
theorem communication_threshold {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d)) (R : ℝ) :
    pureOperational E R ≠ ⊤ ↔ vnEntropy (ensembleMean E) ≤ R := by
  constructor
  · intro hf; by_contra! h; exact hf (entropy_infeasible E h)
  · intro h
    obtain ⟨hS,hS',protocol⟩ := entropy_corner hd E
    have ha : RSPPureAchievable E R (vnEntropy (ensembleMean E)) := by
      refine ⟨hS.trans h,hS',?_⟩; intro ε he δ hdlt
      obtain ⟨N,hN,hP⟩ := protocol ε he δ hdlt
      refine ⟨N,hN,?_⟩; intro n hn
      obtain ⟨P,hO,hK,hE⟩ := hP n hn
      exact ⟨P,hO,by linarith,hE⟩
    have bound : pureOperational E R ≤ ENNReal.ofReal (vnEntropy (ensembleMean E)) := sInf_le ⟨_,ha,rfl⟩
    exact (bound.trans_lt ENNReal.ofReal_lt_top).ne

/-- The constant auxiliary witnesses the same resource pair in the single-letter region. -/
theorem constant_aux_corner {d : ℕ} (E : PureEnsemble (Fin d)) :
    ∃ c : AuxChannel E.count 1,
      labelBobAuxInfo E.weight (fun i => pureDensity (E.vector i)) c = vnEntropy (ensembleMean E) ∧
      auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c = vnEntropy (ensembleMean E) := by
  let c : AuxChannel E.count 1 := ⟨fun _ _ => 1,by intros; norm_num,by intro; simp⟩
  have hw j : auxWeight E.weight c j = 1 := by simp [auxWeight,c,E.total]
  have hb : auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c = vnEntropy (ensembleMean E) := by
    simp [auxiliaryBobEntropy,conditionalBob,hw,c,ensembleMean]
  have hp i : vnEntropy (pureDensity (E.vector i)) = 0 := by
    have hi := idem (⟨E.vector i,E.normalized i⟩ : RSPVector (Fin d))
    have hz : (spectrum ℝ (pureDensity (E.vector i))).EqOn (fun x : ℝ => x*Real.logb 2 x) (fun _ => 0) := by
      intro x hx
      have hx' := hi.spectrum_subset ℝ hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl <;> simp
    simp [vnEntropy,cfc_congr hz]
  exact ⟨c,by simp [labelBobAuxInfo,labelAuxInfo,hb,hp,hw,c],hb⟩

/-- An arbitrary nonempty set of source words gives a Schmidt-rank-one code. -/
theorem code_for_words {d n : ℕ} (E : PureEnsemble (Fin d))
    (T : Finset (Fin n → Fin E.count)) (ht : T.Nonempty) :
    ∃ P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d), P.S = 1 ∧
      P.K = T.card ∧ (∑ w ∈ T, wordProb E.weight n w) ≤ pureAverageOverlap E n P := by
  classical
  let e := T.equivFin
  let pick (w) : T := if h : w ∈ T then ⟨w,h⟩ else ⟨ht.choose,ht.choose_spec⟩
  let x (w : Fin n → Fin E.count) : RSPVector (Fin n → Fin d) :=
    ⟨pureWordVector E n w, normalized_word E w⟩
  let P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d) :=
    { S := 1, Spos := by decide, K := T.card, Kpos := Finset.card_pos.mpr ht
      effect := fun w j => if j = e (pick w) then 1 else 0
      povm := fun w => ⟨fun j => by by_cases h : j = e (pick w) <;> simp [h, Matrix.PosSemidef.one, Matrix.PosSemidef.zero], by simp⟩
      decoder := fun j => conjSuperop (column (x (e.symm j).val).val)
      channel := fun j => prepare_channel _ }
  refine ⟨P,rfl,rfl,?_⟩
  have ho (w) : P.output w = pureDensity (x (pick w).val).val := by
    have hh (j) : P.branch w j = if j = e (pick w) then pureDensity (x (e.symm j).val).val else 0 := by
      by_cases h : j = e (pick w) <;> simp [P,RSPCode.branch,h,conjSuperop,pure_column]
    simp [RSPCode.output,hh]
  let ov w := (pureDensity (pureWordVector E n w) * P.output w).trace.re
  have good w (hw : w ∈ T) : ov w = 1 := by
    simp only [ov,ho,pick,dif_pos hw]
    change (pureDensity (x w).val * pureDensity (x w).val).trace.re = _
    rw [(idem (x w)).eq, pure_column, Matrix.trace_mul_comm, gram_one]; simp
  have pos w : 0 ≤ ov w := by
    simp only [ov,ho,pure_column]
    let X := column (pureWordVector E n w)
    let Y := column (x (pick w).val).val
    change 0 ≤ ((X*Xᴴ)*(Y*Yᴴ)).trace.re
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm X _,← Matrix.mul_assoc Xᴴ, Matrix.mul_assoc (Xᴴ*Y)]
    have h := (Matrix.posSemidef_self_mul_conjTranspose (Xᴴ*Y)).trace_nonneg
    simpa using (Complex.nonneg_iff.mp h).1
  change _ ≤ ∑ w, wordProb E.weight n w * ov w
  calc
    _ = ∑ w ∈ T, wordProb E.weight n w * ov w := Finset.sum_congr rfl (fun w hw => by rw [good w hw,mul_one])
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun w => mul_nonneg (Finset.prod_nonneg (fun j _ => E.nonnegative (w j))) (pos w))

/-- Classical source coding attains zero entanglement at the entropy endpoint. -/
theorem source_coding_zero {d : ℕ} (E : PureEnsemble (Fin d)) (R : ℝ)
    (hR : 0 ≤ R) (hH : classicalEntropy E.weight ≤ R) : pureOperational E R = 0 := by
  apply le_antisymm _ bot_le
  unfold pureOperational
  apply sInf_le
  refine ⟨0,⟨hR,le_rfl,?_⟩,by simp⟩
  intro eps he delta hd
  let b := (R+delta)*Real.log 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hb : classicalEntropy E.weight * Real.log 2 < b :=
    mul_lt_mul_of_pos_right (by linarith) hlog
  obtain ⟨r,hr0,hr1,typ⟩ := typical_words E.weight E.nonnegative E.total hb
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const (lt_min he zero_lt_one))
  refine ⟨max 1 N,by omega,?_⟩
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨T,hcard,hmass⟩ := typ n
  have hsmall := lt_min_iff.mp (hN n (by omega))
  have hT : T.Nonempty := by
    by_contra! hh
    rw [hh,Finset.sum_empty] at hmass
    linarith [hsmall.2]
  obtain ⟨P,hS,hK,hO⟩ := code_for_words E T hT
  refine ⟨P,by linarith [hsmall.1],?_,by simp [hS]; linarith⟩
  rw [hK,Real.logb]
  have hpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  have hlogK := Real.log_le_log hpos hcard
  rw [Real.log_exp] at hlogK
  apply (div_le_iff₀ hn').2
  apply (div_le_iff₀ hlog).2
  dsimp [b] at hlogK
  linarith



theorem label_entropy_nonneg {d : ℕ} (E : PureEnsemble (Fin d)) :
    0 ≤ classicalEntropy E.weight := by
  have h := entropy_formula E.weight
  have hsum : 0 ≤ ∑ i, E.weight i * (-Real.log (E.weight i)) := by
    apply Finset.sum_nonneg; intro i _
    have hi : E.weight i ≤ 1 := by
      rw [← E.total]; exact Finset.single_le_sum (fun j _ => E.nonnegative j) (Finset.mem_univ i)
    exact mul_nonneg (E.nonnegative _) (neg_nonneg.mpr (Real.log_nonpos (E.nonnegative _) hi))
  exact nonneg_of_mul_nonneg_left (h.trans_ge hsum) (Real.log_pos (by norm_num))

end HighRate
end

namespace HighRate
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
theorem entropy_bits_formula {m : ℕ} (p : Fin m → ℝ) :
    classicalEntropy p * Real.log 2 = ∑ i, p i * (-Real.log (p i)) := entropy_formula p
end HighRate

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HighRate
lemma entropy_idem {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (h : IsIdempotentElem A) : vnEntropy A = 0 := by
  have hz : (spectrum ℝ A).EqOn (fun x : ℝ => x * Real.logb 2 x) (fun _ => 0) := by
    intro x hx
    have hx' := h.spectrum_subset ℝ hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl <;> simp
  simp [vnEntropy,cfc_congr hz]


end HighRate
end
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
namespace AuxiliaryCover
/-- Deterministic covering by sampling a list from the marginal and averaging its missed mass. -/
theorem finite_cover {X J : Type} [Fintype X] [Fintype J] [DecidableEq J] [Nonempty J]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (pt : ∑ x,p x=1)
    (u : J → ℝ) (hu : ∀ j,0 ≤ u j) (ut : ∑ j,u j=1)
    (c : X → J → ℝ) (hc : ∀ x j,0 ≤ c x j) (ct : ∀ x,∑ j,c x j=1)
    (G : X → Finset J) (L : ℝ) (hL : 0<L) (cap : ∀ x j, j ∈ G x → c x j ≤ L*u j) (M : ℕ) :
    ∃ book : Fin M → J, (∑ x,p x*(if ∀ t,book t ∉ G x then 1 else 0 : ℝ)) ≤
      2*(∑ x,p x*(∑ j ∈ (G x)ᶜ,c x j)) + Real.exp (-(M:ℝ)/(2*L)) := by
  classical
  let s x := ∑ j ∈ G x,u j
  let v x := ∑ j ∈ G x,c x j
  have sv x : v x ≤ L*s x := by simpa only [s,v,Finset.mul_sum] using Finset.sum_le_sum (fun j hj => cap x j hj)
  have spos x : 0 ≤ s x := Finset.sum_nonneg (fun j _ => hu j)
  have s1 x : s x ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg (fun j => hu j)).trans_eq ut
  have vc x := (G x).sum_add_sum_compl (c x)
  have sc x := (G x).sum_add_sum_compl u
  have tail x : (1-s x)^M ≤ 2*(∑ j ∈ (G x)ᶜ,c x j)+Real.exp (-(M:ℝ)/(2*L)) := by
    by_cases hh : v x < 1/2
    · have hh' : 1 ≤ 2*(∑ j ∈ (G x)ᶜ,c x j) := by dsimp [v] at hh; linarith [vc x,ct x]
      exact (pow_le_one₀ (sub_nonneg.mpr (s1 x)) (by linarith [spos x])).trans (by linarith [Real.exp_pos (-(M:ℝ)/(2*L))])
    have lower : 1/(2*L) ≤ s x := (div_le_iff₀ (by linarith)).mpr (by linarith [sv x])
    have expb : 1-s x ≤ Real.exp (-s x) := by linarith [Real.add_one_le_exp (-s x)]
    have powb := pow_le_pow_left₀ (sub_nonneg.mpr (s1 x)) expb M
    rw [← Real.exp_nat_mul] at powb
    have he : (M:ℝ)*(-s x) ≤ -(M:ℝ)/(2*L) := by
      have := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg M : (0:ℝ) ≤ M)
      simpa only [one_div,div_eq_mul_inv,neg_mul,mul_neg,neg_le_neg_iff,one_mul] using this
    exact (powb.trans (Real.exp_le_exp.mpr he)).trans (by linarith [Finset.sum_nonneg (s:=(G x)ᶜ) (fun j _ => hc x j)])
  let W (b : Fin M → J) := ∏ t,u (b t)
  let miss (b : Fin M → J) := ∑ x,p x*(if ∀ t,b t ∉ G x then 1 else 0 : ℝ)
  have wt : ∑ b,W b=1 := by simp [W,← Fintype.prod_sum,ut]
  have ind x : ∑ b,W b*(if ∀ t,b t ∉ G x then 1 else 0 : ℝ) = (1-s x)^M := by
    have h x : ∑ j,(if j ∉ G x then u j else 0) = 1-s x := by
      rw [← Finset.sum_filter]; change (∑ j ∈ _,u j) = _
      have eq : Finset.univ.filter (fun j => j ∉ G x) = (G x)ᶜ := by ext; simp
      rw [eq]; dsimp [s]; linarith [sc x,ut]
    have hh (b : Fin M → J) : W b*(if ∀ t,b t ∉ G x then 1 else 0 : ℝ) =
        ∏ t,(if b t ∉ G x then u (b t) else 0) := by rw [Fintype.prod_ite_zero]; split <;> simp_all [W]
    simp_rw [hh]; rw [← Fintype.prod_sum (fun (_ : Fin M) j => if j ∉ G x then u j else 0)]; simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ miss Finset.univ_nonempty
  refine ⟨b,?_⟩
  calc
    miss b = ∑ k,W k*miss b := by rw [← Finset.sum_mul,wt,one_mul]
    _ ≤ ∑ k,W k*miss k := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hb _ (Finset.mem_univ _)) (Finset.prod_nonneg fun i _ => hu _))
    _ = ∑ x,p x*(1-s x)^M := by
      simp only [miss,Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [← ind,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ ∑ x,p x*(2*(∑ j ∈ (G x)ᶜ,c x j)+Real.exp (-(M:ℝ)/(2*L))) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (tail x) (hp x))
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,pt,one_mul,Finset.mul_sum] <;> congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
open Filter Topology
lemma tilt {X : Type} [Fintype X] (p a : X → ℝ) (ht : ∑ i, p i = 1) {b : ℝ}
    (hb : ∑ i, p i * a i < b) :
    ∃ s : ℝ, 0 < s ∧ (∑ i, p i * Real.exp (s*(a i-b))) < 1 := by
  let F (s : ℝ) := ∑ i, p i * Real.exp (s*(a i-b))
  have hD : HasDerivAt F (∑ i, p i * (a i-b)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (a i-b)).exp).const_mul (p i))
  have hneg : ∑ i, p i * (a i-b) < 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul]; linarith
  obtain ⟨s,hs,h⟩ := (Filter.Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)
    (hD.tendsto_slope_zero_right.eventually_lt_const hneg)).exists
  have h0 : F 0 = 1 := by simp [F,ht]
  simp only [zero_add,smul_eq_mul,h0] at h
  exact ⟨s,hs,by change F s < 1; nlinarith [inv_pos.mpr hs]⟩

private lemma chain {m k : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (c : AuxChannel m k) :
    labelAuxInfo p c * Real.log 2 = (∑ j, Real.negMulLog (auxWeight p c j)) -
      ∑ i, p i * ∑ j, Real.negMulLog (c.prob i j) := by
  let x i j := p i * c.prob i j
  let q := auxWeight p c
  have col j : ∑ i, x i j = q j := rfl
  have bound i j : x i j ≤ q j := Finset.single_le_sum (fun a _ => mul_nonneg (hp a) (c.nonneg a j)) (Finset.mem_univ i)
  have fac i j : q j * (x i j / q j) = x i j := by
    by_cases h : q j = 0
    · have hz := le_antisymm ((bound i j).trans h.le) (mul_nonneg (hp i) (c.nonneg i j)); simp [h,hz]
    · field_simp
  have rev j : q j * ∑ i, Real.negMulLog (x i j / q j) =
      (∑ i, Real.negMulLog (x i j)) - Real.negMulLog (q j) := by
    by_cases h : q j = 0
    · have hh i := le_antisymm ((bound i j).trans h.le) (mul_nonneg (hp i) (c.nonneg i j))
      simp [h,hh]
    have hh i := Real.negMulLog_mul (q j) (x i j / q j)
    simp_rw [fac] at hh
    have eq i : q j * Real.negMulLog (x i j / q j) = Real.negMulLog (x i j) - (x i j / q j) * Real.negMulLog (q j) := by linarith [hh i]
    rw [Finset.mul_sum]; simp_rw [eq]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,col,div_self h,one_mul]
  have row i : ∑ j, Real.negMulLog (x i j) = Real.negMulLog (p i) + p i * ∑ j, Real.negMulLog (c.prob i j) := by
    simp only [x,Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,c.total,one_mul]
  have ent {l} (a : Fin l → ℝ) : classicalEntropy a * Real.log 2 = ∑ i, Real.negMulLog (a i) := by
    simp [HighRate.entropy_bits_formula,Real.negMulLog]
  change (classicalEntropy p - ∑ j, q j * classicalEntropy (fun i => x i j / q j)) * _ = _
  rw [sub_mul,ent,Finset.sum_mul]; simp_rw [mul_assoc,ent,rev]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f := fun j i => Real.negMulLog (x i j))]
  simp_rw [row]; rw [Finset.sum_add_distrib]; ring


def conditionalWord {m k n : ℕ} (c : AuxChannel m k) (x : Fin n → Fin m) (y : Fin n → Fin k) :=
  ∏ t,c.prob (x t) (y t)

/-- The upper information-density tail for a memoryless mission auxiliary. -/
theorem likelihood_tail {m k} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (pt : ∑ i,p i=1)
    (c : AuxChannel m k) {b : ℝ} (hb : labelAuxInfo p c * Real.log 2 < b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n,
      ∑ x, wordProb p n x * ∑ y : Fin n → Fin k,
        (if Real.exp (n*b)*wordProb (auxWeight p c) n y < conditionalWord c x y then conditionalWord c x y else 0) ≤ r^n := by
  let u := auxWeight p c
  let j (v : Fin m × Fin k) := p v.1 * c.prob v.1 v.2
  let a (v : Fin m × Fin k) := Real.log (c.prob v.1 v.2) - Real.log (u v.2)
  have total : ∑ v,j v=1 := by simp [j,Fintype.sum_prod_type,← Finset.mul_sum,c.total,pt]
  have mean : ∑ v,j v*a v = labelAuxInfo p c * Real.log 2 := by
    rw [chain p hp c]; simp only [j,a,Fintype.sum_prod_type,mul_sub,Finset.sum_sub_distrib]
    have h1 : ∑ i,∑ l,p i*c.prob i l*Real.log (c.prob i l) =
        -(∑ i,p i*∑ l,Real.negMulLog (c.prob i l)) := by
      simp [Real.negMulLog,Finset.mul_sum,mul_assoc,Finset.sum_neg_distrib]
    have h2 : ∑ i,∑ l,p i*c.prob i l*Real.log (u l) = -∑ l,Real.negMulLog (u l) := by
      rw [Finset.sum_comm]; simp [← Finset.sum_mul,u,auxWeight,Real.negMulLog,Finset.sum_neg_distrib]
    rw [h1,h2]; dsimp [u]; ring
  obtain ⟨s,hs,ht⟩ := tilt j a total (mean.trans_lt hb)
  let f (i : Fin m) (l : Fin k) := j (i,l)*Real.exp (s*(a (i,l)-b))
  refine ⟨∑ i,∑ l,f i l,Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun l _ => mul_nonneg (mul_nonneg (hp i) (c.nonneg i l)) (Real.exp_pos _).le)),by simpa [f,Fintype.sum_prod_type] using ht,?_⟩
  intro n
  let P := wordProb p n
  let U := wordProb u n
  let C := conditionalWord (n:=n) c
  have pp x : 0 ≤ P x := Finset.prod_nonneg (fun t _ => hp _)
  have cp x y : 0 ≤ C x y := Finset.prod_nonneg (fun t _ => c.nonneg _ _)
  have up l : 0 ≤ u l := Finset.sum_nonneg (fun i _ => mul_nonneg (hp _) (c.nonneg _ _))
  have fp (x : Fin n → Fin m) (y : Fin n → Fin k) : 0 ≤ ∏ t, f (x t) (y t) := Finset.prod_nonneg (fun t _ =>
    mul_nonneg (mul_nonneg (hp _) (c.nonneg _ _)) (Real.exp_pos _).le)
  have point (x : Fin n → Fin m) (y : Fin n → Fin k) : P x*(if Real.exp (n*b)*U y < C x y then C x y else 0) ≤ ∏ t,f (x t) (y t) := by
    split
    · rename_i h
      by_cases hx : P x=0
      · simpa [hx] using fp x y
      have cy : 0<C x y := (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun t _ => up _))).trans_lt h
      have hci t : c.prob (x t) (y t) ≠ 0 := (Finset.prod_ne_zero_iff.mp cy.ne') t (Finset.mem_univ t)
      have hpi t : p (x t) ≠ 0 := (Finset.prod_ne_zero_iff.mp hx) t (Finset.mem_univ t)
      have hui t : 0 < u (y t) := (mul_pos (lt_of_le_of_ne (hp _) (Ne.symm (hpi t)))
        (lt_of_le_of_ne (c.nonneg _ _) (Ne.symm (hci t)))).trans_le
        (Finset.single_le_sum (fun i _ => mul_nonneg (hp i) (c.nonneg i (y t))) (Finset.mem_univ _))
      have uy : 0<U y := Finset.prod_pos (fun t _ => hui t)
      have hl := Real.log_lt_log (mul_pos (Real.exp_pos _) uy) h
      rw [Real.log_mul (Real.exp_pos _).ne' uy.ne',Real.log_exp] at hl
      have hh : n*b ≤ ∑ t,a (x t,y t) := by
        simp only [a,Finset.sum_sub_distrib,← Real.log_prod (fun t _ => hci t),← Real.log_prod (fun t _ => (hui t).ne')]
        change _ ≤ Real.log (C x y)-Real.log (U y); linarith
      have eq : (∏ t,f (x t) (y t)) = P x*C x y*Real.exp (s*((∑ t,a (x t,y t))-n*b)) := by
        simp [P,C,f,j,wordProb,conditionalWord,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
      rw [eq]; exact le_mul_of_one_le_right (mul_nonneg (pp x) cy.le) (Real.one_le_exp (mul_nonneg hs.le (sub_nonneg.mpr hh)))
    · simpa using fp x y
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => Finset.sum_le_sum (s:=Finset.univ) (fun y _ => point x y))
  simp only [← Finset.mul_sum] at h
  have inner (x : Fin n → Fin m) : (∑ y : Fin n → Fin k,∏ t,f (x t) (y t)) = ∏ t,∑ l,f (x t) l := (Fintype.prod_sum _).symm
  simp_rw [inner] at h
  simpa [← Fintype.prod_sum (fun (_ : Fin n) i => ∑ l,f i l),P,C,U,u] using h

/-- Arbitrary admissible source/auxiliary pairs are covered at the mutual information rate. -/
theorem iid_cover {m k} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (pt : ∑ i,p i=1)
    (c : AuxChannel m k) {b : ℝ} (hb : labelAuxInfo p c * Real.log 2 < b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n M (G : (Fin n → Fin m) → Finset (Fin n → Fin k)),
      ∃ book : Fin M → (Fin n → Fin k),
        (∑ x,wordProb p n x*(if ∀ t,book t ∉ G x then 1 else 0 : ℝ)) ≤
        2*((∑ x,wordProb p n x* ∑ y ∈ (G x)ᶜ,conditionalWord c x y)+r^n) +
          Real.exp (-(M:ℝ)/(2*Real.exp (n*b))) := by
  classical
  obtain ⟨r,hr,hr',htail⟩ := likelihood_tail p hp pt c hb
  refine ⟨r,hr,hr',?_⟩
  intro n M G
  have km : 0 < k := by
    by_contra! hk
    have hi : 0 < m := by
      by_contra! hh; have h0 : m=0 := by omega
      haveI : IsEmpty (Fin m) := h0 ▸ inferInstance
      simpa using pt
    have h0 : k=0 := by omega
    haveI : IsEmpty (Fin k) := h0 ▸ inferInstance
    simpa using c.total ⟨0,hi⟩
  letI : Nonempty (Fin k) := ⟨⟨0,km⟩⟩
  let P := wordProb p n
  let U := wordProb (auxWeight p c) n
  let C := conditionalWord (n:=n) c
  let L := Real.exp (n*b)
  let A x := (G x).filter (fun y => C x y ≤ L*U y)
  have up j : 0 ≤ auxWeight p c j := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (c.nonneg i j))
  have ut : ∑ j,auxWeight p c j=1 := by unfold auxWeight; rw [Finset.sum_comm]; simp [← Finset.mul_sum,c.total,pt]
  have pp x : 0 ≤ P x := Finset.prod_nonneg (fun t _ => hp _)
  have cp x y : 0 ≤ C x y := Finset.prod_nonneg (fun t _ => c.nonneg _ _)
  obtain ⟨book,miss⟩ := finite_cover P pp (by simp [P,wordProb,← Fintype.prod_sum,pt])
    U (fun y => Finset.prod_nonneg (fun t _ => up _)) (by simp [U,wordProb,← Fintype.prod_sum,ut])
    C cp (fun x => by simp [C,conditionalWord,← Fintype.prod_sum,c.total]) A L (Real.exp_pos _)
    (fun x j hj => (Finset.mem_filter.mp hj).2) M
  have bound x : (∑ y ∈ (A x)ᶜ,C x y) ≤ (∑ y ∈ (G x)ᶜ,C x y) +
      ∑ y,if L*U y < C x y then C x y else 0 := by
    have flag (S : Finset (Fin n → Fin k)) : (∑ y ∈ Sᶜ,C x y) = ∑ y, if y ∉ S then C x y else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [flag,flag,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro y _
    by_cases h : y ∈ G x <;> by_cases hc' : C x y ≤ L*U y <;> simp [A,h,hc',lt_iff_not_ge,cp]
  have ba := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (bound x) (pp x))
  simp only [mul_add,Finset.sum_add_distrib] at ba
  have ht := htail n
  change (∑ x,P x*∑ y,if L*U y < C x y then C x y else 0) ≤ r^n at ht
  refine ⟨book,?_⟩
  have inc x : (if ∀ t,book t ∉ G x then 1 else 0 : ℝ) ≤ (if ∀ t,book t ∉ A x then 1 else 0) := by
    by_cases h : ∀ t,book t ∉ G x
    · have ha t : book t ∉ A x := fun h' => h t (Finset.mem_filter.mp h').1
      simp [ha,h]
    · simp [h]; split <;> norm_num
  apply (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (inc x) (pp x))).trans
  apply miss.trans; change 2*_+Real.exp _ ≤ 2*((∑ x,P x*∑ y ∈ (G x)ᶜ,C x y)+r^n)+Real.exp _
  linarith

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
/-- Conditional protocols share both resource sizes; Bob knows the auxiliary word. -/
structure Family (X J O : Type) [Fintype O] [DecidableEq O] where
  S : ℕ
  Spos : 0 < S
  K : ℕ
  Kpos : 0 < K
  effect : J → X → Fin K → Matrix (Fin S) (Fin S) ℂ
  povm : ∀ y x, IsPOVM (effect y x)
  decoder : J → Fin K → Superop (Fin S) O
  channel : ∀ y j, IsChannel (decoder y j)

def Family.code {X J O} [Fintype O] [DecidableEq O] (F : Family X J O) (y : J) : RSPCode X O :=
  ⟨F.S,F.Spos,F.K,F.Kpos,F.effect y,F.povm y,F.decoder y,F.channel y⟩

theorem compile_book {X J O} [Fintype O] [DecidableEq O] (F : Family X J O) {M : ℕ} (hm : 0 < M)
    (book : Fin M → J) (pick : X → Fin M) :
    ∃ Q : RSPCode X O, Q.K=M*F.K ∧ Q.S=F.S ∧ ∀ x,Q.output x=(F.code (book (pick x))).output x := by
  classical
  let e : Fin (M*F.K) ≃ Fin M × Fin F.K := finProdFinEquiv.symm
  let B x (z : Fin M × Fin F.K) := if z.1=pick x then F.effect (book (pick x)) x z.2 else 0
  let Q : RSPCode X O := {
    S := F.S, Spos := F.Spos, K := M*F.K, Kpos := Nat.mul_pos hm F.Kpos
    effect := fun x j => B x (e j), decoder := fun j => F.decoder (book (e j).1) (e j).2
    channel := fun j => F.channel _ _
    povm := fun x => ⟨fun j => by
      change (if (e j).1=pick x then F.effect (book (pick x)) x (e j).2 else 0).PosSemidef; split
      · exact (F.povm _ _).1 _
      · exact Matrix.PosSemidef.zero, by
      rw [e.sum_comp (B x),Fintype.sum_prod_type]
      unfold B; rw [Finset.sum_comm]; simpa using (F.povm (book (pick x)) x).2⟩ }
  refine ⟨Q,rfl,rfl,?_⟩
  intro x
  have zero y j : F.decoder y j 0=0 := by obtain ⟨_,V,_,hh⟩ := F.channel y j; simp [hh,krausApply]
  have branch j : Q.branch x j = if (e j).1=pick x then (F.code (book (pick x))).branch x (e j).2 else 0 := by
    by_cases h : (e j).1=pick x <;> simp [Q,RSPCode.branch,B,h,Family.code,zero] <;> rfl
  simp only [RSPCode.output,branch]
  rw [e.sum_comp (fun z => if z.1=pick x then (F.code (book (pick x))).branch x z.2 else 0),Fintype.sum_prod_type]
  rw [Finset.sum_comm]; simp; rfl

private lemma score_pos {d n} (E : PureEnsemble (Fin d)) (P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d)) x :
    0 ≤ (pureDensity (pureWordVector E n x)*P.output x).trace.re := by
  have ho : (P.output x).PosSemidef := by
    apply posSemidef_sum; intro j _
    obtain ⟨_,V,_,h⟩ := P.channel j
    unfold RSPCode.branch; rw [h]
    exact posSemidef_sum _ (fun v _ => (((P.povm x).1 j).transpose.smul (inv_nonneg.mpr
      (by exact_mod_cast Nat.zero_le P.S))).mul_mul_conjTranspose_same _)
  have ht := Matrix.posSemidef_vecMulVec_self_star (pureWordVector E n x).ofLp
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  change _ = _ at hZ
  change 0 ≤ ((Matrix.vecMulVec (pureWordVector E n x).ofLp (star (pureWordVector E n x).ofLp))*P.output x).trace.re
  rw [hZ,Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (ho.mul_mul_conjTranspose_same Z).trace_nonneg).1

/-- Select a conditional protocol on the transmitted list, preserving its rank. -/
theorem compile_good {d k n M} (E : PureEnsemble (Fin d))
    (F : Family (Fin n → Fin E.count) (Fin n → Fin k) (Fin n → Fin d)) (hm : 0<M)
    (book : Fin M → (Fin n → Fin k)) (G : (Fin n → Fin E.count) → Finset (Fin n → Fin k))
    {η : ℝ} (hη : 0 ≤ η) (hs : ∀ x y, y ∈ G x → 1-η ≤ (pureDensity (pureWordVector E n x)*(F.code y).output x).trace.re) :
    ∃ Q : RSPCode (Fin n → Fin E.count) (Fin n → Fin d), Q.K=M*F.K ∧ Q.S=F.S ∧
      1-η-(∑ x,wordProb E.weight n x*(if ∀ t,book t ∉ G x then 1 else 0 : ℝ)) ≤ pureAverageOverlap E n Q := by
  classical
  let pick x := if h : ∃ j,book j ∈ G x then h.choose else (⟨0,hm⟩ : Fin M)
  obtain ⟨Q,hk,he,hout⟩ := compile_book F hm book pick
  refine ⟨Q,hk,he,?_⟩
  let p := wordProb E.weight n
  have pt : ∑ x,p x=1 := by simp [p,wordProb,← Fintype.prod_sum,E.total]
  have hpoint x : 1-η-(if ∀ t,book t ∉ G x then 1 else 0 : ℝ) ≤
      (pureDensity (pureWordVector E n x)*Q.output x).trace.re := by
    rw [hout]
    by_cases h : ∃ j,book j ∈ G x
    · have h' : ¬∀ j,book j ∉ G x := by simpa using h
      simp only [pick,dif_pos h,if_neg h',sub_zero]
      exact hs _ _ h.choose_spec
    · have h' : ∀ j,book j ∉ G x := by simpa using h
      simp only [if_pos h']; linarith [score_pos E (F.code (book (pick x))) x]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (hpoint x)
    (show 0 ≤ p x from Finset.prod_nonneg (fun t _ => E.nonnegative _)))
  simpa only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,pt,one_mul,p,pureAverageOverlap] using hh

theorem info_nonneg {m k} (p : Fin m → ℝ) (hp : ∀ i,0 ≤ p i) (ht : ∑ i,p i=1) (c : AuxChannel m k) :
    0 ≤ labelAuxInfo p c := by
  have h j : ∑ i,p i*Real.negMulLog (c.prob i j) ≤ Real.negMulLog (auxWeight p c j) :=
    Real.concaveOn_negMulLog.le_map_sum (fun i _ => hp i) ht (fun i _ => c.nonneg i j)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  rw [Finset.sum_comm] at hh
  simp only [← Finset.mul_sum] at hh
  have hu : 0 ≤ labelAuxInfo p c * Real.log 2 := by rw [chain p hp c]; exact sub_nonneg.mpr hh
  exact nonneg_of_mul_nonneg_left hu (Real.log_pos (by norm_num))

/-- Both parties know the auxiliary word. The protocol succeeds on a set of joint mass 1−ε. -/
def ConditionalAchievable {d k} (E : PureEnsemble (Fin d)) (c : AuxChannel E.count k) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∃ (F : Family (Fin n → Fin E.count) (Fin n → Fin k) (Fin n → Fin d))
      (G : (Fin n → Fin E.count) → Finset (Fin n → Fin k)),
      (∑ x,wordProb E.weight n x * ∑ y ∈ (G x)ᶜ, conditionalWord c x y) ≤ ε ∧
      (∀ x y, y ∈ G x → 1-ε ≤ (pureDensity (pureWordVector E n x)*(F.code y).output x).trace.re) ∧
      Real.logb 2 F.K / n ≤ t+δ ∧ Real.logb 2 F.S / n ≤ t+δ

theorem remove_auxiliary {d k} (E : PureEnsemble (Fin d)) (c : AuxChannel E.count k) {t : ℝ}
    (h : ConditionalAchievable E c t) : RSPPureAchievable E (labelAuxInfo E.weight c+t) t := by
  let I := labelAuxInfo E.weight c
  have hi : 0 ≤ I := info_nonneg _ E.nonnegative E.total _
  refine ⟨add_nonneg hi h.1,h.1,?_⟩
  intro ε hε δ hδ
  let L := Real.log 2
  have hl : 0<L := Real.log_pos (by norm_num)
  let b := (I+δ/4)*L
  let B := (I+δ/2)*L
  have hb : I*L < b := by dsimp [b]; nlinarith
  have hB : 0 < B := mul_pos (by linarith) hl
  have diff : 0 < B-b := by dsimp [B,b]; nlinarith
  obtain ⟨r,hr,hr',cover⟩ := iid_cover E.weight E.nonnegative E.total c hb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually_lt_const (by linarith : 0 < ε/8))
  obtain ⟨T,hT,good⟩ := h.2 (ε/8) (by linarith) (δ/4) (by linarith)
  obtain ⟨A,hA⟩ := exists_nat_ge (4/δ)
  obtain ⟨D,hD⟩ := exists_nat_ge (2*(8/ε)/(B-b))
  refine ⟨max T (max N (max A D)),by omega,?_⟩
  intro n hn
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hAn : (A:ℝ) ≤ n := by exact_mod_cast (by omega : A ≤ n)
  have hDn : (D:ℝ) ≤ n := by exact_mod_cast (by omega : D ≤ n)
  obtain ⟨F,G,hbad,hscore,hK,hS⟩ := good n (by omega)
  let M := ⌈Real.exp (n*B)⌉₊
  have Mpos : 0<M := Nat.ceil_pos.mpr (Real.exp_pos _)
  have Ml : Real.exp (n*B) ≤ M := Nat.le_ceil _
  have Mu : (M:ℝ) ≤ 2*Real.exp (n*B) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (n*B) from (Real.exp_pos _).le)
    have h1 := Real.one_le_exp (mul_nonneg np.le hB.le); dsimp [M]; linarith
  have Mlog : Real.logb 2 M / n ≤ I+3*δ/4 := by
    apply (div_le_iff₀ np).2
    apply (div_le_iff₀ hl).2
    have hm := Real.log_le_log (show 0 < (M:ℝ) by exact_mod_cast Mpos) Mu
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hm
    have hx := (div_le_iff₀ hδ).mp (hA.trans hAn)
    change L+n*B ≥ Real.log M at hm
    dsimp [B] at hm
    nlinarith [mul_le_mul_of_nonneg_right hx hl.le]
  have ratio : 8/ε ≤ (M:ℝ)/(2*Real.exp (n*b)) := by
    have hx := (div_le_iff₀ diff).mp (hD.trans hDn)
    have he := Real.add_one_le_exp (n*(B-b))
    rw [mul_sub,Real.exp_sub] at he
    have hh : 2*(8/ε) ≤ Real.exp (n*B)/Real.exp (n*b) := by linarith
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [(le_div_iff₀ (Real.exp_pos _)).mp hh]
  have ex : Real.exp (-(M:ℝ)/(2*Real.exp (n*b))) ≤ ε/8 := by
    rw [neg_div,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    have hh := Real.add_one_le_exp ((M:ℝ)/(2*Real.exp (n*b)))
    rw [inv_div]; linarith
  obtain ⟨book,hbook⟩ := cover n M G
  obtain ⟨Q,hk,hs,hov⟩ := compile_good E F Mpos book G (by linarith : 0 ≤ ε/8) hscore
  refine ⟨Q,?_,?_,?_⟩
  · have hrn := hN n (by omega)
    dsimp only [b] at ex hbook
    linarith
  · rw [hk,Nat.cast_mul,Real.logb_mul (by exact_mod_cast Mpos.ne') (by exact_mod_cast F.Kpos.ne'),add_div]
    change _ ≤ I+t+δ; linarith
  · rw [hs]; linarith

end AuxiliaryCover
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
namespace HighRate
theorem code_from_conditional {d k} (E : PureEnsemble (Fin d)) (c : AuxChannel E.count k) (R : ℝ)
    (hc : labelBobAuxInfo E.weight (fun i => pureDensity (E.vector i)) c ≤ R)
    (h : AuxiliaryCover.ConditionalAchievable E c (auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c)) :
    RSPPureAchievable E R (auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c) := by
  have pH i : vnEntropy (pureDensity (E.vector i)) = 0 := entropy_idem (idem (⟨_,E.normalized i⟩ : RSPVector (Fin d)))
  simp only [labelBobAuxInfo,pH,mul_zero,Finset.sum_const_zero,sub_zero] at hc
  obtain ⟨hr,ht,codes⟩ := AuxiliaryCover.remove_auxiliary E c h
  refine ⟨hr.trans hc,ht,?_⟩
  intro ε hε δ hδ
  obtain ⟨N,hN,hC⟩ := codes ε hε δ hδ
  refine ⟨N,hN,?_⟩; intro n hn
  obtain ⟨P,hO,hK,hS⟩ := hC n hn
  exact ⟨P,hO,by linarith,hS⟩
end HighRate
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Filter Topology
namespace HighRate

private def cp {k d : ℕ} (p : Fin k → Fin d → ℝ) {n} (y : Fin n → Fin k) (z : Fin n → Fin d) :=
  ∏ i,p (y i) (z i)

theorem conditional_typical {k d} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (wt : ∑ j,w j=1)
    (e : Fin k → Fin d → ℝ) (he : ∀ j l,0 ≤ e j l) (et : ∀ j,∑ l,e j l=1)
    {b : ℝ} (hb : (∑ j,w j*classicalEntropy (e j))*Real.log 2 < b) :
    ∃ r : ℝ, 0 ≤ r ∧ r<1 ∧ ∀ n : ℕ, ∃ T : (Fin n → Fin k) → Finset (Fin n → Fin d),
      (∀ y,((T y).card:ℝ) ≤ Real.exp (n*b)) ∧
      1-r^n ≤ ∑ y,wordProb w n y * ∑ z ∈ T y,cp e y z := by
  classical
  let p (v : Fin k × Fin d) := w v.1*e v.1 v.2
  let a (v : Fin k × Fin d) := -Real.log (e v.1 v.2)
  have pt : ∑ v,p v=1 := by simp [p,Fintype.sum_prod_type,← Finset.mul_sum,et,wt]
  have mean : ∑ v,p v*a v = (∑ j,w j*classicalEntropy (e j))*Real.log 2 := by
    simp only [p,a,Fintype.sum_prod_type,Finset.sum_mul,mul_assoc,entropy_formula,Finset.mul_sum]
  obtain ⟨s,hs,hr⟩ := AuxiliaryCover.tilt p a pt (mean.trans_lt hb)
  let f j l := w j * e j l * Real.exp (s*(a (j,l)-b))
  let r := ∑ j,∑ l,f j l
  have fp j l : 0 ≤ f j l := mul_nonneg (mul_nonneg (hw _) (he _ _)) (Real.exp_pos _).le
  refine ⟨r,Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => fp j l)),by simpa [r,p,f,Fintype.sum_prod_type] using hr,?_⟩
  intro n
  let T (y : Fin n → Fin k) := Finset.univ.filter (fun z => Real.exp (-(n*b)) ≤ cp e y z)
  have pos y z : 0 ≤ @cp k d e n y z := Finset.prod_nonneg (fun i _ => he _ _)
  have tot (y : Fin n → Fin k) : ∑ z,cp e y z=1 := by simp [cp,← Fintype.prod_sum,et]
  have WP y : 0 ≤ wordProb w n y := Finset.prod_nonneg (fun i _ => hw _)
  have Wt : ∑ y,wordProb w n y=1 := by simp [wordProb,← Fintype.prod_sum,wt]
  refine ⟨T,?_,?_⟩
  · intro y
    have bound := (Finset.sum_le_sum (s:=T y) fun z hz => (Finset.mem_filter.mp hz).2).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun z => pos y z).trans_eq (tot y))
    rw [Finset.sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv] at bound
    simpa using (div_le_iff₀ (Real.exp_pos _)).mp bound
  have bad (y : Fin n → Fin k) (z : Fin n → Fin d) (hz : z ∈ (T y)ᶜ) :
      wordProb w n y * cp e y z ≤ ∏ i,f (y i) (z i) := by
    by_cases h : cp e y z = 0
    · simpa [h] using Finset.prod_nonneg (s:=Finset.univ) (fun i _ => fp (y i) (z i))
    have pn := lt_of_le_of_ne (pos y z) (Ne.symm h)
    have le : cp e y z < Real.exp (-(n*b)) := by simpa [T] using hz
    have hlog := (Real.log_lt_iff_lt_exp pn).mpr le
    have exactL : ∑ i,a (y i,z i) = -Real.log (cp e y z) := by
      simp only [a,Finset.sum_neg_distrib,cp,Real.log_prod (fun i _ => (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i))]
    have tilted : (∏ i,f (y i) (z i)) = wordProb w n y * cp e y z * Real.exp (s*((∑ i,a (y i,z i))-n*b)) := by
      simp [f,wordProb,cp,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
    rw [tilted]; apply le_mul_of_one_le_right (mul_nonneg (WP _) pn.le)
    exact Real.one_le_exp (mul_nonneg hs.le (by rw [exactL]; linarith))
  have inner y : wordProb w n y * ∑ z ∈ (T y)ᶜ,cp e y z ≤ ∏ i,∑ l,f (y i) l := by
    rw [Finset.mul_sum,Fintype.prod_sum]
    exact (Finset.sum_le_sum (fun z hz => bad y z hz)).trans (Finset.sum_le_univ_sum_of_nonneg
      (fun z => Finset.prod_nonneg (fun i _ => fp _ _)))
  have tail := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => inner y)
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => ∑ l,f j l)] at tail
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at tail
  have part y := (T y).sum_add_sum_compl (cp e y)
  have eq y : wordProb w n y*(∑ z ∈ T y,cp e y z)+wordProb w n y*(∑ z ∈ (T y)ᶜ,cp e y z)=wordProb w n y := by
    rw [← mul_add,part,tot,mul_one]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => eq y)
  rw [Finset.sum_add_distrib,Wt] at hh
  dsimp only [r]; linarith

private theorem variable_spectral {k d n} (F : Fin k → PureEnsemble (Fin d)) (y : Fin n → Fin k) :
    ∃ U : Matrix.unitaryGroup (Fin n → Fin d) ℂ,
      tensor (fun i => ensembleMean (F (y i))) = Unitary.conjStarAlgAut ℂ _ U
        (diagonal fun z => ((cp (fun j => (mean_pos (F j)).1.eigenvalues) y z : ℝ):ℂ)) := by
  let V i := (mean_pos (F (y i))).1.eigenvectorUnitary.val
  let U := tensor V
  have mul (P Q : Fin n → Matrix (Fin d) (Fin d) ℂ) :
      tensor P * tensor Q = tensor (fun i => P i*Q i) := by
    ext x z; simp [tensor,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]
  have starV : Uᴴ = tensor (fun i => (V i)ᴴ) := by ext; simp [U,tensor,Matrix.conjTranspose_apply]
  have gram i : V i * (V i)ᴴ = 1 := Unitary.coe_mul_star_self _
  have un : U * Uᴴ = 1 := by
    rw [starV,mul V]; simp only [gram]
    simpa using (tensor_scalar (n:=n) (d:=d) 1)
  let e j := (mean_pos (F j)).1.eigenvalues
  let B i := diagonal (fun l => ((e (y i) l : ℝ):ℂ))
  have eq i : ensembleMean (F (y i)) = V i * B i * (V i)ᴴ := (mean_pos _).1.spectral_theorem
  have diag : tensor B = diagonal (fun z => ((cp e y z : ℝ):ℂ)) := by
    ext x z; change (∏ i, B i (x i) (z i)) = _
    by_cases h : x=z
    · subst z; simp [B,cp]
    · simp [B,Matrix.diagonal_apply,h,Fintype.prod_ite_zero,← funext_iff]
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff.mpr un⟩,?_⟩
  simp only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,starV,← diag,mul,U]
  simp_rw [eq]
  change _ = tensor V * diagonal (fun z => ((cp e y z:ℝ):ℂ)) * tensor (fun i => (V i)ᴴ)
  rw [← diag,mul,mul]

private theorem selected_mass {d k n} (E : PureEnsemble (Fin d))
    (q : Fin k → Fin E.count → ℝ) (F : Fin k → PureEnsemble (Fin d))
    (hF : ∀ j, ensembleMean (F j)=∑ i,(q j i:ℂ) • pureDensity (E.vector i))
    (y : Fin n → Fin k) (T : Finset (Fin n → Fin d)) :
    ∃ V : Matrix (Fin n → Fin d) (Fin T.card) ℂ, Vᴴ*V=1 ∧
      (∑ x, cp q y x * ‖restrictVec V (pureWordVector E n x)‖^2) =
        ∑ z ∈ T, cp (fun j => (mean_pos (F j)).1.eigenvalues) y z := by
  classical
  have avg : (∑ x,(cp q y x : ℂ) • pureDensity (pureWordVector E n x)) = tensor (fun i => ensembleMean (F (y i))) := by
    ext a b
    simp only [tensor,hF,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pureDensity,Matrix.of_apply]
    rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro x _
    change ((∏ i,q (y i) (x i) : ℝ):ℂ) * ((∏ i,E.vector (x i) (a i)) * star (∏ i,E.vector (x i) (b i))) = _
    simp [Finset.prod_mul_distrib]
  obtain ⟨U,hu⟩ := variable_spectral F y
  let e := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let J := inc9 e
  let V := U.val * J
  have un : U.valᴴ*U.val=1 := Unitary.coe_star_mul_self U
  have gram : Vᴴ*V=1 := by simp [V,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,un,J,select_gram]
  refine ⟨V,gram,?_⟩
  let p := cp q y
  let z := cp (fun j => (mean_pos (F j)).1.eigenvalues) y
  have eq : (∑ x,p x * ‖restrictVec V (pureWordVector E n x)‖^2) =
      (Vᴴ*(tensor (fun i => ensembleMean (F (y i))))*V).trace.re := by
    rw [← avg]; simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,mass_trace,p]
  rw [eq,hu]
  change ((U.val*J)ᴴ*(U.val*diagonal (fun i => (z i:ℂ))*U.valᴴ)*(U.val*J)).trace.re = _
  simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,un,Matrix.one_mul]
  have diag l : (Jᴴ*(diagonal (fun i => (z i:ℂ))*J)) l l = (z (e l):ℂ) := by
    simp [J,inc9,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite]
  simp only [Matrix.trace,Matrix.diag_apply,diag,Complex.re_sum,Complex.ofReal_re]
  exact (T.equivFin.symm.sum_comp (fun j : T => z j.val)).trans (Finset.sum_coe_sort T z)

private theorem fixed_family {X Y O : Type} [Fintype O] [DecidableEq O] (S K : ℕ)
    (hs : 0<S) (hk : 0<K) (C : Y → RSPCode X O) (hS : ∀ y,(C y).S=S) (hK : ∀ y,(C y).K=K) :
    ∃ F : AuxiliaryCover.Family X Y O, F.S=S ∧ F.K=K ∧ ∀ y, F.code y=C y := by
  classical
  have splitC (P : RSPCode X O) (hp : P.S=S) (hl : P.K=K) :
      ∃ (ef : X → Fin K → Matrix (Fin S) (Fin S) ℂ) (dec : Fin K → Superop (Fin S) O)
        (po : ∀ x,IsPOVM (ef x)) (ch : ∀ j,IsChannel (dec j)),
        (⟨S,hs,K,hk,ef,po,dec,ch⟩ : RSPCode X O)=P := by
    cases P; subst S; subst K; exact ⟨_,_,_,_,rfl⟩
  choose ef dec po ch eq using (fun y => splitC (C y) (hS y) (hK y))
  exact ⟨⟨S,hs,K,hk,ef,po,dec,ch⟩,rfl,rfl,eq⟩

theorem conditional_coding {d k : ℕ} (hd : 1<d) (E : PureEnsemble (Fin d)) (c : AuxChannel E.count k) :
    AuxiliaryCover.ConditionalAchievable E c (auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c) := by
  classical
  let w := auxWeight E.weight c
  have joint i j := mul_nonneg (E.nonnegative i) (c.nonneg i j)
  have wp j : 0 ≤ w j := Finset.sum_nonneg (fun i _ => joint i j)
  have wt : ∑ j,w j=1 := by unfold w auxWeight; rw [Finset.sum_comm]; simp [← Finset.mul_sum,c.total,E.total]
  let q j i := if w j=0 then E.weight i else E.weight i*c.prob i j/w j
  have qp j i : 0 ≤ q j i := by
    unfold q; split
    · exact E.nonnegative _
    · exact div_nonneg (joint _ _) (wp j)
  have qt j : ∑ i,q j i=1 := by
    by_cases h : w j=0
    · simp only [q,if_pos h,E.total]
    · simp only [q,if_neg h,← Finset.sum_div]; exact div_self h
  have fac i j : w j*q j i=E.weight i*c.prob i j := by
    by_cases h : w j=0
    · have ub : E.weight i*c.prob i j ≤ w j := Finset.single_le_sum (fun l _ => joint l j) (Finset.mem_univ i)
      rw [h] at ub; simp [h,le_antisymm ub (joint i j)]
    · simp only [q,if_neg h]; field_simp
  let F (j : Fin k) : PureEnsemble (Fin d) := { E with weight:=q j, nonnegative:=qp j, total:=qt j }
  have hF j : ensembleMean (F j)=∑ i,(q j i:ℂ) • pureDensity (E.vector i) := rfl
  let e j := (mean_pos (F j)).1.eigenvalues
  have he j l : 0 ≤ e j l := (mean_pos (F j)).eigenvalues_nonneg l
  have et j : ∑ l,e j l=1 := (eigen_source (F j)).1
  let H := auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c
  have eqH : ∑ j,w j*classicalEntropy (e j)=H := by
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : w j=0
    · change w j*_ = w j*_; simp [hj]
    · rw [(eigen_source (F j)).2.1]; change w j*_ = w j*_; congr 1
      simp only [hF,conditionalBob,show auxWeight E.weight c j=w j from rfl,if_neg hj,q]
  have hH : 0 ≤ H := by
    rw [← eqH]; apply Finset.sum_nonneg; intro j _
    rw [(eigen_source (F j)).2.1]; exact mul_nonneg (wp j) (eigen_source (F j)).2.2
  refine ⟨hH,?_⟩
  intro ε hε δ hδ
  let η := min (ε^2/4) (1/4)
  have ηp : 0<η := lt_min (by positivity) (by norm_num)
  have η1 : η ≤ 1/4 := min_le_right _ _
  have η2 : η ≤ ε^2/4 := min_le_left _ _
  let a := H+δ/2
  have ap : 0<a := by dsimp [a]; linarith
  let L := Real.log 2
  have lp : 0<L := Real.log_pos (by norm_num)
  let b := a*L
  have bp : 0<b := mul_pos ap lp
  have hb : (∑ j,w j*classicalEntropy (e j))*Real.log 2 < b := by rw [eqH]; exact mul_lt_mul_of_pos_right (by dsimp [a]; linarith) lp
  obtain ⟨r,rp,r1,typ⟩ := conditional_typical w wp wt e he et hb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one rp r1).eventually_lt_const ηp)
  let α := (δ/2)/a
  have αp : 0<α := div_pos (by linarith) ap
  obtain ⟨D0,hD0,code⟩ := _root_.universal_corner_code η ηp α αp
  obtain ⟨M,hM⟩ := exists_nat_ge (Real.log D0 / b)
  refine ⟨max D0 (max M N),by omega,?_⟩
  intro n hn
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  obtain ⟨T,hcap,hprob⟩ := typ n
  let O := Fin n → Fin d
  let D := min (Fintype.card O) ⌊Real.exp (n*b)⌋₊
  have big : D0 ≤ D := by
    apply le_min
    · change D0 ≤ Fintype.card (Fin n → Fin d); simp; exact (show D0 ≤ n by omega).trans (Nat.lt_pow_self hd).le
    · apply Nat.le_floor
      apply (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0<D0))).mp
      exact (div_le_iff₀ bp).mp (hM.trans (by exact_mod_cast (by omega : M ≤ n)))
  haveI : NeZero D := ⟨by omega⟩
  obtain ⟨P,hS,hK,hX⟩ := code D big
  have budget : (D:ℝ) ≤ Real.exp (n*b) := (show (D:ℝ) ≤ (⌊Real.exp (n*b)⌋₊:ℕ) by exact_mod_cast min_le_right _ _).trans (Nat.floor_le (Real.exp_pos _).le)
  have hbits : Real.logb 2 D ≤ n*a := by
    apply (div_le_iff₀ lp).mpr
    have hh := Real.log_le_log (show 0 < (D:ℝ) by exact_mod_cast (by omega : 0<D)) budget
    rw [Real.log_exp] at hh; dsimp [b] at hh; linarith
  have hα : (1+α)*a=H+δ := by rw [add_mul,one_mul,show α*a=δ/2 from div_mul_cancel₀ _ ap.ne']; dsimp [a]; ring
  let x := pureWordVector E n
  have build (y : Fin n → Fin k) : ∃ C : RSPCode (Fin n → Fin E.count) O,
      C.S=P.S ∧ C.K=P.K ∧ (1-η)*(∑ z ∈ T y,cp e y z) ≤ ∑ v,cp q y v*(pureDensity (x v)*C.output v).trace.re := by
    have ht : (T y).card ≤ D := le_min (Finset.card_le_univ _) (Nat.le_floor (hcap y))
    obtain ⟨T',sub,card⟩ := Finset.exists_superset_card_eq ht (min_le_left (Fintype.card O) _)
    have mass := selected_mass E q F hF y T'
    rw [card] at mass
    obtain ⟨V,hV,hmass⟩ := mass
    obtain ⟨C,hCS,hCK,hout⟩ := projected_code P hX x V hV
    refine ⟨C,hCS,hCK,?_⟩
    have inc := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z => cp e y z) sub (fun z _ _ => Finset.prod_nonneg (fun i _ => he _ _))
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => mul_le_mul_of_nonneg_left (hout v)
      (show 0 ≤ cp q y v from Finset.prod_nonneg (fun i _ => qp _ _)))
    simp_rw [show ∀ z u : ℝ,z*((1-η)*u)=(1-η)*(z*u) by intros; ring] at hh
    rw [← Finset.mul_sum] at hh
    change (∑ v,cp q y v*‖restrictVec V (x v)‖^2) = ∑ z ∈ T',cp e y z at hmass
    rw [hmass] at hh
    exact (mul_le_mul_of_nonneg_left inc (by linarith)).trans hh
  choose C hCS hCK hcov using build
  obtain ⟨Z,zS,zK,zout⟩ := fixed_family P.S P.K P.Spos P.Kpos C hCS hCK
  let score v y := (pureDensity (x v)*(Z.code y).output v).trace.re
  let G v := Finset.univ.filter (fun y => 1-ε ≤ score v y)
  let J v y := wordProb E.weight n v * AuxiliaryCover.conditionalWord c v y
  have jpos v y : 0 ≤ J v y := mul_nonneg (Finset.prod_nonneg (fun i _ => E.nonnegative _)) (Finset.prod_nonneg (fun i _ => c.nonneg _ _))
  have jf v y : J v y=wordProb w n y*cp q y v := by simp only [J,wordProb,AuxiliaryCover.conditionalWord,cp,← Finset.prod_mul_distrib,fac]
  have jt : ∑ v,∑ y,J v y=1 := by
    simp [J,AuxiliaryCover.conditionalWord,wordProb,← Finset.mul_sum,← Fintype.prod_sum,c.total,E.total]
  have avg : (1-η)*(1-r^n) ≤ ∑ v,∑ y,J v y*score v y := by
    apply (mul_le_mul_of_nonneg_left hprob (by linarith : 0 ≤ 1-η)).trans
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left (hcov y) (show 0 ≤ wordProb w n y from Finset.prod_nonneg fun i _ => wp _))
    simp_rw [show ∀ z u : ℝ,z*((1-η)*u)=(1-η)*(z*u) by intros; ring] at hh
    rw [← Finset.mul_sum] at hh
    rw [Finset.sum_comm]; simpa only [score,zout,jf,Finset.mul_sum,mul_assoc] using hh
  have cap v y : score v y ≤ 1 := by
    obtain ⟨hp,ht⟩ := output_density (Z.code y) v
    have hh := trace_pair_mono (Matrix.posSemidef_vecMulVec_self_star (x v).ofLp) (density_le_one hp ht)
    have tr : (pureDensity (x v)).trace=1 := by
      have hv := normalized_word E v
      have hn : ‖x v‖^2=1 := by rw [show ‖x v‖=1 from hv,one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simp [pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq]; exact_mod_cast hn
    change (pureDensity (x v)*(Z.code y).output v).trace.re ≤ (pureDensity (x v)*1).trace.re at hh
    change (pureDensity (x v)*(Z.code y).output v).trace.re ≤ 1
    simpa only [Matrix.mul_one,tr,Complex.one_re] using hh
  have flag v y : score v y ≤ 1-(if y ∈ (G v)ᶜ then ε else 0) := by
    by_cases h : 1-ε ≤ score v y
    · have hy : y ∈ G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [if_neg (Finset.notMem_compl.mpr hy),sub_zero]; exact cap _ _
    · have hy : y ∈ (G v)ᶜ := Finset.mem_compl.mpr (fun hy => h (Finset.mem_filter.mp hy).2)
      rw [if_pos hy]; exact le_of_lt (lt_of_not_ge h)
  have lost := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => mul_le_mul_of_nonneg_left (flag v y) (jpos v y)))
  simp only [mul_sub,mul_one,mul_ite,mul_zero,Finset.sum_sub_distrib] at lost
  rw [jt] at lost
  have err : (∑ v,∑ y,if y ∈ (G v)ᶜ then J v y*ε else 0) =
      (∑ v,wordProb E.weight n v*∑ y ∈ (G v)ᶜ,AuxiliaryCover.conditionalWord c v y)*ε := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _
    rw [← Finset.sum_filter]; have eq : Finset.univ.filter (fun y => y ∈ (G v)ᶜ) = (G v)ᶜ := by ext; simp
    rw [eq]; simp [J,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [err] at lost
  refine ⟨Z,G,?_,fun v y hy => (Finset.mem_filter.mp hy).2,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hε
    have hr := hN n (by omega); nlinarith [pow_nonneg rp n,mul_nonneg ηp.le (pow_nonneg rp n)]
  · rw [zK]; apply (div_le_iff₀ np).2; apply (hK.trans (mul_le_mul_of_nonneg_left hbits (by linarith))).trans_eq
    rw [← hα]; ring
  · rw [zS,hS]; apply (div_le_iff₀ np).2; apply hbits.trans; dsimp [a]; nlinarith
end HighRate
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
open scoped ComplexOrder MatrixOrder ENNReal
namespace HighRate

theorem operational_le_singleLetter {d} (hd : 0 < d) (E : PureEnsemble (Fin d)) (R : ℝ) (hR : 0 ≤ R) :
    pureOperational E R ≤ rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R := by
  by_cases dim : 1 < d
  · by_cases hz : rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R = ⊤
    · rw [hz]; exact le_top
    obtain ⟨k,c,hc,he⟩ := AuxAttainment.minimum E.weight E.nonnegative E.total
      (fun i => pureDensity (E.vector i)) (fun i => (Matrix.posSemidef_vecMulVec_self_star (E.vector i : Fin d → ℂ)).1) R hz
    have ha := code_from_conditional E c R hc (conditional_coding dim E c)
    exact (sInf_le (show ENNReal.ofReal (auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c) ∈
      {v | ∃ e : ℝ, RSPPureAchievable E R e ∧ v = ENNReal.ofReal e} from ⟨_,ha,rfl⟩)).trans_eq he
  · obtain rfl : d=1 := by omega
    let e := (mean_pos E).1.eigenvalues
    obtain ⟨ht,he,_⟩ := eigen_source E
    have h1 : e 0=1 := by simpa only [Fin.sum_univ_one] using ht
    have h0 : vnEntropy (ensembleMean E)=0 := by
      have hh := entropy_formula e
      simp only [Fin.sum_univ_one,h1,Real.log_one,neg_zero,mul_zero] at hh
      exact he.symm.trans ((mul_eq_zero.mp hh).resolve_right (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')
    have ha := trivial_corner E
    rw [h0] at ha
    have code : RSPPureAchievable E R 0 := by
      refine ⟨hR,le_rfl,?_⟩; intro ε hε δ hδ
      obtain ⟨N,hN,hC⟩ := ha.2.2 ε hε δ hδ
      refine ⟨N,hN,?_⟩; intro n hn
      obtain ⟨P,hO,hK,hS⟩ := hC n hn
      exact ⟨P,hO,by linarith,hS⟩
    exact (sInf_le (show (0:ℝ≥0∞) ∈ {v | ∃ e : ℝ, RSPPureAchievable E R e ∧ v = ENNReal.ofReal e} from ⟨0,code,by simp⟩)).trans bot_le

theorem singleLetter_threshold {d} (hd : 0 < d) (E : PureEnsemble (Fin d)) (R : ℝ) (hR : 0 ≤ R) :
    rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ≠ ⊤ ↔ vnEntropy (ensembleMean E) ≤ R := by
  constructor
  · intro hf; apply (communication_threshold hd E R).mp
    exact ((operational_le_singleLetter hd E R hR).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  · intro hr
    obtain ⟨c,hi,hb⟩ := constant_aux_corner E
    have le : rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ≤ ENNReal.ofReal (vnEntropy (ensembleMean E)) :=
      sInf_le ⟨_,c,hi.trans_le hr,by rw [hb]⟩
    exact (le.trans_lt ENNReal.ofReal_lt_top).ne
end HighRate
end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
open scoped ENNReal ComplexOrder MatrixOrder
namespace HighRate

/-- Combine prefix-posterior averages with the two decoded information bounds.
The error term is in bits for the whole block. -/
theorem weighted_prefix_bound {Z : Type} [Fintype Z] {d : ℕ} (E : PureEnsemble (Fin d))
    (w : Z → ℝ) (q : Z → stdSimplex ℝ (Fin E.count))
    (hw : ∀ z, 0 ≤ w z) (ht : ∑ z, w z = 1) (prior : ∑ z, w z • (q z).val = E.weight)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (L : (Fin E.count → ℝ) →ₗ[ℝ] ℝ) (t : ℝ)
    (minor : ∀ v : stdSimplex ℝ (Fin E.count), t + L v.val ≤
      vnEntropy (∑ i, (v.val i : ℂ) • pureDensity (E.vector i)) - θ*classicalEntropy v.val)
    (n : ℕ) (info entropy bits ebits err : ℝ)
    (classicalChain : info = n*(classicalEntropy E.weight - ∑ z, w z*classicalEntropy (q z).val))
    (quantumChain : n*(∑ z, w z*vnEntropy (∑ i, ((q z).val i : ℂ) • pureDensity (E.vector i))) ≤ entropy)
    (comm : info+entropy ≤ bits+err) (ent : entropy ≤ ebits+err) :
    n*(t+L E.weight+θ*classicalEntropy E.weight) ≤ θ*bits+(1-θ)*ebits+err := by
  have hL : L E.weight = ∑ z, w z * L (q z).val := by
    rw [← prior,map_sum]; simp
  have avg := Finset.sum_le_sum (s:=Finset.univ)
    (fun z _ => mul_le_mul_of_nonneg_left (minor (q z)) (hw z))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ht,one_mul,← hL,
    mul_sub,Finset.sum_sub_distrib] at avg
  have move : (∑ z, w z * (θ * classicalEntropy (q z).val)) =
      θ * ∑ z, w z*classicalEntropy (q z).val := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  rw [move] at avg
  have weighted := mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg n)
  have classicalWeighted := congrArg (fun x : ℝ => θ*x) classicalChain
  have c := mul_le_mul_of_nonneg_left comm hθ
  have s := mul_le_mul_of_nonneg_left ent (sub_nonneg.mpr hθ')
  change θ*info = θ*(n*(classicalEntropy E.weight - ∑ z, w z*classicalEntropy (q z).val)) at classicalWeighted
  linarith

/-- The remaining finite-block estimate. The fidelity tolerance may depend on the
slope, supporting affine function and desired rate slack, but not on block length. -/
def weightedBlockConverse {d : ℕ} (E : PureEnsemble (Fin d)) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ (L : (Fin E.count → ℝ) →ₗ[ℝ] ℝ) (t : ℝ),
    (∀ q : stdSimplex ℝ (Fin E.count), t + L q.val ≤
      vnEntropy (∑ i, (q.val i : ℂ) • pureDensity (E.vector i)) - θ*classicalEntropy q.val) →
    ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d),
      1-ε ≤ pureAverageOverlap E n P →
      t + L E.weight + θ*classicalEntropy E.weight ≤
        θ*(Real.logb 2 P.K / n)+(1-θ)*(Real.logb 2 P.S / n)+η

/-- A per-block loss of 2u n log₂ d + 2 at overlap 1−u² suffices.
The additive constant bounds twice the binary entropy. -/
theorem weightedBlockConverse_of_fidelity_bound {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d))
    (finiteBound : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ (L : (Fin E.count → ℝ) →ₗ[ℝ] ℝ) (t : ℝ),
      (∀ q : stdSimplex ℝ (Fin E.count), t+L q.val ≤
        vnEntropy (∑ i, (q.val i : ℂ) • pureDensity (E.vector i)) - θ*classicalEntropy q.val) →
      ∀ u : ℝ, 0 < u → u ≤ 1/2 → ∀ n : ℕ, 0 < n →
      ∀ P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d),
      1-u^2 ≤ pureAverageOverlap E n P →
      n*(t+L E.weight+θ*classicalEntropy E.weight) ≤
        θ*Real.logb 2 P.K+(1-θ)*Real.logb 2 P.S + 2*u*n*Real.logb 2 d+2) :
    weightedBlockConverse E := by
  intro θ hθ hθ' L t hmin η hη
  let D := Real.logb 2 d
  have hD : 0 ≤ D := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  let u := min (1/2 : ℝ) (η/(4*(D+1)))
  have hu : 0 < u := lt_min (by norm_num) (div_pos hη (by positivity))
  have hcap := (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp (min_le_right (1/2:ℝ) (η/(4*(D+1))))
  change u*(4*(D+1)) ≤ η at hcap
  obtain ⟨N,hN⟩ := exists_nat_gt (4/η)
  refine ⟨u^2,sq_pos_of_pos hu,N,?_⟩
  intro n hn P hov
  have hn' : 4/η < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have np : 0 < (n:ℝ) := (div_pos (by norm_num) hη).trans hn'
  have hb := finiteBound θ hθ hθ' L t hmin u hu (min_le_left ..) n (by exact_mod_cast np) P hov
  have slack : 2*u*D ≤ η/2 := by linarith
  have small := mul_le_mul_of_nonneg_right slack np.le
  have large := (div_lt_iff₀ hη).mp hn'
  change _ ≤ θ*Real.logb 2 P.K+(1-θ)*Real.logb 2 P.S+2*u*n*D+2 at hb
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  have combined : t+L E.weight+θ*classicalEntropy E.weight-η ≤
      (θ*Real.logb 2 P.K+(1-θ)*Real.logb 2 P.S)/n := by
    apply (le_div_iff₀ np).mpr
    linarith
  linarith

set_option maxHeartbeats 600000 in
theorem channel_of_weighted_blocks {d : ℕ} (E : PureEnsemble (Fin d)) {R e : ℝ}
    (ach : RSPPureAchievable E R e) (blocks : weightedBlockConverse E) :
    ∃ k ≤ E.count+2, ∃ c : AuxChannel E.count k,
      labelBobAuxInfo E.weight (fun i => pureDensity (E.vector i)) c ≤ R ∧
      auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c ≤ e := by
  let ρ (i : Fin E.count) := pureDensity (E.vector i)
  have pureH i : vnEntropy (ρ i) = 0 := entropy_idem (idem (⟨_,E.normalized i⟩ : RSPVector (Fin d)))
  apply (AuxAttainment.channel_iff_entropyTests E.weight E.nonnegative E.total ρ
    (fun i => (Matrix.posSemidef_vecMulVec_self_star (E.vector i : Fin d → ℂ)).1) R e).mpr
  intro θ hθ hθ' L t hminor
  simp only [pureH,mul_zero,Finset.sum_const_zero,sub_zero]
  rcases eq_or_lt_of_le hθ with hz | hp
  · subst θ
    have hvertex (i : Fin E.count) : t + L (Pi.single i 1) ≤ 0 := by
      let q : stdSimplex ℝ (Fin E.count) := ⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
      have h := hminor q
      simp only [zero_mul,sub_zero] at h
      have state : (∑ j, (q.val j : ℂ) • ρ j) = ρ i := by
        rw [Finset.sum_eq_single i]
        · simp [q]
        · intro j _ hji; simp [q,Pi.single_eq_of_ne hji]
        · simp
      rw [state,pureH] at h
      exact h
    have dec : (∑ i, E.weight i • Pi.single i (1:ℝ)) = E.weight := by
      ext j; simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
    have avg := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hvertex i) (E.nonnegative i))
    have traceL : L E.weight = ∑ i, E.weight i * L (Pi.single i 1) := by
      conv_lhs => rw [← dec,map_sum]
      simp
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,E.total,one_mul,mul_zero,
      Finset.sum_const_zero,← traceL] at avg
    simpa only [zero_mul,add_zero,sub_zero,one_mul,zero_add] using avg.trans ach.2.1
  rcases eq_or_lt_of_le hθ' with hone | hlt
  · subst θ
    have h := hminor (⟨E.weight,E.nonnegative,E.total⟩ : stdSimplex ℝ (Fin E.count))
    change t + L E.weight ≤ vnEntropy (ensembleMean E) - 1 * classicalEntropy E.weight at h
    have rate : vnEntropy (ensembleMean E) ≤ R := by
      by_contra! bad
      have hr : pureOperational E R ≤ ENNReal.ofReal e := sInf_le ⟨e,ach,rfl⟩
      rw [entropy_infeasible E bad] at hr
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hr
    linarith
  by_contra! bad
  let gap := (t+L E.weight+θ*classicalEntropy E.weight-(θ*R+(1-θ)*e))/3
  have pos : 0 < gap := by dsimp [gap]; linarith
  obtain ⟨ε,hε,N,hN⟩ := blocks θ hp hlt L t hminor gap pos
  obtain ⟨M,_,hM⟩ := ach.2.2 ε hε gap pos
  obtain ⟨P,hov,hK,hS⟩ := hM (max M N) (le_max_left ..)
  have h := hN (max M N) (le_max_right ..) P hov
  have h1 := mul_le_mul_of_nonneg_left hK hp.le
  have h2 := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hlt.le)
  have hu : t+L E.weight+θ*classicalEntropy E.weight ≤ θ*R+(1-θ)*e+2*gap := by linarith
  dsimp [gap] at hu
  linarith
end HighRate
end


noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- Theorem 11, PDF pp.6–7. The operational curve equals the minimum over equation (5),
including the attainment assertion at feasible rates. Repeated targets are allowed. -/
theorem pure_ensemble_tradeoff_of_weighted_blocks {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d))
    (R : ℝ) (hR : 0 ≤ R) (blocks : HighRate.weightedBlockConverse E) :
    pureOperational E R = rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ∧
    rspMinimumAttained E.weight (fun i => pureDensity (E.vector i)) R ∧
    (pureOperational E R ≠ ⊤ → RSPPureAchievable E R (pureOperational E R).toReal) := by
  refine ⟨le_antisymm (HighRate.operational_le_singleLetter hd E R hR) ?_, AuxAttainment.pure_reduction E R hR⟩
  apply le_sInf
  rintro v ⟨e,ach,rfl⟩
  obtain ⟨k,_,c,hc,he⟩ := HighRate.channel_of_weighted_blocks E ach blocks
  exact (sInf_le (s := {v | ∃ k, ∃ c : AuxChannel E.count k,
    labelBobAuxInfo E.weight (fun i => pureDensity (E.vector i)) c ≤ R ∧
    v = ENNReal.ofReal (auxiliaryBobEntropy E.weight (fun i => pureDensity (E.vector i)) c)})
    ⟨k,c,hc,rfl⟩).trans (ENNReal.ofReal_le_ofReal he)


end QAlgorithms.Papers.Independent.Intakenext100.P54

end

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace DecoderReference
private lemma le_scalar_of_eigs {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) {x : ℝ} (h : ∀ i, hp.1.eigenvalues i ≤ x) : A ≤ (x:ℂ) • 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have pd : (diagonal (fun i => ((x-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (h i)
  have eq : diagonal (fun i => ((x-e i : ℝ):ℂ)) = (x:ℂ) • 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,un,← spec] at hc

private lemma trace_cap {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ} (hp : A.PosSemidef) :
    A ≤ (A.trace.re:ℂ) • 1 := by
  apply le_scalar_of_eigs hp; intro i
  have h := congrArg Complex.re hp.1.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum,Complex.ofReal_re] at h
  exact (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq h.symm

private theorem channel_facts {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {T : Superop n m} (ht : IsChannel T) (X Y : Matrix n n ℂ) :
    T (X+Y) = T X + T Y ∧ (T X).trace = X.trace ∧ (X.PosSemidef → (T X).PosSemidef) := by
  obtain ⟨l,E,he,h⟩ := ht
  simp only [h, krausApply]
  refine ⟨by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], ?_, ?_⟩
  · rw [trace_sum]
    simp_rw [trace_mul_cycle (E _) X _]
    rw [← trace_sum, ← Finset.sum_mul, show ∑ j, (E j)ᴴ * E j = 1 from he, one_mul]
  · intro hx
    exact posSemidef_sum _ (fun j _ => hx.mul_mul_conjTranspose_same _)



private theorem trace_pair_pos {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

private theorem trace_pair_mono {O : Type} [Fintype O] [DecidableEq O] {A B C : Matrix O O ℂ}
    (hA : A.PosSemidef) (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have hn := trace_pair_pos hA (Matrix.le_iff.mp h)
  simpa [Matrix.mul_sub,trace_sub] using hn

private lemma output_density {I O : Type} [Fintype O] [DecidableEq O] (P : RSPCode I O) (w : I) :
    (P.output w).PosSemidef ∧ (P.output w).trace = 1 := by
  let c := (P.S : ℂ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (by exact_mod_cast (Nat.zero_le P.S))
  let M (j : Fin P.K) := c • (P.effect w j).transpose
  have pm j : (M j).PosSemidef := ((P.povm w).1 j).transpose.smul hc
  have hb j : (P.branch w j).PosSemidef := (channel_facts (P.channel j) (M j) 0).2.2 (pm j)
  have htr j : (P.branch w j).trace = (M j).trace := (channel_facts (P.channel j) (M j) 0).2.1
  refine ⟨posSemidef_sum _ (fun j _ => hb j),?_⟩
  rw [RSPCode.output,trace_sum]; simp_rw [htr]; rw [← trace_sum]
  simp [M,← Finset.smul_sum,← Matrix.transpose_sum,(P.povm w).2,c,Matrix.trace_smul,
    (show (P.S : ℂ) ≠ 0 by exact_mod_cast P.Spos.ne')]

private lemma channel_mono {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {T : Superop I O} (hT : IsChannel T) {A B : Matrix I I ℂ} (h : A ≤ B) : T A ≤ T B := by
  have add := (channel_facts hT A (B-A)).1
  rw [show A+(B-A)=B by abel] at add
  rw [add]
  exact le_add_of_nonneg_right ((channel_facts hT (B-A) 0).2.2 (Matrix.le_iff.mp h)).nonneg

/-- Both branch bounds use one density matrix per message, independent of the word. -/
theorem branch_caps {I O : Type} [Fintype O] [DecidableEq O] (P : RSPCode I O) :
    ∃ B : Fin P.K → Matrix O O ℂ, (∀ j, (B j).PosSemidef ∧ (B j).trace = 1) ∧
      ∀ x j, let A := P.branch x j
             A.PosSemidef ∧ A ≤ B j ∧ A ≤ (A.trace.re * P.S : ℝ) • B j := by
  classical
  let u := (P.S : ℂ)⁻¹
  let M (x : I) (j : Fin P.K) := u • (P.effect x j).transpose
  let U : Matrix (Fin P.S) (Fin P.S) ℂ := u • 1
  have nz : (P.S : ℂ) ≠ 0 := by exact_mod_cast P.Spos.ne'
  have up : 0 ≤ u := inv_nonneg.mpr (by exact_mod_cast Nat.zero_le P.S)
  have mpos x j : (M x j).PosSemidef := ((P.povm x).1 j).transpose.smul up
  have sumM x : ∑ j,M x j = U := by simp [M,U,← Finset.smul_sum,← Matrix.transpose_sum,(P.povm x).2]
  refine ⟨fun j => P.decoder j U,fun j => ⟨(channel_facts (P.channel j) U 0).2.2 (.smul .one up),?_⟩,?_⟩
  · rw [(channel_facts (P.channel j) U 0).2.1]; simp [U,u,Matrix.trace_smul,nz]
  intro x j
  have tr : (P.branch x j).trace = (M x j).trace := (channel_facts (P.channel j) _ 0).2.1
  refine ⟨(channel_facts (P.channel j) _ 0).2.2 (mpos x j),channel_mono (P.channel j) ?_,?_⟩
  · change M x j ≤ U
    rw [← sumM x]
    exact Finset.single_le_sum (fun k _ => (mpos x k).nonneg) (Finset.mem_univ j)
  · have cap := channel_mono (P.channel j) (trace_cap (mpos x j))
    let r := (M x j).trace.re * P.S
    have inp : ((M x j).trace.re:ℂ) • (1 : Matrix (Fin P.S) (Fin P.S) ℂ) = (r:ℂ) • U := by
      simp [r,U,u,smul_smul,mul_assoc,nz]
    rw [inp] at cap
    have lin : P.decoder j ((r:ℂ) • U) = (r:ℂ) • P.decoder j U := by
      obtain ⟨_,K,_,hk⟩ := P.channel j
      simp [hk,krausApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    rw [lin] at cap
    change P.branch x j ≤ ((P.branch x j).trace.re * P.S : ℝ) • P.decoder j U
    rw [tr]
    exact cap

/-- Operator log comparison with an arbitrarily small, shared regularizer. -/
theorem smoothed_log_bound {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (cap : A ≤ r • B) :
    (A*CFC.log (A+(r*δ) • 1)).trace.re ≤
      A.trace.re * Real.log r + (A*CFC.log (B+δ • 1)).trace.re := by
  have pos : IsStrictlyPositive (B+δ • 1) :=
    (IsStrictlyPositive.smul hδ (isStrictlyPositive_one (A:=Matrix O O ℂ))).nonneg_add hB.nonneg
  have posA : IsStrictlyPositive (A+(r*δ) • 1) :=
    (IsStrictlyPositive.smul (mul_pos hr hδ) (isStrictlyPositive_one (A:=Matrix O O ℂ))).nonneg_add hA.nonneg
  have le : A+(r*δ) • 1 ≤ r • (B+δ • 1) := by
    rw [smul_add,smul_smul]; exact add_le_add_left cap _
  have logcap := trace_pair_mono hA (CFC.log_le_log le posA)
  rw [CFC.log_smul' _ hr pos,Matrix.mul_add,Matrix.trace_add,Complex.add_re] at logcap
  simpa [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.trace_smul,mul_comm] using logcap

private lemma tr_mono {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  simpa using trace_pair_mono (Matrix.PosSemidef.one : (1 : Matrix O O ℂ).PosSemidef) h

theorem entropy_log_reference {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (cap : A ≤ r • B) :
    -vnEntropy A * Real.log 2 ≤ A.trace.re * Real.log r + (A*CFC.log (B+δ • 1)).trace.re := by
  let s := r*δ
  have hs : 0 < s := mul_pos hr hδ
  have fc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  have hf : cfc (fun x : ℝ => x+s) A = A+s • 1 := by
    simpa only [cfc_id' (p := IsSelfAdjoint) ℝ A hA.1,Algebra.algebraMap_eq_smul_one] using
      (cfc_add_const (p := IsSelfAdjoint) s (fun x : ℝ => x) A (fc _) hA.1)
  have hc : cfc (fun x : ℝ => Real.log (x+s)) A = CFC.log (A+s • 1) := by
    rw [← hf]; exact cfc_comp Real.log (fun x : ℝ => x+s) A hA.1
      ((A.finite_real_spectrum.image _).continuousOn _) (fc _)
  have e0 : cfc (fun x : ℝ => x*Real.log x) A =
      Real.log 2 • cfc (fun x : ℝ => x*Real.logb 2 x) A := by
    rw [← cfc_smul (Real.log 2) _ A (fc _)]
    congr 1; funext x; simp [Real.logb,smul_eq_mul]; field_simp
  have cmp : cfc (fun x : ℝ => x*Real.log x) A ≤
      cfc (fun x : ℝ => x*Real.log (x+s)) A := by
    apply cfc_mono _ (fc _) (fc _); intro x hx
    have xp : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
    rcases xp.eq_or_lt with hz | hpos
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) xp
  rw [e0,cfc_mul (fun x : ℝ => x) (fun x : ℝ => Real.log (x+s)) A (fc _) (fc _),cfc_id' (p := IsSelfAdjoint) ℝ A hA.1,hc] at cmp
  have traced := (tr_mono cmp).trans (smoothed_log_bound hA hB hr hδ cap)
  simpa only [vnEntropy,neg_neg,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,mul_comm (Real.log 2)] using traced

private lemma cross {O : Type} [Fintype O] [DecidableEq O] (a b : O → ℝ)
    (W : Matrix O O ℂ) :
    (diagonal (fun i => (a i : ℂ))*W*diagonal (fun j => (b j:ℂ))*Wᴴ).trace.re =
      ∑ i, ∑ j, a i*b j*Complex.normSq (W i j) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.diagonal_apply,
    Matrix.conjTranspose_apply,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [show (a i : ℂ)*W i j*(b j:ℂ)*star (W i j) =
    ((a i:ℂ)*(b j:ℂ))*(W i j*star (W i j)) by ring]
  simp [Complex.mul_conj]

private lemma diag_trace {O : Type} [Fintype O] [DecidableEq O] (U : Matrix.unitaryGroup O ℂ)
    (v : O → ℝ) :
    (U.val*diagonal (fun i => (v i:ℂ))*U.valᴴ).trace.re = ∑ i,v i := by
  rw [Matrix.trace_mul_cycle,show U.valᴴ*U.val=1 from Unitary.coe_star_mul_self U,one_mul,trace_diagonal]; simp

/-- Unnormalized Klein inequality, with the second argument strictly positive. -/
theorem klein {O : Type} [Fintype O] [DecidableEq O] {A B : Matrix O O ℂ}
    (hA : A.PosSemidef) (hB : IsStrictlyPositive B) :
    A.trace.re - B.trace.re ≤ -vnEntropy A * Real.log 2 - (A*CFC.log B).trace.re := by
  let HA := hA.1
  have pB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hB.nonneg
  let HB := pB.1
  let U := HA.eigenvectorUnitary
  let V := HB.eigenvectorUnitary
  let W := U.valᴴ*V.val
  let a := HA.eigenvalues
  let b := HB.eigenvalues
  have specA : A=U.val*diagonal (fun i => (a i:ℂ))*U.valᴴ := HA.spectral_theorem
  have specB : B=V.val*diagonal (fun i => (b i:ℂ))*V.valᴴ := HB.spectral_theorem
  have hlog : CFC.log B = V.val*diagonal (fun j => (Real.log (b j):ℂ))*V.valᴴ := by
    rw [CFC.log,HB.cfc_eq]; rfl
  have pair : (A*CFC.log B).trace.re = ∑ i, ∑ j, a i*Real.log (b j)*Complex.normSq (W i j) := by
    rw [specA,hlog,← cross]
    dsimp only [W]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm U.val]
    simp only [Matrix.mul_assoc]
  have un : W*Wᴴ=1 := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc V.val,show V.val*V.valᴴ=1 from Unitary.coe_mul_star_self V,one_mul]
    exact Unitary.coe_star_mul_self U
  have un' : Wᴴ*W=1 := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U.val,show U.val*U.valᴴ=1 from Unitary.coe_mul_star_self U,one_mul]
    exact Unitary.coe_star_mul_self V
  let w i j := Complex.normSq (W i j)
  have rows i : ∑ j,w i j = 1 := by
    have h := congrArg (fun M : Matrix O O ℂ => (M i i).re) un
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_conj,w] using h
  have cols j : ∑ i,w i j = 1 := by
    have h := congrArg (fun M : Matrix O O ℂ => (M j j).re) un'
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,← Complex.normSq_eq_conj_mul_self,w] using h
  have bp j : 0 < b j := hB.spectrum_pos (HB.eigenvalues_mem_spectrum_real j)
  have scalar (i j) : a i - b j ≤ a i*Real.log (a i)-a i*Real.log (b j) := by
    rcases (hA.eigenvalues_nonneg i).eq_or_lt with hz | hp
    · change 0 = a i at hz; rw [← hz]; linarith [bp j]
    · change 0 < a i at hp
      have l := Real.log_le_sub_one_of_pos (div_pos (bp j) hp)
      rw [Real.log_div (bp j).ne' hp.ne'] at l
      have t := mul_le_mul_of_nonneg_right l hp.le
      simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at t
      linarith
  have line i : a i - ∑ j,b j*w i j ≤ a i*Real.log (a i) - ∑ j,a i*Real.log (b j)*w i j := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (scalar i j) (Complex.normSq_nonneg (W i j)))
    change (∑ j,(a i-b j)*w i j) ≤ ∑ j,(a i*Real.log (a i)-a i*Real.log (b j))*w i j at h
    simpa only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,rows,mul_one] using h
  have col : (∑ i,∑ j,b j*w i j) = ∑ j,b j := by
    rw [Finset.sum_comm]; simp [← Finset.mul_sum,cols]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => line i)
  simp only [Finset.sum_sub_distrib,col] at h
  have en : -vnEntropy A * Real.log 2 = ∑ i,a i*Real.log (a i) := by
    rw [vnEntropy,neg_neg,HA.cfc_eq]
    change (U.val*diagonal (fun i => ((a i*Real.logb 2 (a i):ℝ):ℂ))*U.valᴴ).trace.re * _ = _
    rw [diag_trace,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp [Real.logb,mul_assoc,Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  rw [pair,en,specA,specB,diag_trace,diag_trace]
  exact h

/-- Holevo information in nats is bounded by the mean log domination factor. -/
theorem holevo_of_caps {X O : Type} [Fintype X] [Fintype O] [DecidableEq O]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x,p x=1)
    (A : X → Matrix O O ℂ) (hA : ∀ x, (A x).PosSemidef) (trA : ∀ x,(A x).trace=1)
    (B : Matrix O O ℂ) (hB : B.PosSemidef) (trB : B.trace=1)
    (r : X → ℝ) (hr : ∀ x, 0 < r x) (cap : ∀ x,A x ≤ r x • B) :
    (vnEntropy (∑ x, (p x:ℂ) • A x) - ∑ x,p x*vnEntropy (A x))*Real.log 2 ≤ ∑ x,p x*Real.log (r x) := by
  let M := ∑ x, (p x:ℂ) • A x
  have pm : M.PosSemidef := posSemidef_sum _ (fun x _ => (hA x).smul (show 0 ≤ (p x:ℂ) by exact_mod_cast hp x))
  have tm : M.trace=1 := by simp [M,trace_sum,trace_smul,trA,← Complex.ofReal_sum,ht]
  by_contra! bad
  let gap := (vnEntropy M-∑ x,p x*vnEntropy (A x))*Real.log 2-∑ x,p x*Real.log (r x)
  have gp : 0 < gap := sub_pos.mpr bad
  let D : ℝ := Fintype.card O
  have dp : 0 ≤ D := by positivity
  let δ := gap/(D+1)
  have δp : 0 < δ := div_pos gp (by linarith)
  let T := B+δ • 1
  have pT : IsStrictlyPositive T :=
    (IsStrictlyPositive.smul δp (isStrictlyPositive_one (A:=Matrix O O ℂ))).nonneg_add hB.nonneg
  have tT : T.trace.re = 1+δ*D := by simp [T,D,trace_add,trace_smul,trB,mul_comm]
  have crossMean : (M*CFC.log T).trace.re = ∑ x,p x*(A x*CFC.log T).trace.re := by
    simp [M,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum]
  have lower := klein pm pT
  rw [tm,tT,crossMean] at lower
  have point x : (-vnEntropy (A x))*Real.log 2 ≤ Real.log (r x)+(A x*CFC.log T).trace.re := by
    simpa [T,trA] using entropy_log_reference (hA x) hB (hr x) δp (cap x)
  have avg := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (point x) (hp x))
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,mul_neg,neg_mul,Finset.sum_neg_distrib,
    ← Finset.sum_mul] at avg
  have val : δ*(D+1)=gap := div_mul_cancel₀ _ (by linarith)
  dsimp only [gap] at val
  simp only [Complex.one_re] at lower
  linarith

/-- Decoded Holevo information conditioned on a fixed message, for any posterior
supported on positive-probability branches. A zero-mass message contributes zero. -/
theorem decoded_message_holevo {I X O : Type} [Fintype X] [Fintype O] [DecidableEq O]
    (P : RSPCode I O) (j : Fin P.K) (word : X → I)
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (qt : ∑ x,q x=1)
    (positive : ∀ x, 0 < (P.branch (word x) j).trace.re) :
    let p := fun x => (P.branch (word x) j).trace.re
    let A := fun x => (p x)⁻¹ • P.branch (word x) j
    (vnEntropy (∑ x, (q x:ℂ) • A x) - ∑ x,q x*vnEntropy (A x))*Real.log 2 ≤
      min (Real.log P.S) (∑ x,q x*(-Real.log (p x))) := by
  intro p A
  obtain ⟨B,dens,cap⟩ := branch_caps P
  have ps x : (A x).PosSemidef :=
    (cap (word x) j).1.smul (show 0 ≤ ((p x)⁻¹:ℝ) by exact (inv_pos.mpr (positive x)).le)
  have tr x : (A x).trace=1 := by
    have c := (cap (word x) j).1.trace_nonneg
    have eq : (P.branch (word x) j).trace = (p x:ℂ) := by
      apply Complex.ext <;> simp [p,(Complex.nonneg_iff.mp c).2]
    change ((p x)⁻¹ • P.branch (word x) j).trace=1
    rw [trace_smul,eq]; change (((p x)⁻¹:ℝ):ℂ)*(p x:ℂ)=1
    simp [show p x ≠ 0 from (positive x).ne']
  have ent x : A x ≤ (P.S:ℝ) • B j := by
    have h := smul_le_smul_of_nonneg_left (cap (word x) j).2.2 (inv_pos.mpr (positive x)).le
    change A x ≤ (p x)⁻¹ • ((p x*P.S) • B j) at h
    simpa [smul_smul,← mul_assoc,(positive x).ne',show p x ≠ 0 from (positive x).ne'] using h
  have com x : A x ≤ (p x)⁻¹ • B j := smul_le_smul_of_nonneg_left (cap (word x) j).2.1 (inv_pos.mpr (positive x)).le
  apply le_min
  · simpa [← Finset.sum_mul,qt] using holevo_of_caps q hq qt A ps tr (B j) (dens j).1
      (dens j).2 (fun _ => (P.S:ℝ)) (fun _ => by exact_mod_cast P.Spos) ent
  · simpa only [Real.log_inv] using holevo_of_caps q hq qt A ps tr (B j) (dens j).1
      (dens j).2 (fun x => (p x)⁻¹) (fun x => inv_pos.mpr (positive x)) com

private theorem block_psd {J O : Type} [Fintype J] [Fintype O] [DecidableEq J] [DecidableEq O]
    (A : J → Matrix O O ℂ) (h : ∀ j,(A j).PosSemidef) : (blockDiagonal A).PosSemidef := by
  choose T ht using fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h j).nonneg
  have rep : A = fun j => (T j)ᴴ * T j := funext ht
  rw [rep,blockDiagonal_mul,← blockDiagonal_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The entire decoded classical-message/quantum-output register has Holevo
information at most log K, for arbitrary finite input law and message-dependent decoder. -/
theorem decoded_joint_holevo {I X O : Type} [Fintype X] [Fintype O] [DecidableEq O]
    (P : RSPCode I O) (word : X → I) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (qt : ∑ x,q x=1) :
    let A := fun x => blockDiagonal (P.branch (word x))
    (vnEntropy (∑ x,(q x:ℂ) • A x) - ∑ x,q x*vnEntropy (A x))*Real.log 2 ≤ Real.log P.K := by
  intro A
  obtain ⟨B,hB,cap⟩ := branch_caps P
  let D := blockDiagonal B
  let F := (P.K:ℝ)⁻¹ • D
  have kp : 0 < (P.K:ℝ) := by exact_mod_cast P.Kpos
  have pos : D.PosSemidef := block_psd B (fun j => (hB j).1)
  have tp : F.trace=1 := by
    simp [F,D,trace_smul,trace_blockDiagonal,fun j => (hB j).2,show (P.K:ℂ)≠0 by exact_mod_cast kp.ne']
  have ha x : (A x).PosSemidef := block_psd _ (fun j => (cap (word x) j).1)
  have ta x : (A x).trace=1 := by
    simpa [A,trace_blockDiagonal,RSPCode.output,trace_sum] using (output_density P (word x)).2
  have dom x : A x ≤ (P.K:ℝ) • F := by
    rw [show (P.K:ℝ) • F = D by simp [F,smul_smul,kp.ne']]
    apply Matrix.le_iff.mpr
    change (blockDiagonal B - blockDiagonal (P.branch (word x))).PosSemidef
    rw [← blockDiagonal_sub]
    exact block_psd _ (fun j => Matrix.le_iff.mp (cap (word x) j).2.1)
  simpa [← Finset.sum_mul,qt] using holevo_of_caps q hq qt A ha ta F
    (pos.smul (inv_pos.mpr kp).le) tp (fun _ => (P.K:ℝ)) (fun _ => kp) dom

private lemma density_le_one {O : Type} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (hp.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have cap i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc


/-- One-sided entropy continuity from the distinguishability by bounded effects.
The free smoothing mass is per eigenvalue; setting it to η / dim gives a
logarithmic dimension dependence. Entropies are converted to nats. -/
theorem entropy_continuity_of_tests {O : Type} [Fintype O] [DecidableEq O]
    {A B : Matrix O O ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (ta : A.trace=1) (tb : B.trace=1)
    {v δ : ℝ} (hδ : 0 < δ)
    (tests : ∀ T : Matrix O O ℂ, 0 ≤ T → T ≤ 1 → (B*T).trace.re-(A*T).trace.re ≤ v) :
    (vnEntropy A-vnEntropy B)*Real.log 2 ≤ δ*Fintype.card O+v*(Real.log (1+δ)-Real.log δ) := by
  let F : Matrix O O ℂ := B+δ • 1
  have posF : IsStrictlyPositive F :=
    (IsStrictlyPositive.smul hδ (isStrictlyPositive_one (A:=Matrix O O ℂ))).nonneg_add hB.nonneg
  let l := Real.log δ
  let w := Real.log (1+δ)-l
  have wp : 0 < w := sub_pos.mpr (Real.log_lt_log hδ (by linarith))
  have log1 (s : ℝ) : CFC.log (s • (1 : Matrix O O ℂ)) = Real.log s • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one,CFC.log_algebraMap,Algebra.algebraMap_eq_smul_one]
  have lo : l • 1 ≤ CFC.log F := by
    rw [← log1]
    exact CFC.log_le_log (le_add_of_nonneg_left hB.nonneg) (IsStrictlyPositive.smul hδ isStrictlyPositive_one)
  have hi : CFC.log F ≤ Real.log (1+δ) • 1 := by
    rw [← log1]; apply CFC.log_le_log _ posF
    unfold F; rw [add_smul,one_smul]
    exact add_le_add_left (density_le_one hB tb) _
  let T := w⁻¹ • (CFC.log F - l • 1)
  have Tpos : 0 ≤ T := smul_nonneg (inv_pos.mpr wp).le (sub_nonneg.mpr lo)
  have Tcap : T ≤ 1 := by
    have diff : CFC.log F-l • 1 ≤ w • 1 := by rw [sub_le_iff_le_add,← add_smul]; simpa [w] using hi
    have h := smul_le_smul_of_nonneg_left diff (inv_pos.mpr wp).le
    simpa [T,smul_smul,wp.ne'] using h
  have rep : CFC.log F = w • T + l • 1 := by simp [T,smul_smul,wp.ne']
  have pair (M : Matrix O O ℂ) (tM : M.trace=1) :
      (M*CFC.log F).trace.re = w*(M*T).trace.re+l := by
    rw [rep]
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,tM,
      Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
  have kl := klein hA posF
  have ent := entropy_log_reference hB hB (r:=1) zero_lt_one hδ (by simp)
  change -(vnEntropy B)*Real.log 2 ≤ _ + (B*CFC.log F).trace.re at ent
  have tF : F.trace.re = 1+δ*Fintype.card O := by simp [F,trace_add,trace_smul,tb,mul_comm]
  rw [ta,tF,pair A ta] at kl
  simp only [Real.log_one,mul_zero,zero_add,pair B tb] at ent
  have obs := mul_le_mul_of_nonneg_left (tests T Tpos Tcap) wp.le
  change _ ≤ δ*Fintype.card O+v*w
  simp only [Complex.one_re] at kl
  linarith

end DecoderReference
end


noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace OverlapTransfer

private def ev {O : Type} [Fintype O] (Z T : Matrix O O ℂ) := (Z*T).trace.re

private def column {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O) : Matrix O (Fin 1) ℂ :=
  fun i _ => x i

private lemma pure_column {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O) :
    pureDensity x = column x * (column x)ᴴ := by
  ext i j
  simp [pureDensity, column, Matrix.mul_apply, Fin.sum_univ_one]

private lemma pureTrace {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O) :
    (pureDensity x.val).trace = 1 := by
  have h : ‖x.val‖^2=1 := by rw [x.property,one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h
  simp [pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact_mod_cast h

private lemma sandwich {O : Type} [Fintype O] [DecidableEq O] (x : EuclideanSpace ℂ O)
    (T : Matrix O O ℂ) :
    pureDensity x*T*pureDensity x = (pureDensity x*T).trace • pureDensity x := by
  let V := column x
  have eq : pureDensity x=V*Vᴴ := pure_column x
  have hh : Vᴴ*T*V = (V*Vᴴ*T).trace • 1 := by
    rw [← Matrix.trace_mul_cycle Vᴴ T V]
    ext i j
    simp [Matrix.trace,Matrix.diag,Fin.sum_univ_one,Subsingleton.elim i 0,Subsingleton.elim j 0]
  rw [eq]
  calc
    _ = V*(Vᴴ*T*V)*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hh,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

private lemma test_upper {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O)
    {Z T : Matrix O O ℂ} (hz : Z.PosSemidef) (hT : 0 ≤ T) (h1 : T ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    let P := pureDensity x.val
    s*(ev Z T-Z.trace.re*ev P T) ≤ s^2*Z.trace.re+(1+s)*(Z.trace.re-ev Z P) := by
  intro P
  let Q := 1-P
  have hp : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have pp : P*P=P := (HighRate.idem x).eq
  have starP : Pᴴ=P := hp.1
  have qq : Q*Q=Q := by dsimp [Q]; noncomm_ring [pp]
  have starQ : Qᴴ=Q := by simp [Q,starP]
  have tp : P.trace = 1 := pureTrace x
  have t0 : 0 ≤ ev P T := by simpa [ev] using HighRate.trace_pair_mono hp hT
  have t1 : ev P T ≤ 1 := by simpa [ev,tp] using HighRate.trace_pair_mono hp h1
  have f0 : 0 ≤ ev Z P := by simpa [ev] using HighRate.trace_pair_mono hz hp.nonneg
  have f1 : ev Z P ≤ Z.trace.re := by
    simpa [ev] using HighRate.trace_pair_mono hz (HighRate.density_le_one hp tp)
  have a : ev Z (P*T*P) = ev P T * ev Z P := by
    have c : (P*T).trace = (ev P T : ℂ) := by
      apply Complex.ext
      · rfl
      · have h := congrArg Matrix.trace (show (P*T)ᴴ=T*P by simp [starP,hT.posSemidef.1.eq])
        rw [Matrix.trace_conjTranspose,Matrix.trace_mul_comm T P] at h
        have := congrArg Complex.im h
        simp at this
        simp only [Complex.ofReal_im]; linarith
    unfold ev
    rw [sandwich,c,Matrix.mul_smul,trace_smul]; simp [ev,P]
  have b : ev Z (Q*T*Q) ≤ Z.trace.re-ev Z P := by
    have h := (Matrix.le_iff.mp h1).mul_mul_conjTranspose_same Q
    rw [starQ,show Q*(1-T)*Q = Q-Q*T*Q by rw [Matrix.mul_sub Q 1 T,Matrix.mul_one,Matrix.sub_mul,qq]] at h
    have l := HighRate.trace_pair_mono hz (Matrix.le_iff.mpr h)
    simpa [ev,Q,Matrix.mul_sub] using l
  let W := s • P-Q
  have pd := hT.posSemidef.mul_mul_conjTranspose_same W
  have eq : W*T*Wᴴ = (s*s+s) • (P*T*P)+(1+s) • (Q*T*Q)-s • T := by
    simp only [W,Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,starP,
      Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul]
    module
  have z := HighRate.trace_pair_mono hz pd.nonneg
  rw [eq] at z
  simp only [Matrix.mul_zero,trace_zero,Complex.zero_re,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_smul,trace_sub,trace_add,trace_smul,Complex.sub_re,Complex.add_re,
    Complex.smul_re,smul_eq_mul] at z
  change 0 ≤ (s*s+s)*ev Z (P*T*P)+(1+s)*ev Z (Q*T*Q)-s*ev Z T at z
  rw [a] at z
  have af := mul_le_mul_of_nonneg_left f1 t0
  have cap := mul_le_mul_of_nonneg_right t1 (le_trans f0 f1)
  nlinarith only [z,mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1+s),
    mul_le_mul_of_nonneg_left af (by nlinarith : 0 ≤ s*s+s),mul_le_mul_of_nonneg_left cap (sq_nonneg s)]

private lemma test_abs {O : Type} [Fintype O] [DecidableEq O] (x : RSPVector O)
    {Z T : Matrix O O ℂ} (hz : Z.PosSemidef) (hT : 0 ≤ T) (h1 : T ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    let P := pureDensity x.val
    s*|ev Z T-Z.trace.re*ev P T| ≤ s^2*Z.trace.re+(1+s)*(Z.trace.re-ev Z P) := by
  intro P
  have tp : P.trace = 1 := pureTrace x
  have up := test_upper x hz hT h1 hs
  change s*(_-_*ev P T) ≤ _ at up
  have dn := test_upper x hz (sub_nonneg.mpr h1) (sub_le_self 1 hT) hs
  change s*(ev Z (1-T)-Z.trace.re*ev P (1-T)) ≤ _ at dn
  have compl (A : Matrix O O ℂ) : ev A (1-T) = A.trace.re-ev A T := by simp [ev,Matrix.mul_sub]
  rw [compl,compl,tp,Complex.one_re] at dn
  rcases le_total 0 (ev Z T-Z.trace.re*ev P T) with pos | neg
  · rwa [abs_of_nonneg pos]
  · rw [abs_of_nonpos neg]; linarith

/-- Uniformly over tests depending on the word and the classical message, the
mean branch discrepancy is controlled by the global overlap. -/
theorem block_overlap_tests {d n : ℕ} (E : PureEnsemble (Fin d))
    (P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d)) {s : ℝ} (hs : 0 < s)
    (hov : 1-s^2 ≤ pureAverageOverlap E n P)
    (T : (Fin n → Fin E.count) → Fin P.K → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hT : ∀ w j, 0 ≤ T w j) (h1 : ∀ w j, T w j ≤ 1) :
    (∑ w,wordProb E.weight n w*∑ j, |(P.branch w j*T w j).trace.re -
      (P.branch w j).trace.re*(pureDensity (pureWordVector E n w)*T w j).trace.re|) ≤ 2*s+s^2 := by
  let p := wordProb E.weight n
  let V w := pureDensity (pureWordVector E n w)
  have pt : ∑ w,p w=1 := by simp [p,wordProb,← Fintype.prod_sum,E.total]
  have pp w : 0 ≤ p w := Finset.prod_nonneg (fun i _ => E.nonnegative (w i))
  have bz w j : (P.branch w j).PosSemidef := by
    obtain ⟨_,K,_,hk⟩ := P.channel j
    unfold RSPCode.branch; rw [hk]
    exact posSemidef_sum _ (fun v _ => (((P.povm w).1 j).transpose.smul (inv_nonneg.mpr
      (by exact_mod_cast Nat.zero_le P.S))).mul_mul_conjTranspose_same _)
  have tr w : ∑ j,(P.branch w j).trace.re=1 := by
    rw [← Complex.re_sum,← trace_sum]; exact congrArg Complex.re (HighRate.output_density P w).2
  let gap w j := |ev (P.branch w j) (T w j)-(P.branch w j).trace.re*ev (V w) (T w j)|
  have line w : s*(∑ j,gap w j) ≤ s^2+(1+s)*(1-(V w*P.output w).trace.re) := by
    have l j := test_abs (⟨_,HighRate.normalized_word E w⟩ : RSPVector (Fin n → Fin d)) (bz w j) (hT w j) (h1 w j) hs
    change ∀ j, s*gap w j ≤ s^2*(P.branch w j).trace.re+(1+s)*((P.branch w j).trace.re-ev (P.branch w j) (V w)) at l
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => l j)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,tr,mul_one] at h
    have ov : ∑ j,ev (P.branch w j) (V w) = (V w*P.output w).trace.re := by
      simp [ev,RSPCode.output,Matrix.mul_sum,trace_sum,Complex.re_sum,Matrix.trace_mul_comm (V w)]
    simpa only [ov] using h
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => mul_le_mul_of_nonneg_left (line w) (pp w))
  have lhs : (∑ w,p w*(s*∑ j,gap w j)) = s*∑ w,p w*∑ j,gap w j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
  have rhs : (∑ w,p w*(s^2+(1+s)*(1-(V w*P.output w).trace.re))) =
      s^2+(1+s)*(1-pureAverageOverlap E n P) := by
    unfold pureAverageOverlap
    simp only [mul_sub,mul_one,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.sum_mul,pt,one_mul]
    simp only [p,V]; ring_nf
  rw [lhs,rhs] at total
  change (∑ w,p w*∑ j,gap w j) ≤ _
  apply le_of_mul_le_mul_left (a:=s) _ hs
  nlinarith only [total,mul_le_mul_of_nonneg_left hov (by linarith : 0 ≤ 1+s)]

/-- The entropy of an ideal posterior mean is bounded by the decoded posterior
Holevo information plus a dimension-dependent average-overlap penalty. -/
theorem posterior_holevo_transfer {X O : Type} [Fintype X] [Fintype O] [DecidableEq O]
    (q : X → ℝ) (hq : ∀ i, 0 ≤ q i) (qt : ∑ i,q i=1)
    (x : X → RSPVector O) (Z : X → Matrix O O ℂ) (hz : ∀ i,(Z i).PosSemidef) (zt : ∀ i,(Z i).trace=1)
    {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) :
    let P := fun i => pureDensity (x i).val
    let loss := 1-∑ i,q i*(Z i*P i).trace.re
    (vnEntropy (∑ i,(q i:ℂ) • P i) - vnEntropy (∑ i,(q i:ℂ) • Z i) +
      ∑ i,q i*vnEntropy (Z i))*Real.log 2 ≤
      2*(δ*Fintype.card O + (s+(1+s)/s*loss)*(Real.log (1+δ)-Real.log δ)) := by
  intro P loss
  let g i := s+(1+s)/s*(1-ev (Z i) (P i))
  let V := ∑ i,q i*g i
  let W := Real.log (1+δ)-Real.log δ
  have pp i : (P i).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have pt i : (P i).trace=1 := pureTrace (x i)
  have eP i : vnEntropy (P i)=0 := HighRate.entropy_idem (HighRate.idem (x i))
  have test (i) (T : Matrix O O ℂ) (h0 : 0 ≤ T) (h1 : T ≤ 1) : |ev (Z i) T-ev (P i) T| ≤ g i := by
    have l := test_abs (x i) (hz i) h0 h1 hs
    change s*|ev (Z i) T-(Z i).trace.re*ev (P i) T| ≤ s^2*(Z i).trace.re+(1+s)*((Z i).trace.re-ev (Z i) (P i)) at l
    rw [zt,Complex.one_re,one_mul,mul_one] at l
    apply le_of_mul_le_mul_left (a:=s) _ hs
    calc
      _ ≤ _ := l
      _ = s*g i := by dsimp [g]; field_simp <;> ring
  have direct i := DecoderReference.entropy_continuity_of_tests (hz i) (pp i) (zt i) (pt i) hδ
    (fun T h0 h1 => by
      change ev (P i) T-ev (Z i) T ≤ g i
      linarith [(abs_le.mp (test i T h0 h1)).1])
  let mix (A : X → Matrix O O ℂ) := ∑ i,(q i:ℂ) • A i
  have mixPos (A : X → Matrix O O ℂ) (hp : ∀ i,(A i).PosSemidef) : (mix A).PosSemidef :=
    posSemidef_sum _ (fun i _ => (hp i).smul (show 0 ≤ (q i:ℂ) by exact_mod_cast hq i))
  have mixTrace (A : X → Matrix O O ℂ) (ht : ∀ i,(A i).trace=1) : (mix A).trace=1 := by
    simp [mix,trace_sum,trace_smul,ht,← Complex.ofReal_sum,qt]
  have mixEv (A : X → Matrix O O ℂ) T : ev (mix A) T = ∑ i,q i*ev (A i) T := by
    simp [mix,ev,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum]
  have ht T (h0 : 0 ≤ T) (h1 : T ≤ 1) : ev (mix Z) T - ev (mix P) T ≤ V := by
    simp only [mixEv,← Finset.sum_sub_distrib,← mul_sub]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (test i T h0 h1)).2 (hq i))
  have mixBound := DecoderReference.entropy_continuity_of_tests (mixPos P pp) (mixPos Z hz) (mixTrace P pt) (mixTrace Z zt) hδ ht
  simp only [eP,sub_zero] at direct
  have avg := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (direct i) (hq i))
  change (∑ i,q i*(vnEntropy (Z i)*Real.log 2)) ≤ ∑ i,q i*(δ*Fintype.card O+g i*W) at avg
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,qt,one_mul] at avg
  have vg : V=s+(1+s)/s*loss := by
    dsimp only [V,g,loss,ev]
    simp only [mul_sub,mul_one,Finset.mul_sum,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,qt,one_mul]
    ring_nf
  change (vnEntropy (mix P)-vnEntropy (mix Z)+_)*_ ≤ 2*(_+_*W)
  rw [← vg]; change (vnEntropy (mix P)-vnEntropy (mix Z))*Real.log 2 ≤ δ*Fintype.card O+V*W at mixBound
  change _ ≤ δ*Fintype.card O+V*W at avg
  linarith

private theorem posterior_resources {I X O : Type} [Fintype X] [Fintype O] [DecidableEq O]
    (P : RSPCode I O) (j : Fin P.K) (word : X → I) (t : X → RSPVector O)
    (q : X → ℝ) (hq : ∀ i,0 ≤ q i) (qt : ∑ i,q i=1)
    (pos : ∀ i,0 < (P.branch (word i) j).trace.re) {s δ : ℝ} (hs : 0<s) (hd : 0<δ) :
    let a := fun i => (P.branch (word i) j).trace.re
    let Z := fun i => (a i)⁻¹ • P.branch (word i) j
    let V := fun i => pureDensity (t i).val
    let loss := 1-∑ i,q i*ev (Z i) (V i)
    vnEntropy (∑ i,(q i:ℂ) • V i)*Real.log 2 ≤
      min (Real.log P.S) (∑ i,q i*(-Real.log (a i))) +
        2*(δ*Fintype.card O+(s+(1+s)/s*loss)*(Real.log (1+δ)-Real.log δ)) := by
  intro a Z V loss
  obtain ⟨_,_,caps⟩ := DecoderReference.branch_caps P
  have hp i := (caps (word i) j).1
  have ps i : (Z i).PosSemidef := (hp i).smul (show 0 ≤ (a i)⁻¹ from (inv_pos.mpr (pos i)).le)
  have tr i : (Z i).trace=1 := by
    have eq : (P.branch (word i) j).trace = (a i:ℂ) := by
      apply Complex.ext <;> simp [a,(Complex.nonneg_iff.mp (hp i).trace_nonneg).2]
    change ((a i)⁻¹ • P.branch (word i) j).trace=1
    rw [trace_smul,eq]; change (((a i)⁻¹:ℝ):ℂ)*(a i:ℂ)=1
    simp [show a i ≠ 0 from (pos i).ne']
  have dec := DecoderReference.decoded_message_holevo P j word q hq qt pos
  change (vnEntropy (∑ i,(q i:ℂ) • Z i) - ∑ i,q i*vnEntropy (Z i))*Real.log 2 ≤ _ at dec
  have comp := posterior_holevo_transfer q hq qt t Z ps tr hs hd
  change (vnEntropy (∑ i,(q i:ℂ) • V i) - vnEntropy (∑ i,(q i:ℂ) • Z i) + ∑ i,q i*vnEntropy (Z i))*Real.log 2 ≤
    2*(δ*Fintype.card O+(s+(1+s)/s*loss)*(Real.log (1+δ)-Real.log δ)) at comp
  linarith

/-- The ideal input-word posteriors of the code satisfy both finite-block resource
inequalities. The classical term is the conditional Shannon entropy H(J|X) in nats. -/
theorem ideal_block_resources {d n : ℕ} (E : PureEnsemble (Fin d))
    (P : RSPCode (Fin n → Fin E.count) (Fin n → Fin d))
    {s δ : ℝ} (hs : 0<s) (hd : 0<δ) (hov : 1-s^2 ≤ pureAverageOverlap E n P) :
    let p := wordProb E.weight n
    let a := fun x j => (P.branch x j).trace.re
    let w := fun j => ∑ x,p x*a x j
    let V := fun x => pureDensity (pureWordVector E n x)
    let mean := fun j => ∑ x,((p x*a x j/w j:ℝ):ℂ) • V x
    (∑ j,w j*vnEntropy (mean j))*Real.log 2 ≤
      min (Real.log P.S) (∑ x,p x*∑ j,Real.negMulLog (a x j)) +
      2*(δ*(d^n:ℕ)+(2*s+s^2)*(Real.log (1+δ)-Real.log δ)) := by
  classical
  intro p a w V mean
  let X := Fin n → Fin E.count
  let O := Fin n → Fin d
  let D : ℝ := Fintype.card O
  let W := Real.log (1+δ)-Real.log δ
  have wp : 0 < W := sub_pos.mpr (Real.log_lt_log hd (by linarith))
  let b := (1+s)/s
  have bp : 0 ≤ b := div_nonneg (by linarith) hs.le
  let Xv (x : X) : RSPVector O := ⟨_,HighRate.normalized_word E x⟩
  obtain ⟨_,_,caps⟩ := DecoderReference.branch_caps P
  have ps x j := (caps x j).1
  have ap x j : 0 ≤ a x j := (Complex.nonneg_iff.mp (ps x j).trace_nonneg).1
  have pp x : 0 ≤ p x := Finset.prod_nonneg (fun i _ => E.nonnegative (x i))
  have pt : ∑ x,p x=1 := by simp [p,wordProb,← Fintype.prod_sum,E.total]
  have atot x : ∑ j,a x j=1 := by
    dsimp only [a]; rw [← Complex.re_sum,← trace_sum]
    exact congrArg Complex.re (HighRate.output_density P x).2
  have wt : ∑ j,w j=1 := by dsimp only [w]; rw [Finset.sum_comm]; simp [← Finset.mul_sum,atot,pt]
  have wn j : 0 ≤ w j := Finset.sum_nonneg (fun x _ => mul_nonneg (pp x) (ap x j))
  let ov j := ∑ x,p x*ev (P.branch x j) (V x)
  let msg j := ∑ x,p x*Real.negMulLog (a x j)
  let err j := 2*(w j*(δ*D)+(w j*s+b*(w j-ov j))*W)
  let val j := w j*vnEntropy (mean j)*Real.log 2
  have row j : val j ≤ w j*Real.log P.S + err j ∧ val j ≤ msg j + err j := by
    let good := fun x : X => 0 < a x j
    let G := Subtype good
    have zero x (hx : ¬good x) : a x j=0 := le_antisymm (not_lt.mp hx) (ap x j)
    have za x (hx : ¬good x) : P.branch x j = 0 := by
      apply (ps x j).trace_eq_zero_iff.mp
      apply Complex.ext
      · exact zero x hx
      · exact (Complex.nonneg_iff.mp (ps x j).trace_nonneg).2.symm
    have extend {M : Type} [AddCommMonoid M] (f : X → M) (van : ∀ x, ¬good x → f x=0) :
        ∑ x : G, f x.val = ∑ x,f x := by
      have h := Fintype.sum_subtype_add_sum_subtype good f
      have z : ∑ x : {x // ¬good x},f x.val=0 := Finset.sum_eq_zero (fun x _ => van _ x.property)
      simpa only [z,add_zero] using h
    have joint := fun x => mul_nonneg (pp x) (ap x j)
    by_cases hz : w j=0
    · have zx x : p x*a x j=0 := le_antisymm
        ((Finset.single_le_sum (fun y _ => joint y) (Finset.mem_univ x)).trans hz.le) (joint x)
      have v0 : ov j=0 := by
        apply Finset.sum_eq_zero; intro x _
        rcases mul_eq_zero.mp (zx x) with h|h
        · simp [h]
        · simp [za x (by change ¬0<a x j; simp [h]),ev]
      have m0 : msg j=0 := by simp [msg,Real.negMulLog,← mul_assoc,zx]
      simp [val,err,hz,v0,m0]
    have hpos := lt_of_le_of_ne (wn j) (Ne.symm hz)
    let q (x : G) := p x.val*a x.val j / w j
    have qt : ∑ x,q x=1 := by
      dsimp [q]; rw [← Finset.sum_div,extend (fun x => p x*a x j) (fun x h => by simp [zero x h])]
      exact div_self hz
    let Z (x : G) := (a x.val j)⁻¹ • P.branch x.val j
    have step := posterior_resources P j Subtype.val (fun x : G => Xv x.val) q
      (fun x => div_nonneg (joint x.val) hpos.le) qt (fun x => x.property) hs hd
    have m : ∑ x : G,(q x:ℂ) • V x.val = mean j := extend (fun x => ((p x*a x j/w j:ℝ):ℂ) • V x) (fun x h => by simp [zero x h])
    let L := 1-∑ x : G,q x*ev (Z x) (V x.val)
    change vnEntropy (∑ x : G,(q x:ℂ) • V x.val)*Real.log 2 ≤
      min (Real.log P.S) (∑ x : G,q x*(-Real.log (a x.val j)))+2*(δ*D+(s+b*L)*W) at step
    rw [m] at step
    have qjoint x : w j*q x=p x.val*a x.val j := by dsimp [q]; field_simp
    have loss : w j*L=w j-ov j := by
      dsimp only [L]; rw [mul_sub,mul_one,Finset.mul_sum]
      congr 1
      calc
        _ = ∑ x : G,p x.val*ev (P.branch x.val j) (V x.val) := by
          apply Finset.sum_congr rfl; intro x _
          rw [← mul_assoc,qjoint]
          simp only [Z,ev,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
          field_simp [show a x.val j ≠ 0 from x.property.ne']
        _ = _ := extend (fun x => p x*ev (P.branch x j) (V x)) (fun x h => by simp [za x h,ev])
    have cm : w j*(∑ x : G,q x*(-Real.log (a x.val j)))=msg j := by
      rw [Finset.mul_sum]; simp_rw [← mul_assoc,qjoint]
      unfold msg; simp only [Real.negMulLog,neg_mul,mul_neg,← mul_assoc,Finset.sum_neg_distrib]
      congr 1
      exact extend (fun x => p x*a x j*Real.log (a x j)) (fun x h => by simp [zero x h])
    have scaled := mul_le_mul_of_nonneg_left step hpos.le
    have eq : w j*(2*(δ*D+(s+b*L)*W))=err j := by dsimp [err]; linear_combination 2*b*W*loss
    rw [mul_add,eq,mul_min_of_nonneg _ _ hpos.le,cm] at scaled
    change w j*(vnEntropy (mean j)*Real.log 2) ≤ _ at scaled
    dsimp [val]; constructor <;> nlinarith only [scaled,min_le_left (w j*Real.log P.S) (msg j),min_le_right (w j*Real.log P.S) (msg j)]
  have os : ∑ j,ov j = pureAverageOverlap E n P := by
    dsimp [ov,pureAverageOverlap]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.mul_sum]
    congr 1
    change (∑ j,ev (P.branch x j) (V x)) = (V x*P.output x).trace.re
    rw [Matrix.trace_mul_comm]
    simp [ev,RSPCode.output,Matrix.sum_mul,trace_sum,Complex.re_sum]
  have es : ∑ j,err j ≤ 2*(δ*D+(2*s+s^2)*W) := by
    dsimp only [err]; rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,wt,os,one_mul]
    have e := mul_le_mul_of_nonneg_left (sub_le_sub_left hov 1) bp
    have identity : b*s^2=s+s^2 := by dsimp [b]; field_simp <;> ring
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ wp.le
    linarith
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (row j).1)
  have hK := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (row j).2)
  have cm : ∑ j,msg j=∑ x,p x*∑ j,Real.negMulLog (a x j) := by unfold msg; rw [Finset.sum_comm]; simp [Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib,← Finset.sum_mul,wt,one_mul,cm] at hS hK
  have dim : D = (d^n:ℕ) := by simp [D,O,Fintype.card_pi]
  rw [← dim]; change _ ≤ min _ _ + 2*(δ*D+(2*s+s^2)*W)
  rw [← min_add_add_right]
  exact le_min (hS.trans (add_le_add_right es _)) (hK.trans (add_le_add_right es _))

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

/-- The remaining ideal-product-posterior inequality. The quantified channel is
classical and arbitrary. No decoder, fidelity or entanglement resource occurs. -/
def idealPrefixBound {d : ℕ} (E : PureEnsemble (Fin d)) : Prop :=
  ∀ θ : ℝ, 0<θ → θ<1 → ∀ (L : (Fin E.count → ℝ) →ₗ[ℝ] ℝ) (t : ℝ),
    (∀ q : stdSimplex ℝ (Fin E.count), t+L q.val ≤
      vnEntropy (∑ i,(q.val i:ℂ) • pureDensity (E.vector i))-θ*classicalEntropy q.val) →
    ∀ (n K : ℕ), 0<n → 0<K → ∀ a : (Fin n → Fin E.count) → Fin K → ℝ,
    (∀ x j,0 ≤ a x j) → (∀ x,∑ j,a x j=1) →
    let p := wordProb E.weight n
    let w := fun j => ∑ x,p x*a x j
    let mean := fun j => ∑ x,((p x*a x j/w j:ℝ):ℂ) • pureDensity (pureWordVector E n x)
    n*(t+L E.weight+θ*classicalEntropy E.weight)*Real.log 2 ≤
      (∑ j,w j*vnEntropy (mean j))*Real.log 2 +
      θ*(Real.log K-∑ x,p x*∑ j,Real.negMulLog (a x j))

theorem weighted_blocks_of_prefix {d : ℕ} (hd : 0<d) (E : PureEnsemble (Fin d))
    (prefixBound : idealPrefixBound E) : HighRate.weightedBlockConverse E := by
  intro θ hp hlt L t minor η hη
  let l := Real.log 2
  have lp : 0<l := Real.log_pos (by norm_num)
  let C := 1+Real.log d
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dc := Real.log_nonneg d1
  have cp : 0<C := by dsimp [C]; linarith
  have l1 : l ≤ 1 := by dsimp [l]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let s := min (1:ℝ) (η*l/(12*C))
  have sp : 0<s := lt_min zero_lt_one (div_pos (mul_pos hη lp) (by positivity))
  have s1 : s ≤ 1 := min_le_left .. 
  have small : s*(12*C) ≤ η*l := (le_div_iff₀ (by positivity : 0<12*C)).mp (min_le_right ..)
  obtain ⟨N,hN⟩ := exists_nat_gt (4/(η*l))
  refine ⟨s^2,sq_pos_of_pos sp,N,?_⟩
  intro n hn P hov
  have size : 4/(η*l)<(n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have np : 0<(n:ℝ) := (div_pos (by norm_num) (mul_pos hη lp)).trans size
  have nn : 0<n := by exact_mod_cast np
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast nn
  let D := (d:ℝ)^n
  have D1 : 1 ≤ D := one_le_pow₀ d1
  have Dp := zero_lt_one.trans_le D1
  have invp := inv_pos.mpr Dp
  let a x j := (P.branch x j).trace.re
  let p := wordProb E.weight n
  let w j := ∑ x,p x*a x j
  let mean j := ∑ x,((p x*a x j/w j:ℝ):ℂ) • pureDensity (pureWordVector E n x)
  let H := (∑ j,w j*vnEntropy (mean j))*l
  let M := ∑ x,p x*∑ j,Real.negMulLog (a x j)
  obtain ⟨_,_,caps⟩ := DecoderReference.branch_caps P
  have non x j : 0 ≤ a x j := (Complex.nonneg_iff.mp (caps x j).1.trace_nonneg).1
  have tot x : ∑ j,a x j=1 := by
    unfold a; rw [← Complex.re_sum,← trace_sum]; exact congrArg Complex.re (HighRate.output_density P x).2
  let T := t+L E.weight+θ*classicalEntropy E.weight
  have pred : n*T*l ≤ H+θ*(Real.log P.K-M) := prefixBound θ hp hlt L t minor n P.K nn P.Kpos a non tot
  have res := ideal_block_resources E P sp invp hov
  simp only [Nat.cast_pow] at res
  change H ≤ min (Real.log P.S) M + 2*(D⁻¹*D+(2*s+s^2)*(Real.log (1+D⁻¹)-Real.log D⁻¹)) at res
  have logcap : Real.log (1+D⁻¹)-Real.log D⁻¹ ≤ n*C := by
    rw [Real.log_inv]; dsimp [D,C]; rw [Real.log_pow]
    have h := Real.log_le_log (by positivity : 0<1+D⁻¹) (show 1+D⁻¹ ≤ 2 by linarith [inv_le_one_of_one_le₀ D1])
    change Real.log (1+D⁻¹) ≤ l at h
    change Real.log (1+D⁻¹) - -(n*Real.log d) ≤ _
    linarith
  have mult : 0 ≤ 2*s+s^2 := by positivity
  have err := mul_le_mul_of_nonneg_left logcap mult
  have ssmall : (2*s+s^2)*C ≤ η*l/4 := by
    nlinarith only [small,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 sp.le) cp.le]
  have overhead := (div_lt_iff₀ (mul_pos hη lp)).mp size
  have er : 2*(D⁻¹*D+(2*s+s^2)*(Real.log (1+D⁻¹)-Real.log D⁻¹)) ≤ n*(η*l) := by
    rw [inv_mul_cancel₀ Dp.ne']; nlinarith only [err,mul_le_mul_of_nonneg_left ssmall np.le,overhead]
  have conv : min (Real.log P.S) M ≤ θ*M+(1-θ)*Real.log P.S := by
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_right (Real.log P.S) M) hp.le,
      mul_le_mul_of_nonneg_left (min_le_left (Real.log P.S) M) (sub_nonneg.mpr hlt.le)]
  have goal : n*T*l ≤ θ*Real.log P.K+(1-θ)*Real.log P.S+n*(η*l) := by linarith
  change T ≤ θ*(Real.log P.K/l/n)+(1-θ)*(Real.log P.S/l/n)+η
  field_simp [lp.ne',np.ne']
  linarith
end OverlapTransfer
end
noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- Theorem 11, PDF pp.6–7. The operational curve equals the minimum over equation (5),
including the attainment assertion at feasible rates. Repeated targets are allowed. -/
theorem pure_ensemble_tradeoff_of_ideal_prefix {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d))
    (R : ℝ) (hR : 0 ≤ R) (hPrefix : OverlapTransfer.idealPrefixBound E) :
    pureOperational E R = rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ∧
    rspMinimumAttained E.weight (fun i => pureDensity (E.vector i)) R ∧
    (pureOperational E R ≠ ⊤ → RSPPureAchievable E R (pureOperational E R).toReal) := by
  exact pure_ensemble_tradeoff_of_weighted_blocks hd E R hR (OverlapTransfer.weighted_blocks_of_prefix hd E hPrefix)


end QAlgorithms.Papers.Independent.Intakenext100.P54

end


noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PosteriorChain

private abbrev Word (n m : ℕ) := Fin n → Fin m
private def hn {X : Type} [Fintype X] (p : X → ℝ) := ∑ x,Real.negMulLog (p x)
private def mean {d n : ℕ} (E : PureEnsemble (Fin d)) (q : Word n E.count → ℝ) :=
  ∑ x,(q x:ℂ) • pureDensity (pureWordVector E n x)
private def score {m n : ℕ} (v : Fin m → ℝ) (x : Word n m) := ∑ z,v (x z)

private theorem cons_sum {n m : ℕ} {M : Type} [AddCommMonoid M] (f : Word (n+1) m → M) :
    ∑ x,f x = ∑ i,∑ y : Word n m, f (Fin.cons i y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)).sum_comp f,Fintype.sum_prod_type]; rfl

private theorem chain_row {X : Type} [Fintype X] (p : ℝ) (q : X → ℝ) (qt : ∑ x,q x=1) :
    (∑ x,Real.negMulLog (p*q x))=Real.negMulLog p+p*hn q := by
  simp [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,qt,hn]

private theorem disintegrate {X Y : Type} [Fintype X] [Fintype Y] (a : X → Y → ℝ)
    (h : ∀ i y,0 ≤ a i y) (fallback : Y → ℝ) (fp : ∀ y,0 ≤ fallback y) (ft : ∑ y,fallback y=1) :
    ∃ q : X → Y → ℝ, (∀ i y,0 ≤ q i y) ∧ (∀ i,∑ y,q i y=1) ∧
      ∀ i y, (∑ z,a i z)*q i y = a i y := by
  classical
  let w i := ∑ z,a i z
  let q i y := if w i=0 then fallback y else a i y/w i
  have wp i : 0 ≤ w i := Finset.sum_nonneg (fun z _ => h i z)
  refine ⟨q,?_,?_,?_⟩
  · intro i y; dsimp [q]; split <;> first | exact fp _ | exact div_nonneg (h _ _) (wp _)
  · intro i; by_cases hz : w i=0
    · simpa [q,hz] using ft
    · simp [q,hz,← Finset.sum_div,show ∑ z,a i z=w i from rfl]
  · intro i y; change w i*q i y=_
    by_cases hz : w i=0
    · have le := Finset.single_le_sum (fun z _ => h i z) (Finset.mem_univ y)
      have az := le_antisymm (le.trans hz.le) (h i y)
      simp [az,hz]
    · simp [q,hz]; field_simp

/-- Strong concavity of entropy for a mixture of products with pure first factors.
The product matrix is indexed by the head and tail of a word. -/
def productMixing {d : ℕ} (E : PureEnsemble (Fin d)) : Prop :=
  ∀ (n : ℕ) (r : Fin E.count → ℝ), (∀ i,0 ≤ r i) → (∑ i,r i=1) →
    ∀ B : Fin E.count → Matrix (Word n d) (Word n d) ℂ,
    (∀ i,(B i).PosSemidef) → (∀ i,(B i).trace=1) →
    vnEntropy (∑ i,(r i:ℂ) • pureDensity (E.vector i)) + ∑ i,r i*vnEntropy (B i) ≤
      vnEntropy (∑ i,(r i:ℂ) • (fun u v : Word (n+1) d =>
        pureDensity (E.vector i) (u 0) (v 0)*B i (Fin.tail u) (Fin.tail v) : Matrix _ _ ℂ))

private theorem mean_split {n d : ℕ} (E : PureEnsemble (Fin d)) (q : Word (n+1) E.count → ℝ)
    (r : Fin E.count → ℝ) (b : Fin E.count → Word n E.count → ℝ)
    (joint : ∀ i y,r i*b i y=q (Fin.cons i y)) :
    mean E q = ∑ i,(r i:ℂ) • (fun u v : Word (n+1) d =>
      pureDensity (E.vector i) (u 0) (v 0)*mean E (b i) (Fin.tail u) (Fin.tail v) : Matrix _ _ ℂ) := by
  unfold mean
  rw [cons_sum]
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro y _
  rw [← joint]
  simp [pureDensity,pureWordVector,Fin.prod_univ_succ,Fin.tail_def,Fin.cons_zero,Fin.cons_succ,mul_assoc,mul_comm,mul_left_comm]

private lemma mean_density {n d : ℕ} (E : PureEnsemble (Fin d)) (q : Word n E.count → ℝ)
    (hp : ∀ y,0 ≤ q y) (ht : ∑ y,q y=1) : (mean E q).PosSemidef ∧ (mean E q).trace=1 := by
  have tr (x : Word n E.count) : (pureDensity (pureWordVector E n x)).trace=1 := by
    have h : ‖pureWordVector E n x‖^2=1 := by rw [HighRate.normalized_word,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simp [pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  exact ⟨posSemidef_sum _ (fun y _ => (Matrix.posSemidef_vecMulVec_self_star _).smul
    (show 0 ≤ (q y:ℂ) by exact_mod_cast hp y)),by simp [mean,trace_sum,trace_smul,tr,← Complex.ofReal_sum,ht]⟩

private lemma bits {m : ℕ} (q : Fin m → ℝ) : classicalEntropy q * Real.log 2 = hn q := by
  simpa [hn,Real.negMulLog] using HighRate.entropy_formula q

private lemma weighted_split {X Y : Type} [Fintype X] [Fintype Y]
    (r : X → ℝ) (b : X → Y → ℝ) (bt : ∀ i,∑ y,b i y=1) (v : X → ℝ) (f : Y → ℝ) :
    (∑ i,∑ y,(r i*b i y)*(v i+f y)) = ∑ i,r i*v i + ∑ i,r i*(∑ y,b i y*f y) := by
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  simp only [mul_add,mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,bt,one_mul]

private lemma tensorize {d : ℕ} (E : PureEnsemble (Fin d)) (mixing : productMixing E)
    (θ : ℝ) (v : Fin E.count → ℝ)
    (single : ∀ r : Fin E.count → ℝ, (∀ i,0 ≤ r i) → (∑ i,r i=1) →
      (∑ i,r i*v i)*Real.log 2 + θ*hn r ≤ vnEntropy (∑ i,(r i:ℂ) • pureDensity (E.vector i))*Real.log 2)
    (n : ℕ) (q : Word n E.count → ℝ) (hp : ∀ y,0 ≤ q y) (ht : ∑ y,q y=1) :
    (∑ y,q y*score v y)*Real.log 2 + θ*hn q ≤ vnEntropy (mean E q)*Real.log 2 := by
  induction n with
  | zero =>
    have qt : q default=1 := by simpa only [Fintype.sum_unique] using ht
    have en := HighRate.entropy_idem (HighRate.idem (⟨_,HighRate.normalized_word E (default : Word 0 E.count)⟩ : RSPVector (Word 0 d)))
    simpa [mean,score,hn,qt,en] 
  | succ n ih =>
    let r i := ∑ y : Word n E.count,q (Fin.cons i y)
    have rp i : 0 ≤ r i := Finset.sum_nonneg (fun y _ => hp _)
    have rt : ∑ i,r i=1 := (cons_sum q).symm.trans ht
    let prior := wordProb E.weight n
    have fp y : 0 ≤ prior y := Finset.prod_nonneg (fun i _ => E.nonnegative _)
    have ft : ∑ y,prior y=1 := by simp [prior,wordProb,← Fintype.prod_sum,E.total]
    obtain ⟨b,bp,bt,joint⟩ := disintegrate (fun i y => q (Fin.cons i y)) (fun i y => hp _) prior fp ft
    change ∀ i y,r i*b i y=q (Fin.cons i y) at joint
    have ent : hn q=hn r+∑ i,r i*hn (b i) := by
      change (∑ x,Real.negMulLog (q x))=_; rw [cons_sum]; simp_rw [← joint,chain_row _ _ (bt _)]
      exact Finset.sum_add_distrib
    have expectation : (∑ y,q y*score v y)=(∑ i,r i*v i)+∑ i,r i*(∑ y,b i y*score v y) := by
      rw [cons_sum]
      simp_rw [← joint,show ∀ i (y : Word n E.count),score v (Fin.cons i y)=v i+score v y by
        intro i y; simp [score,Fin.sum_univ_succ]]
      exact weighted_split r b bt v (score v)
    have htail := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
      (ih (b i) (bp i) (bt i)) (rp i))
    have he := mixing n r rp rt (fun i => mean E (b i)) (fun i => (mean_density E _ (bp i) (bt i)).1)
      (fun i => (mean_density E _ (bp i) (bt i)).2)
    have he2 := he.trans_eq (congrArg vnEntropy (mean_split E q r b joint)).symm
    have hs := single r rp rt
    simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul] at htail
    have move : (∑ i,r i*θ*hn (b i))=θ*∑ i,r i*hn (b i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [move] at htail
    rw [ent,expectation]
    linarith [mul_le_mul_of_nonneg_right he2 (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

private theorem iid_moments {m : ℕ} (p : Fin m → ℝ) (pt : ∑ i,p i=1) (v : Fin m → ℝ) (n : ℕ) :
    hn (wordProb p n)=n*hn p ∧ (∑ x,wordProb p n x*score v x)=n*∑ i,p i*v i := by
  induction n with
  | zero => simp [score,wordProb,hn]
  | succ n ih =>
    have split (i) (x : Word n m) : wordProb p (n+1) (Fin.cons i x)=p i*wordProb p n x := by
      simp [wordProb,Fin.prod_univ_succ]
    have st : ∑ x,wordProb p n x=1 := by simp [wordProb,← Fintype.prod_sum,pt]
    constructor
    · change (∑ x,Real.negMulLog (wordProb p (n+1) x))=_
      rw [cons_sum]; simp_rw [split,chain_row _ _ st]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,pt,ih.1]
      change hn p+1*(n*hn p)=_; push_cast; ring
    · rw [cons_sum]; simp_rw [split,show ∀ i (x : Word n m),score v (Fin.cons i x)=v i+score v x by
        intro i x; simp [score,Fin.sum_univ_succ]]
      rw [weighted_split p (fun _ => wordProb p n) (fun _ => st) v (score v),← Finset.sum_mul,pt,ih.2]
      push_cast; ring

private lemma entropy_cap {K : ℕ} (hK : 0<K) (w : Fin K → ℝ)
    (wp : ∀ j,0 ≤ w j) (wt : ∑ j,w j=1) : hn w ≤ Real.log K := by
  have kp : 0<(K:ℝ) := by exact_mod_cast hK
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Real.negMulLog_le_one_sub_self (mul_nonneg kp.le (wp j)))
  simp only [Real.negMulLog_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,wt,mul_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change Real.negMulLog K + K*hn w ≤ _ at h
  simp only [Real.negMulLog] at h
  apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ kp
  linarith

/-- Averaging the word-posterior inequality removes the message and gives the
mission prefix bound, including zero-probability words and messages. -/
theorem prefix_of_productMixing {d : ℕ} (E : PureEnsemble (Fin d)) (mixing : productMixing E) :
    OverlapTransfer.idealPrefixBound E := by
  intro θ hp hθ L t minor n K hn' hK a ap atot p w M
  let v i := t+L (Pi.single i 1)
  have affine (r : Fin E.count → ℝ) (rt : ∑ i,r i=1) : (∑ i,r i*v i)=t+L r := by
    have dec : (∑ i,r i • Pi.single i (1:ℝ))=r := by
      ext j; simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
    have lm : L r = ∑ i,r i*L (Pi.single i 1) := by
      conv_lhs => rw [← dec,map_sum]; simp
    simp [v,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,rt,lm]
  have single (r : Fin E.count → ℝ) (rp : ∀ i,0 ≤ r i) (rt : ∑ i,r i=1) :
      (∑ i,r i*v i)*Real.log 2+θ*hn r ≤ vnEntropy (∑ i,(r i:ℂ) • pureDensity (E.vector i))*Real.log 2 := by
    have h := minor (⟨r,rp,rt⟩ : stdSimplex ℝ (Fin E.count))
    change t+L r ≤ _-θ*classicalEntropy r at h
    rw [affine _ rt,← bits]
    linarith [mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  have pp x : 0≤p x := Finset.prod_nonneg (fun i _ => E.nonnegative _)
  have pt : ∑ x,p x=1 := by simp [p,wordProb,← Fintype.prod_sum,E.total]
  have wp j : 0≤w j := Finset.sum_nonneg (fun x _ => mul_nonneg (pp x) (ap x j))
  have wt : ∑ j,w j=1 := by dsimp only [w]; rw [Finset.sum_comm]; simp [← Finset.mul_sum,atot,pt]
  obtain ⟨q,qp,qt,joint⟩ := disintegrate (fun j x => p x*a x j) (fun j x => mul_nonneg (pp x) (ap x j)) p pp pt
  change ∀ j x,w j*q j x=p x*a x j at joint
  have marg x : ∑ j,w j*q j x = p x := by simp [joint,← Finset.mul_sum,atot]
  have cm : (∑ j,w j*hn (q j)) = hn p + (∑ x,p x*hn (a x)) - hn w := by
    have e : ∑ j,∑ x,Real.negMulLog (w j*q j x) = ∑ x,∑ j,Real.negMulLog (p x*a x j) := by
      simp_rw [joint]; rw [Finset.sum_comm]
    simp_rw [chain_row _ _ (qt _),chain_row _ _ (atot _)] at e
    simp only [Finset.sum_add_distrib] at e
    dsimp only [hn] at *; linarith only [e]
  have sc : (∑ j,w j*(∑ x,q j x*score v x))=∑ x,p x*score v x := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul,marg]
  have energy j : w j*vnEntropy (mean E (q j))=w j*vnEntropy (M j) := by
    by_cases hz : w j=0
    · simp [hz]
    · have eq x : p x*a x j / w j=q j x := by rw [← joint]; field_simp
      simp only [M,mean,eq]
  have posterior := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left
    (tensorize E mixing θ v single n (q j) (qp j) (qt j)) (wp j))
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,energy,sc] at posterior
  have mov : (∑ j,w j*θ*hn (q j))=θ*∑ j,w j*hn (q j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [mov,cm] at posterior
  obtain ⟨iH,iV⟩ := iid_moments E.weight E.total v n
  change hn p = n*hn E.weight at iH
  change (∑ x,p x*score v x)=_ at iV
  rw [iH,iV,affine _ E.total,← bits] at posterior
  change _ ≤ _ + θ*(Real.log K-∑ x,p x*hn (a x))
  linarith [mul_le_mul_of_nonneg_left (entropy_cap hK w wp wt) hp.le]

end PosteriorChain
end
noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- Theorem 11, PDF pp.6–7. The operational curve equals the minimum over equation (5),
including the attainment assertion at feasible rates. Repeated targets are allowed. -/
theorem pure_ensemble_tradeoff_of_product_mixing {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d))
    (R : ℝ) (hR : 0 ≤ R) (mixing : PosteriorChain.productMixing E) :
    pureOperational E R = rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ∧
    rspMinimumAttained E.weight (fun i => pureDensity (E.vector i)) R ∧
    (pureOperational E R ≠ ⊤ → RSPPureAchievable E R (pureOperational E R).toReal) := by
  exact pure_ensemble_tradeoff_of_ideal_prefix hd E R hR (PosteriorChain.prefix_of_productMixing E mixing)


end QAlgorithms.Papers.Independent.Intakenext100.P54

end

noncomputable section
open QAlgorithms Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace FlagEntropy
private def f (x : ℝ) := x*Real.logb 2 x
private theorem cont : Continuous f := by unfold f; simpa [Real.logb,mul_div_assoc] using Real.continuous_mul_log.div_const (Real.log 2)

theorem isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (V : Matrix n m ℂ) (hV : Vᴴ*V=1) (A : Matrix m m ℂ) (hA : A.IsHermitian) :
    vnEntropy (V*A*Vᴴ)=vnEntropy A := by
  let φ : Matrix m m ℂ →⋆ₙₐ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => V*X*Vᴴ
      map_zero' := by simp
      map_add' := by intro X Y; simp [Matrix.mul_add,Matrix.add_mul]
      map_mul' := by intro X Y; simp only [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]
      map_smul' := by intro c X; simp [Matrix.mul_smul,Matrix.smul_mul]
      map_star' := by intro X; simp [Matrix.star_eq_conjTranspose,Matrix.mul_assoc] }
  have hc : Continuous φ := by change Continuous (fun X : Matrix m m ℂ => V*X*Vᴴ); fun_prop
  have hφ : φ (cfcₙ f A)=cfcₙ f (φ A) := φ.map_cfcₙ f A cont.continuousOn (by simp [f])
    hc hA (show (V*A*Vᴴ).IsHermitian by simp [Matrix.IsHermitian,Matrix.mul_assoc,hA.eq])
  rw [cfcₙ_eq_cfc (hf:=cont.continuousOn) (hf0:=by simp [f]),cfcₙ_eq_cfc (hf:=cont.continuousOn) (hf0:=by simp [f])] at hφ
  change V*cfc f A*Vᴴ=cfc f (V*A*Vᴴ) at hφ
  change -(cfc f (V*A*Vᴴ)).trace.re=-(cfc f A).trace.re
  rw [← hφ,trace_mul_cycle,hV,Matrix.one_mul]

theorem scale {O : Type} [Fintype O] [DecidableEq O] (A : Matrix O O ℂ)
    (hA : A.IsHermitian) (t : ℝ) : vnEntropy ((t:ℂ) • A) =
    t*vnEntropy A - t*Real.logb 2 t*A.trace.re := by
  by_cases h : t=0
  · simp [h,vnEntropy]
  have eq (x : ℝ) : f (t*x)=t*f x+(t*Real.logb 2 t)*x := by
    by_cases hz : x=0
    · simp [hz,f]
    · simp only [f,Real.logb,Real.log_mul h hz]; ring
  have val : cfc f (t • A)=t • cfc f A+(t*Real.logb 2 t) • A := by
    rw [← cfc_comp_smul (R:=ℝ) (p:=IsSelfAdjoint) t f A cont.continuousOn hA.isSelfAdjoint]
    change cfc (fun x : ℝ => f (t*x)) A = _
    simp_rw [eq]
    rw [cfc_add (p:=IsSelfAdjoint) A (fun x : ℝ => t*f x) (fun x : ℝ => (t*Real.logb 2 t)*x) (continuous_const.mul cont).continuousOn (continuous_const.mul continuous_id).continuousOn, cfc_const_mul_id (p:=IsSelfAdjoint) _ A hA.isSelfAdjoint,cfc_const_mul t f A cont.continuousOn]
  change -(cfc f (t • A)).trace.re=t*(-(cfc f A).trace.re)-_
  rw [val,trace_add,trace_smul,trace_smul,Complex.add_re,Complex.smul_re,Complex.smul_re]
  simp only [smul_eq_mul]; ring

end FlagEntropy

open QAlgorithms Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace FlagEntropy
private def term (z : ℂ) : ℝ := -(z.re * Real.logb 2 z.re)
private theorem rootsEntropy {O : Type} [Fintype O] [DecidableEq O] (A : Matrix O O ℂ)
    (h : A.IsHermitian) : vnEntropy A = (A.charpoly.roots.map term).sum := by
  rw [h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  unfold vnEntropy
  rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,trace_mul_cycle]
  simp [term,Function.comp_def,Matrix.trace_diagonal,Complex.re_sum,← Finset.sum_neg_distrib,
    Unitary.star_mul_self_of_mem]
theorem blocks {ι O : Type} [Fintype ι] [Fintype O] [DecidableEq ι] [DecidableEq O]
    (A : ι → Matrix O O ℂ) (hA : ∀ i,(A i).IsHermitian) :
    vnEntropy (blockDiagonal A)=∑ i,vnEntropy (A i) := by
  have hh : (blockDiagonal A).IsHermitian := by
    change (blockDiagonal A)ᴴ = _
    simp [blockDiagonal_conjTranspose,fun i => (hA i).eq]
  have cm : (blockDiagonal A).charmatrix = blockDiagonal (fun i => (A i).charmatrix) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases hij : i=j
    · subst j; simp [charmatrix_apply,blockDiagonal_apply,diagonal_apply]
    · simp [charmatrix_apply,blockDiagonal_apply,diagonal_apply,hij]
  have cp : (blockDiagonal A).charpoly = ∏ i,(A i).charpoly := by
    unfold charpoly; rw [cm,det_blockDiagonal]
  rw [rootsEntropy _ hh,cp,Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => (A i).charpoly_monic.ne_zero))]
  simp_rw [rootsEntropy _ (hA _)]
  simp [Multiset.map_bind,Multiset.sum_bind]
end FlagEntropy
namespace FlagEntropy
theorem pureTensor {T H : Type} [Fintype T] [Fintype H] [DecidableEq T] [DecidableEq H]
    (A : Matrix T T ℂ) (hA : A.IsHermitian) (v : EuclideanSpace ℂ H)
    (hv : (pureDensity v).trace=1) :
    vnEntropy (fun x y : T × H => A x.1 y.1 * pureDensity v x.2 y.2 : Matrix _ _ ℂ) =
    vnEntropy A := by
  let V : Matrix (T × H) T ℂ := fun x t => if t=x.1 then v x.2 else 0
  have hsum : ∑ j,star (v j)*v j=1 := by
    simpa [Matrix.trace,Matrix.diag,pureDensity,mul_comm,Complex.star_def] using hv
  have iso : Vᴴ*V=1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases hij : i=j
    · subst j
      simp [V,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
        apply_ite,ite_mul,mul_ite,Finset.sum_ite_irrel,hsum,Matrix.one_apply]
      exact hsum
    · simp [V,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
        apply_ite,ite_mul,mul_ite,Finset.sum_ite_irrel,hij,Ne.symm hij,Matrix.one_apply]
  have eq : V*A*Vᴴ = fun x y : T × H => A x.1 y.1 * pureDensity v x.2 y.2 := by
    ext ⟨t,x⟩ ⟨s,y⟩
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    simp [V,pureDensity,ite_mul,mul_ite,
      apply_ite,Complex.star_def,mul_comm,mul_left_comm,mul_assoc]
  rw [← eq]; exact isometry V iso A hA
theorem weightedBlocks {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (r : I → ℝ) (A : I → Matrix O O ℂ) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=1) :
    vnEntropy (blockDiagonal fun i => (r i:ℂ) • A i) =
    ∑ i, (r i * vnEntropy (A i) - r i*Real.logb 2 (r i)) := by
  rw [blocks]
  · apply Finset.sum_congr rfl; intro i _
    rw [scale _ (ha i),ht]; simp
  · intro i
    change IsHermitian (r i • A i)
    exact IsSelfAdjoint.smul (show IsSelfAdjoint (r i) by simp [IsSelfAdjoint]) (ha i).isSelfAdjoint
end FlagEntropy

namespace FlagEntropy
open scoped Kronecker
variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
def cq (r : I → ℝ) (A : I → Matrix O O ℂ) : Matrix (I × O) (I × O) ℂ :=
  (blockDiagonal fun i => (r i:ℂ) • A i).submatrix Prod.swap Prod.swap
theorem entropy_reindex {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (A : Matrix Y Y ℂ) (ha : A.IsHermitian) :
    vnEntropy (A.submatrix e e) = vnEntropy A := by
  rw [rootsEntropy _ (ha.submatrix e),rootsEntropy _ ha]
  rw [show (A.submatrix e e).charpoly=A.charpoly from charpoly_reindex e.symm A]
theorem cq_entropy (r : I → ℝ) (A : I → Matrix O O ℂ) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=1) :
    vnEntropy (cq r A) = ∑ i,(r i*vnEntropy (A i)-r i*Real.logb 2 (r i)) := by
  have hh (i : I) : ((r i:ℂ) • A i).IsHermitian :=
    IsSelfAdjoint.smul (show IsSelfAdjoint (r i) by simp [IsSelfAdjoint]) (ha i).isSelfAdjoint
  refine (entropy_reindex (Equiv.prodComm I O) _ ?_).trans (weightedBlocks r A ha ht)
  simp [Matrix.IsHermitian,blockDiagonal_conjTranspose,fun i => (ha i).eq]
theorem cq_density (r : I → ℝ) (hr : ∀ i,0≤r i) (rt : ∑ i,r i=1)
    (A : I → Matrix O O ℂ) (ha : ∀ i,IsDensityMatrix (A i)) : IsDensityMatrix (cq r A) := by
  let D := fun i => (r i:ℂ) • A i
  have ps (i : I) : (D i).PosSemidef := (ha i).1.smul (show 0≤(r i:ℂ) by exact_mod_cast hr i)
  choose V hv using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ps i).nonneg
  have rep : D=fun i => (V i)ᴴ*V i := funext hv
  have bp : (blockDiagonal D).PosSemidef := by
    rw [rep,blockDiagonal_mul,← blockDiagonal_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨bp.submatrix _,?_⟩
  have same : (cq r A).trace=(blockDiagonal D).trace :=
    (Equiv.prodComm I O).sum_comp (fun u => blockDiagonal D u u)
  rw [same,trace_blockDiagonal]
  simp [D,trace_smul,fun i => (ha i).2,← Complex.ofReal_sum,rt]
end FlagEntropy
open Matrix
namespace FlagEntropy
attribute [local instance] Classical.propDecidable Classical.decEq
-- This is the expression implementing P20.redistributionMarginal.
def marginal {X K F : Type*} [Fintype X] (rho : Matrix X X ℂ)
    (keep : X → K) (forget : X → F) : Matrix K K ℂ :=
  fun a b => ∑ x, ∑ y,
    if keep x = a ∧ keep y = b ∧ forget x = forget y then rho x y else 0
theorem marginal_fiber {X K F : Type*} [Fintype X] [Fintype K] [Fintype F]
    (e : X ≃ K × F) (rho : Matrix X X ℂ) (a b : K) :
    marginal rho (fun x => (e x).1) (fun x => (e x).2) a b =
    ∑ t, rho (e.symm (a,t)) (e.symm (b,t)) := by
  unfold marginal
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp (fun y => ite _ (rho _ y) 0)]
  simp [Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel, eq_comm]
variable {I T H : Type} [Fintype I] [Fintype T] [Fintype H]
def flagged (r : I → ℝ) (B : I → Matrix T T ℂ) (P : I → Matrix H H ℂ) :
    Matrix (I × (T × H)) (I × (T × H)) ℂ := fun x y =>
  if x.1=y.1 then (r x.1:ℂ)*B x.1 x.2.1 y.2.1*P x.1 x.2.2 y.2.2 else 0
theorem dropFlag (r : I → ℝ) (B : I → Matrix T T ℂ) (P : I → Matrix H H ℂ) :
    marginal (flagged r B P) Prod.snd Prod.fst =
    fun x y => ∑ i,(r i:ℂ)*B i x.1 y.1*P i x.2 y.2 := by
  ext x y
  simpa [flagged] using marginal_fiber (Equiv.prodComm I (T × H)) (flagged r B P) x y
private def swapTail : I × (T × H) ≃ (I × H) × T :=
  (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm T H)).trans (Equiv.prodAssoc I H T).symm
theorem dropTail (r : I → ℝ) (B : I → Matrix T T ℂ) (P : I → Matrix H H ℂ)
    (h : ∀ i,(B i).trace=1) :
    marginal (flagged r B P) (fun x => (x.1,x.2.2)) (fun x => x.2.1) =
    fun x y => if x.1=y.1 then (r x.1:ℂ)*P x.1 x.2 y.2 else 0 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  refine (marginal_fiber swapTail (flagged r B P) (i,x) (j,y)).trans ?_
  by_cases hij : i=j
  · subst j
    change (∑ t, (if i=i then (r i:ℂ)*B i t t*P i x y else 0)) = _
    have ht : ∑ t,B i t t=1 := h i
    simp [← Finset.sum_mul,← Finset.mul_sum,ht]
  · simp [swapTail,flagged,hij]
private def headFirst : I × (T × H) ≃ H × (I × T) :=
  (Equiv.prodAssoc I T H).symm.trans (Equiv.prodComm (I × T) H)
theorem headOnly (r : I → ℝ) (B : I → Matrix T T ℂ) (P : I → Matrix H H ℂ)
    (h : ∀ i,(B i).trace=1) :
    marginal (flagged r B P) (fun x => x.2.2) (fun x => (x.1,x.2.1)) =
    fun x y => ∑ i,(r i:ℂ)*P i x y := by
  ext x y
  refine (marginal_fiber headFirst (flagged r B P) x y).trans ?_
  change (∑ u : I × T, (if u.1=u.1 then (r u.1:ℂ)*B u.1 u.2 u.2*P u.1 x y else 0)) = _
  have ht (i : I) : ∑ t,B i t t=1 := h i
  simp [Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum,ht]
end FlagEntropy
namespace FlagEntropy
open scoped Kronecker
theorem mixing_of_ssa {I T H : Type} [Fintype I] [Fintype T] [Fintype H]
    [DecidableEq I] [DecidableEq T] [DecidableEq H]
    (r : I → ℝ) (hr : ∀ i,0 ≤ r i) (rt : ∑ i,r i=1)
    (B : I → Matrix T T ℂ) (hb : ∀ i,IsDensityMatrix (B i))
    (v : I → EuclideanSpace ℂ H) (ht : ∀ i,(pureDensity (v i)).trace=1)
    (hz : ∀ i,vnEntropy (pureDensity (v i))=0)
    (ssa : ∀ ρ : Matrix (I × (T × H)) (I × (T × H)) ℂ, IsDensityMatrix ρ →
      0 ≤ vnEntropy (marginal ρ (fun p => (p.1,p.2.2)) (fun p => p.2.1)) +
          vnEntropy (marginal ρ Prod.snd Prod.fst) -
          vnEntropy (marginal ρ (fun p => p.2.2) (fun p => (p.1,p.2.1))) - vnEntropy ρ) :
    vnEntropy (∑ i,(r i:ℂ) • pureDensity (v i)) + ∑ i,r i*vnEntropy (B i) ≤
    vnEntropy (∑ i,(r i:ℂ) • (B i ⊗ₖ pureDensity (v i))) := by
  let P := fun i => pureDensity (v i)
  let D := fun i => B i ⊗ₖ P i
  have pp (i : I) : (P i).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have dd (i : I) : IsDensityMatrix (D i) :=
    ⟨(hb i).1.kronecker (pp i),by simp [D,P,trace_kronecker,(hb i).2,ht]⟩
  have eqc : flagged r B P = cq r D := by
    ext x y; simp [flagged,cq,D,submatrix_apply,blockDiagonal_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.kroneckerMap_apply,mul_assoc]
  have hh := ssa (flagged r B P) (eqc ▸ cq_density r hr rt D dd)
  have first : (fun x y : I × H => @ite ℂ (x.1=y.1) (Classical.decEq I x.1 y.1) ((r x.1:ℂ)*P x.1 x.2 y.2) 0 : Matrix _ _ ℂ) = cq r P := by
    ext x y; by_cases he : x.1=y.1 <;> simp [cq,submatrix_apply,blockDiagonal_apply,Matrix.smul_apply,he]
  have second : (fun x y : T × H => ∑ i,(r i:ℂ)*B i x.1 y.1*P i x.2 y.2 : Matrix _ _ ℂ) =
      ∑ i,(r i:ℂ) • D i := by
    ext x y; simp [D,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,mul_assoc]
  have headEq : (fun x y => ∑ i,(r i:ℂ)*P i x y : Matrix _ _ ℂ) = ∑ i,(r i:ℂ) • P i := by
    ext x y; simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have dS (i : I) : vnEntropy (D i)=vnEntropy (B i) := pureTensor (B i) (hb i).1.1 (v i) (ht i)
  have m1 := (dropTail r B P (fun i => (hb i).2)).trans first
  have m2 := (dropFlag r B P).trans second
  have m3 := (headOnly r B P (fun i => (hb i).2)).trans headEq
  rw [m1,m2,m3,eqc,cq_entropy r P (fun i => (pp i).1) ht,
    cq_entropy r D (fun i => (dd i).1.1) (fun i => (dd i).2)] at hh
  simp only [dS,show ∀ i,vnEntropy (P i)=0 from hz,mul_zero,zero_sub,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib] at hh
  change vnEntropy (∑ i,(r i:ℂ) • P i) + ∑ i,r i*vnEntropy (B i) ≤ vnEntropy (∑ i,(r i:ℂ) • D i)
  linarith
end FlagEntropy
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakenext100.P54
open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)
open QAlgorithms.Papers.Independent.Gap48.P20 (subsystemEntropy)
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FlagEntropy
attribute [local instance] Classical.propDecidable Classical.decEq
private lemma entropy_dec {K : Type} [Fintype K] (a b : DecidableEq K) (M : Matrix K K ℂ) :
    @vnEntropy K _ a M = @vnEntropy K _ b M := by
  cases Subsingleton.elim a b
  rfl
private lemma subsystem_eq {X K F : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (M : Matrix X X ℂ) (k : X → K) (f : X → F) :
    subsystemEntropy M k f = vnEntropy (marginal M k f) :=
  entropy_dec _ _ _
def PlatformSSA : Prop := ∀ {C R B : Type}
    [Fintype C] [Fintype R] [Fintype B]
    [Nonempty C] [Nonempty R] [Nonempty B]
    (rho : Matrix (C × (R × B)) (C × (R × B)) ℂ)
    (_hrho : IsDensityMatrix rho),
    0 ≤ subsystemEntropy rho (fun p => (p.1, p.2.2)) (fun p => p.2.1) +
      subsystemEntropy rho (fun p => p.2) (fun p => p.1) -
      subsystemEntropy rho (fun p => p.2.2) (fun p => (p.1, p.2.1)) -
      vnEntropy rho
theorem productMixing_of_platformSSA {d : ℕ} (hd : 0<d) (E : PureEnsemble (Fin d))
    (ssa : PlatformSSA) : PosteriorChain.productMixing E := by
  classical
  intro n r hr rt B bp bt
  letI : NeZero d := ⟨hd.ne'⟩
  have hi : Nonempty (Fin E.count) := by
    by_contra! empty
    have := E.total
    simp at this
  letI := hi
  let P := fun i => pureDensity (E.vector i)
  have pt (i : Fin E.count) : (P i).trace=1 := by
    have h : ‖E.vector i‖^2=1 := by rw [show ‖E.vector i‖=1 from E.normalized i,one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simp [P,pureDensity,Matrix.trace,Matrix.diag,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  have pz (i : Fin E.count) : vnEntropy (P i)=0 :=
    HighRate.entropy_idem (HighRate.idem (⟨_,E.normalized i⟩ : RSPVector (Fin d)))
  have mix := mixing_of_ssa r hr rt B (fun i => ⟨bp i,bt i⟩) E.vector pt pz
    (fun ρ hρ => by
      have hh := ssa ρ hρ
      exact le_trans hh (le_of_eq (by
        congr 1
        · congr 1
          · congr 1 <;> exact subsystem_eq _ _ _
          · exact subsystem_eq _ _ _
        · exact entropy_dec _ _ _)))
  let e := (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)).symm.trans
    (Equiv.prodComm (Fin d) (Fin n → Fin d))
  let A := ∑ i,(r i:ℂ) • (B i ⊗ₖ P i)
  have ps : A.PosSemidef := posSemidef_sum _ (fun i _ =>
    ((bp i).kronecker (show (P i).PosSemidef from Matrix.posSemidef_vecMulVec_self_star _)).smul
      (show 0≤(r i:ℂ) by exact_mod_cast hr i))
  refine mix.trans_eq ((entropy_reindex e A ps.1).symm.trans ?_)
  let Z (i : Fin E.count) : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ :=
    fun u v => P i (u 0) (v 0)*B i (Fin.tail u) (Fin.tail v)
  apply congrArg vnEntropy
  change A.submatrix e e = ∑ i,(r i:ℂ) • Z i
  ext x y
  simp [A,e,P,Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Z,mul_comm]
  apply Finset.sum_congr rfl; intro i _; rfl
end FlagEntropy
end
noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- Theorem 11, PDF pp.6–7. The operational curve equals the minimum over equation (5),
including the attainment assertion at feasible rates. Repeated targets are allowed. -/
theorem pure_ensemble_tradeoff_of_platformSSA {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d))
    (R : ℝ) (hR : 0 ≤ R) (ssa : FlagEntropy.PlatformSSA) :
    pureOperational E R = rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ∧
    rspMinimumAttained E.weight (fun i => pureDensity (E.vector i)) R ∧
    (pureOperational E R ≠ ⊤ → RSPPureAchievable E R (pureOperational E R).toReal) := by
  exact pure_ensemble_tradeoff_of_product_mixing hd E R hR (FlagEntropy.productMixing_of_platformSSA hd E ssa)


end QAlgorithms.Papers.Independent.Intakenext100.P54

end

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder NNReal ENNReal

open MeasureTheory ProbabilityTheory

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54

open QAlgorithms.Papers.Independent.Information100.P03 (PureEnsemble)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Dependency50.P07 (wordProb)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P38 (tensorSuperop)

/-- Theorem 11, PDF pp.6–7. The operational curve equals the minimum over equation (5),
including the attainment assertion at feasible rates. Repeated targets are allowed. -/
theorem solution {d : ℕ} (hd : 0 < d) (E : PureEnsemble (Fin d))
    (R : ℝ) (hR : 0 ≤ R) :
    pureOperational E R = rspSingleLetter E.weight (fun i => pureDensity (E.vector i)) R ∧
    rspMinimumAttained E.weight (fun i => pureDensity (E.vector i)) R ∧
    (pureOperational E R ≠ ⊤ → RSPPureAchievable E R (pureOperational E R).toReal) := by
  exact pure_ensemble_tradeoff_of_platformSSA hd E R hR (fun ρ hρ => QAlgorithms.Papers.Independent.Gap48.P20.strongSubadditivity ρ hρ)



end
