-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.pi_approximately_oblivious
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:10.720607+00:00
-- url     : https://prove2.me/submissions/e1079034-6d5d-4983-a06d-5cda357c5d4c

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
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
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Star.Unitary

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

private theorem exact_protocol (D : ℕ) (hD : 0 < D)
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
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix
open scoped ComplexConjugate

namespace RemotePreparationPrivacy

private def liftBlock {D K : ℕ} (k : Fin K) (A : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin K × Fin D) (Fin D) ℂ := fun x i => if x.1 = k then A x.2 i else 0

private theorem normalizeBlock {D K : ℕ} (k : Fin K) (A : Matrix (Fin D) (Fin D) ℂ) :
    (liftBlock k A)ᴴ * liftBlock k A = Aᴴ * A := by
  ext i j
  simp [mul_apply, conjTranspose_apply, liftBlock, Fintype.sum_prod_type, apply_ite]

private theorem conjugateBlock {D K : ℕ} (k : Fin K) (A X : Matrix (Fin D) (Fin D) ℂ)
    (i j : Fin K × Fin D) :
    (liftBlock k A * X * (liftBlock k A)ᴴ) i j =
      if i.1 = k ∧ j.1 = k then (A * X * Aᴴ) i.2 j.2 else 0 := by
  by_cases hi : i.1 = k <;> by_cases hj : j.1 = k <;>
    simp [mul_apply, conjTranspose_apply, liftBlock, hi, hj]

/-- A uniformly labelled conjugation by the complex-conjugate unitaries is CPTP. -/
theorem piSimulator_isChannel {D K : ℕ} (hK : 0 < K)
    (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) : IsChannel (piSimulator U) := by
  classical
  let s : ℝ := (Real.sqrt K)⁻¹
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hs : (s:ℂ)*(s:ℂ) = (K:ℂ)⁻¹ := by
    have hr : s*s = (K:ℝ)⁻¹ := by
      dsimp [s]; rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using congrArg Complex.ofReal hr
  let A (k : Fin K) := bar (U k).val
  have adj (k) : (A k)ᴴ = (U k).valᵀ := by
    ext i j
    simp [A, bar, conjTranspose_apply]
  have iso (k) : (A k)ᴴ * A k = 1 := by
    have hu : (U k).valᴴ * (U k).val = 1 := (U k).property.1
    rw [adj, show A k = (U k).valᴴᵀ by rfl, ← transpose_mul, hu, transpose_one]
  let E (k : Fin K) := (s:ℂ) • liftBlock k (A k)
  refine ⟨K, E, ?_, ?_⟩
  · unfold IsKrausFamily
    simp only [E, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hs, normalizeBlock, iso, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hk, one_smul]
  · intro X
    ext i j
    simp only [krausApply, E, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Matrix.sum_apply, Matrix.smul_apply,
      conjugateBlock, piSimulator, ← adj]
    by_cases h : i.1 = j.1
    · simp [h, A]
    · simp [h, show ∀ k, ¬ (i.1 = k ∧ j.1 = k) from fun k hh => h (hh.1.trans hh.2.symm)]

/-- The success part of the receiver's record equals the simulator applied to
the success-weighted target. The remainder is the same failure block at every label. -/
theorem piRecord_split {D K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) (eps : ℝ) (he : 0 < eps)
    (psi : RSPVector (Fin D)) :
    piRecord U eps psi =
      piSimulator U (((1 + (eps:ℂ))⁻¹) • pureDensity psi.val) +
      (Matrix.of fun x y : Fin K × Fin D => if x.1 = y.1 then
        (((K:ℂ)*(D:ℂ))⁻¹ • (piEffect U eps psi none).transpose) x.2 y.2 else 0) := by
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have he' : (1 + (eps:ℂ)) ≠ 0 := by exact_mod_cast (show (1:ℝ)+eps ≠ 0 by linarith)
  have hp : (bar (pureDensity psi.val)).transpose = pureDensity psi.val := by
    ext i j
    simp [bar, pureDensity, mul_comm]
  have hc : (D:ℂ)⁻¹ * (D/(K*(1+(eps:ℂ)))) = (K:ℂ)⁻¹ * (1+(eps:ℂ))⁻¹ := by field_simp
  ext i j
  by_cases hij : i.1 = j.1
  · simp only [piRecord, piSimulator, hij, if_true, Matrix.of_apply, piGood, transpose_smul, transpose_mul,
      hp, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc]
    congr 1
    rw [Matrix.mul_assoc]
    rfl
  · simp [piRecord, piSimulator, hij]


open scoped Kronecker ComplexOrder

/-- Replacing the failure flag by a uniform label preserves the trace of the
failure branch. It puts the maximally mixed classical label beside that branch. -/
theorem piRecord_failure_mass {D K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) (eps : ℝ) (he : 0 < eps)
    (psi : RSPVector (Fin D)) (hpovm : IsPOVM (piEffect U eps psi)) :
    ∃ F : Matrix (Fin K × Fin D) (Fin K × Fin D) ℂ, F.PosSemidef ∧
      F.trace = (piBranch U eps psi none).trace ∧
      piRecord U eps psi = piSimulator U (((1+(eps:ℂ))⁻¹) • pureDensity psi.val) + F := by
  let B := piBranch U eps psi none
  let I : Matrix (Fin K) (Fin K) ℂ := 1
  have hB : B.PosSemidef :=
    (Matrix.posSemidef_transpose_iff.mpr (hpovm.1 none)).smul
      (show (0:ℂ) ≤ (D:ℂ)⁻¹ by positivity)
  refine ⟨(K:ℂ)⁻¹ • (I ⊗ₖ B), (Matrix.PosSemidef.one.kronecker hB).smul (by positivity), ?_, ?_⟩
  · have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    simp [trace_smul, trace_kronecker, I, mul_assoc, ← mul_assoc, hk, B]
  · rw [piRecord_split hD hK U eps he psi]
    congr 1
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i=j <;> simp [hij, I, B, piBranch, Matrix.one_apply, kronecker_apply,
      Matrix.smul_apply, smul_eq_mul, mul_inv, mul_assoc] <;> ring


open scoped MatrixOrder
open Unitary
private theorem trace_aut {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

/-- For positive operators the trace distance of their difference is
bounded by the sum of their weights, without commutativity assumptions. -/
theorem traceNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceNorm (A-B) ≤ A.trace.re + B.trace.re := by
  classical
  let M := A-B
  have hm : M.IsHermitian := hA.1.sub hB.1
  let T := conjStarAlgAut ℂ _ (star hm.eigenvectorUnitary)
  have hpos (X : Matrix n n ℂ) (hx : X.PosSemidef) : (T X).PosSemidef :=
    hx.mul_mul_conjTranspose_same _
  have hn : traceNorm M = ∑ i, |hm.eigenvalues i| := by
    have hroot : cfc Real.sqrt (Mᴴ*M) = CFC.abs M := by
      rw [CFC.abs, CFC.sqrt_eq_real_sqrt (star M * M) (star_mul_self_nonneg M), cfcₙ_eq_cfc]
      rfl
    rw [traceNorm, hroot, CFC.abs_eq_cfc_norm _ hm, hm.cfc_eq, IsHermitian.cfc, trace_aut, trace_diagonal]
    simp
  have hd : T A - T B = diagonal (RCLike.ofReal ∘ hm.eigenvalues) := by
    rw [← map_sub]; exact hm.conjStarAlgAut_star_eigenvectorUnitary
  have hi (i : n) : |hm.eigenvalues i| ≤ (T A i i).re + (T B i i).re := by
    have he := congrArg (fun X : Matrix n n ℂ => (X i i).re) hd
    simp at he
    have ha := Complex.nonneg_iff.mp ((hpos A hA).diag_nonneg (i := i))
    have hb := Complex.nonneg_iff.mp ((hpos B hB).diag_nonneg (i := i))
    apply abs_le.mpr; constructor <;> linarith [ha.1,hb.1]
  change traceNorm M ≤ _
  rw [hn]
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← trace_aut (star hm.eigenvectorUnitary) A,
      ← trace_aut (star hm.eigenvectorUnitary) B]
  simp [Matrix.trace, T]


private def recover {D K : ℕ} (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ)
    (Y : Matrix (Fin K × Fin D) (Fin K × Fin D) ℂ) :=
  ∑ k, (U k).valᵀ * Y.submatrix (Prod.mk k) (Prod.mk k) * (U k).valᵀᴴ

private theorem recover_sim {D K : ℕ} (hK : 0 < K) (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) : recover U (piSimulator U X) = X := by
  have block (k : Fin K) : (piSimulator U X).submatrix (Prod.mk k) (Prod.mk k) =
      (K:ℂ)⁻¹ • (bar (U k).val * X * (U k).valᵀ) := by ext i j; simp [submatrix, piSimulator]
  have hh (k : Fin K) : (U k).valᵀ * bar (U k).val = 1 := by
    change (U k).valᵀ * (U k).valᴴᵀ = 1
    rw [← transpose_mul, show (U k).valᴴ * (U k).val = 1 from (U k).property.1, transpose_one]
  have hh' (k : Fin K) : (U k).valᵀ * (U k).valᵀᴴ = 1 := hh k
  have heq (k : Fin K) : (U k).valᵀ * (bar (U k).val * X * (U k).valᵀ) * (U k).valᵀᴴ = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, one_mul, Matrix.mul_assoc, hh', mul_one]
  simp only [recover, block, Matrix.mul_smul, Matrix.smul_mul, heq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hK.ne'), one_smul]

private theorem recover_trace {D K : ℕ} (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ)
    (Y : Matrix (Fin K × Fin D) (Fin K × Fin D) ℂ) : (recover U Y).trace = Y.trace := by
  have hh (k : Fin K) : (U k).valᵀᴴ * (U k).valᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      show (U k).val * (U k).valᴴ = 1 from (U k).property.2, transpose_one]
  have cyc (k : Fin K) : ((U k).valᵀ * Y.submatrix (Prod.mk k) (Prod.mk k) * (U k).valᵀᴴ).trace =
      (Y.submatrix (Prod.mk k) (Prod.mk k)).trace := by rw [trace_mul_cycle, hh, one_mul]
  simp only [recover, trace_sum, cyc]
  simp [Matrix.trace, Fintype.sum_prod_type, Matrix.diag, submatrix]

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


/-- The failure weight bounds both distances, including simulation from the actual output. -/
theorem pi_privacy_bounds {D K : ℕ} (hD : 0 < D) (hK : 0 < K)
    (U : Fin K → Matrix.unitaryGroup (Fin D) ℂ) (eps : ℝ) (he : 0 < eps)
    (psi : RSPVector (Fin D)) (hpovm : IsPOVM (piEffect U eps psi))
    (hf : (piBranch U eps psi none).trace.re = eps/(1+eps)) :
    traceNorm (pureDensity psi.val - piApproxOutput U eps psi) / 2 ≤ eps/(1+eps) ∧
    traceNorm (piRecord U eps psi - piSimulator U (piApproxOutput U eps psi)) / 2 ≤ eps/(1+eps) := by
  let P := pureDensity psi.val
  let S := ((1+(eps:ℂ))⁻¹) • P
  let w := eps/(1+eps)
  have hp : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (psi.val : Fin D → ℂ)
  have ht : P.trace = 1 := by
    calc
      _ = inner ℂ psi.val psi.val := by rw [PiLp.inner_apply]; rfl
      _ = (‖psi.val‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
      _ = 1 := by rw [psi.property]; norm_num
  obtain ⟨F,hF,htF,hrec⟩ := piRecord_failure_mass hD hK U eps he psi hpovm
  change piRecord U eps psi = piSimulator U S + F at hrec
  have hmass : F.trace.re = w := by rw [htF]; exact hf
  let G := recover U F
  have hG : G.PosSemidef := posSemidef_sum _ (fun k _ => (hF.submatrix (Prod.mk k)).mul_mul_conjTranspose_same _)
  have htG : G.trace.re = w := by dsimp only [G]; rw [recover_trace, hmass]
  have hout : piApproxOutput U eps psi = S + G := by
    change recover U (piRecord U eps psi) = _
    rw [hrec]
    calc
      _ = recover U (piSimulator U S) + G := by
        simp only [G, recover, submatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      _ = _ := by rw [recover_sim hK]
  have hchan := piSimulator_isChannel hK U
  have hsim := channel_facts hchan G S
  have hw : (0:ℝ) ≤ w := by dsimp [w]; positivity
  have hrest : ((w:ℂ) • P).PosSemidef := hp.smul (show (0:ℂ) ≤ w by exact_mod_cast hw)
  have hweight : (w:ℂ) + (1+(eps:ℂ))⁻¹ = 1 := by
    have hne : (1+(eps:ℂ)) ≠ 0 := by exact_mod_cast (show (1:ℝ)+eps ≠ 0 by linarith)
    dsimp [w]; push_cast; field_simp; ring
  have hsum : (w:ℂ) • P + S = P := by dsimp only [S]; rw [← add_smul, hweight, one_smul]
  constructor
  · change traceNorm (P - _) / 2 ≤ w
    have eq : P - piApproxOutput U eps psi = (w:ℂ) • P - G := by
      calc
        _ = ((w:ℂ) • P + S) - (S + G) := congrArg₂ _ hsum.symm hout
        _ = _ := by abel
    rw [eq]
    have hh := traceNorm_sub_le hrest hG
    rw [trace_smul, ht, smul_eq_mul, mul_one, Complex.ofReal_re, htG] at hh
    linarith
  · have eq : piRecord U eps psi - piSimulator U (piApproxOutput U eps psi) = F - piSimulator U G := by
      rw [hout, add_comm S G, hsim.1, hrec]; abel
    rw [eq]
    have hh := traceNorm_sub_le hF (hsim.2.2 hG)
    rw [hmass, hsim.2.1, htG] at hh
    linarith

end RemotePreparationPrivacy

end

theorem solution (D : ℕ) (hD : 0 < D)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ randomisingBound D eps ∧
      ∃ U : Fin K → Matrix.unitaryGroup (Fin D) ℂ,
        Randomising U eps ∧ IsChannel (piSimulator U) ∧ ∀ psi : RSPVector (Fin D),
          traceNorm (pureDensity psi.val - piApproxOutput U eps psi) / 2 ≤ eps ∧
          traceNorm (piRecord U eps psi - piSimulator U (piApproxOutput U eps psi)) / 2 ≤ eps := by
  obtain ⟨K,hK,hbudget,_,U,hU,hpi⟩ := exact_protocol D hD eps heps hepsOne
  refine ⟨K,hK,hbudget,U,hU,RemotePreparationPrivacy.piSimulator_isChannel hK U,?_⟩
  intro psi
  obtain ⟨hpovm,_,hf,hsmall⟩ := hpi psi
  obtain ⟨hout,hrecord⟩ := RemotePreparationPrivacy.pi_privacy_bounds hD hK U eps heps psi hpovm hf
  exact ⟨hout.trans hsmall, hrecord.trans hsmall⟩
