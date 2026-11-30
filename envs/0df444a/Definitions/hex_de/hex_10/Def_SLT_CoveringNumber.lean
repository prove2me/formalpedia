-- Prove2me | Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
-- name    : SLT_CoveringNumber
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:49:02.836327+00:00
-- url     : https://prove2.me/theorems/de104cfc-8f74-5951-89cb-65d85635d6d9
-- title:
--   Covering Number
-- statement:
--   Definitions and structural lemmas for Covering Number, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped BigOperators
open Classical
def IsENet {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ) (s : Set A) : Prop :=
  s ⊆ ⋃ x ∈ t, closedBall x eps
def coveringNumber {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) : WithTop Nat :=
  sInf {n : WithTop Nat | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop Nat) = n}
def IsPacking {A : Type*} [PseudoMetricSpace A] (t : Finset A) (eps : ℝ) (s : Set A) : Prop :=
  (↑t ⊆ s) ∧ (t : Set A).Pairwise (fun x y => eps < dist x y)
def packingNumber {A : Type*} [PseudoMetricSpace A] (eps : ℝ) (s : Set A) : WithTop Nat :=
  sSup {n : WithTop Nat | ∃ t : Finset A, IsPacking t eps s ∧ (t.card : WithTop Nat) = n}
lemma coveringNumber_le_card {A : Type*} [PseudoMetricSpace A] {t : Finset A} {eps : ℝ} {s : Set A}
    (h : IsENet t eps s) : coveringNumber eps s ≤ (t.card : WithTop Nat) := by
  unfold coveringNumber
  have : (t.card : WithTop Nat) ∈
      {n : WithTop Nat | ∃ t : Finset A, IsENet t eps s ∧ (t.card : WithTop Nat) = n} :=
    ⟨t, h, rfl⟩
  simpa using (sInf_le this)
variable {A : Type*} [PseudoMetricSpace A]
lemma coveringNumber_lt_top_of_totallyBounded {eps : ℝ} {s : Set A}
    (heps : 0 < eps) (hs : TotallyBounded s) :
    coveringNumber eps s < ⊤ := by
  -- TotallyBounded gives us a finite cover by open balls
  obtain ⟨t, ht_sub, ht_finite, ht_cover⟩ := finite_approx_of_totallyBounded hs eps heps
  -- Convert to a Finset
  let t' : Finset A := ht_finite.toFinset
  -- The open ball cover implies a closed ball cover (with same radius)
  have hnet : IsENet t' eps s := by
    intro x hx
    have hx_cover := ht_cover hx
    rw [mem_iUnion₂] at hx_cover
    obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
    refine mem_iUnion₂.mpr ⟨y, ?_, mem_closedBall.mpr (le_of_lt (mem_ball.mp hy_ball))⟩
    exact ht_finite.mem_toFinset.mpr hy_mem
  calc coveringNumber eps s ≤ (t'.card : WithTop ℕ) := coveringNumber_le_card hnet
    _ < ⊤ := WithTop.coe_lt_top t'.card
end
section EuclideanBall
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
abbrev euclideanBall (R : ℝ) : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R
omit [Nonempty ι] in
/-- The Euclidean ball is totally bounded (since it's compact in finite dimensions). -/
lemma euclideanBall_totallyBounded (R : ℝ) : TotallyBounded (euclideanBall R : Set (EuclideanSpace ℝ ι)) :=
  (ProperSpace.isCompact_closedBall 0 R).totallyBounded
noncomputable def euclideanBallVolumeConst (d : ℕ) : ℝ :=
  Real.pi.sqrt ^ d / Real.Gamma (d / 2 + 1)
end EuclideanBall
section L1Ball
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
instance instMeasurableSpaceOptionFin (d : ℕ) : MeasurableSpace (Option (Fin d)) := ⊤
instance instMeasurableSingletonClassOptionFin (d : ℕ) : MeasurableSingletonClass (Option (Fin d)) :=
  ⟨fun _ => trivial⟩
def l1norm (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i, ‖x i‖
def l1Ball (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | l1norm x ≤ R}
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
noncomputable def vecθ (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Option (Fin d) → EuclideanSpace ℝ (Fin d)
  | none => 0
  | some j => EuclideanSpace.single j (R * sgn (θ j))
def sgnBool (b : Bool) : ℝ := if b then 1 else -1
noncomputable def vec (R : ℝ) : Option (Fin d × Bool) → EuclideanSpace ℝ (Fin d)
  | none => 0
  | some (j, b) => EuclideanSpace.single j (R * sgnBool b)
noncomputable def embed (θ : EuclideanSpace ℝ (Fin d)) : Option (Fin d) → Option (Fin d × Bool)
  | none => none
  | some j => some (j, decide (0 ≤ θ j))
noncomputable def avg (R : ℝ) (k : ℕ) (f : Fin k → Option (Fin d × Bool)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (k : ℝ)) • ∑ i, vec R (f i)
noncomputable def avgθ (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (k : ℕ) (f : Fin k → Option (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (k : ℝ)) • ∑ i, vecθ θ R (f i)
noncomputable def l1Net (R : ℝ) (k : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (Finset.univ.image (avg R k))
noncomputable def l1pmf (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hθ : l1norm θ ≤ R) :
    PMF (Option (Fin d)) := by
  classical
  refine PMF.ofFintype (fun o : Option (Fin d) => ?_) ?_
  · cases o with
    | none => exact ENNReal.ofReal (1 - l1norm θ / R)
    | some j => exact ENNReal.ofReal (‖θ j‖ / R)
  · -- sum to 1
    -- split option sum
    have hl1nonneg : 0 ≤ l1norm θ := Finset.sum_nonneg (fun i _ => norm_nonneg (θ i))
    have hR : 0 ≤ R := le_trans hl1nonneg hθ
    have hpos : 0 ≤ l1norm θ / R := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
        exact div_nonneg hl1nonneg (le_of_lt hRpos)
    have hle : l1norm θ / R ≤ 1 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
        exact (div_le_one hRpos).2 hθ
    have hnonneg : 0 ≤ 1 - l1norm θ / R := by linarith
    -- evaluate sum over Option using Fintype.sum_option
    rw [Fintype.sum_option]
    by_cases hR0 : R = 0
    · -- R = 0 case: l1norm θ = 0 so θ = 0
      have hl1zero : l1norm θ = 0 := by
        have : l1norm θ ≤ 0 := by simp only [hR0] at hθ; exact hθ
        linarith
      have hcoord_zero : ∀ j : Fin d, ‖θ j‖ = 0 := by
        intro j
        have hsum : ∑ i, ‖θ i‖ = 0 := hl1zero
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg _) |>.1 hsum j (by simp)
      simp only [hR0, div_zero, ENNReal.ofReal_zero, Finset.sum_const_zero, add_zero,
        sub_zero, ENNReal.ofReal_one]
    · -- R > 0 case
      have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
      -- Convert to real calculation
      have hsum_real : (1 - l1norm θ / R) + ∑ j, ‖θ j‖ / R = 1 := by
        have : ∑ j : Fin d, ‖θ j‖ / R = l1norm θ / R := by
          simp only [l1norm, Finset.sum_div]
        rw [this]
        ring
      -- Use ENNReal.ofReal properties
      have hcoord_le : ∀ j : Fin d, ‖θ j‖ / R ≤ 1 := fun j => by
        have hjle : ‖θ j‖ ≤ l1norm θ := by
          simp only [l1norm]
          exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        exact (div_le_one hRpos).2 (le_trans hjle hθ)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (norm_nonneg _) (le_of_lt hRpos))]
      rw [← ENNReal.ofReal_add hnonneg (Finset.sum_nonneg (fun j _ =>
        div_nonneg (norm_nonneg _) (le_of_lt hRpos)))]
      rw [hsum_real, ENNReal.ofReal_one]
noncomputable def largeCoords (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : Finset (Fin d) :=
  Finset.filter (fun j => τ < ‖θ j‖) Finset.univ
end L1Ball
section LipschitzImage
variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
end LipschitzImage


