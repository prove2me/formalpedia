-- Prove2me | Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
-- name    : SLT_LeastSquares_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:28:17.82473+00:00
-- url     : https://prove2.me/theorems/5bbdc272-336d-58bf-adf2-0fe8d2d82a9d
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
namespace LeastSquares
variable {X : Type*}
def IsStarShaped (H : Set (X → ℝ)) : Prop :=
  (0 : X → ℝ) ∈ H ∧ ∀ h ∈ H, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (α • h) ∈ H
noncomputable def empiricalNorm (n : ℕ) (f : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ k : Fin n, f k ^ 2)
lemma empiricalNorm_zero (n : ℕ) : empiricalNorm n (0 : Fin n → ℝ) = 0 := by
  unfold empiricalNorm
  simp
lemma empiricalNorm_neg (n : ℕ) (f : Fin n → ℝ) : empiricalNorm n (-f) = empiricalNorm n f := by
  unfold empiricalNorm
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply, neg_sq]
def EmpiricalSpace (n : ℕ) := Fin n → ℝ
namespace EmpiricalSpace
instance (n : ℕ) : Inhabited (EmpiricalSpace n) := ⟨fun _ => 0⟩
instance (n : ℕ) : Zero (EmpiricalSpace n) := ⟨fun _ => 0⟩
instance (n : ℕ) : Add (EmpiricalSpace n) := ⟨fun a b i => a i + b i⟩
instance (n : ℕ) : Sub (EmpiricalSpace n) := ⟨fun a b i => a i - b i⟩
instance (n : ℕ) : Neg (EmpiricalSpace n) := ⟨fun a i => -a i⟩
noncomputable instance instDist (n : ℕ) : Dist (EmpiricalSpace n) where
  dist a b := empiricalNorm n (a - b)
noncomputable instance instEDist (n : ℕ) : EDist (EmpiricalSpace n) where
  edist a b := ENNReal.ofReal (dist a b)
lemma dist_self (n : ℕ) (a : EmpiricalSpace n) : dist a a = 0 := by
  show empiricalNorm n (a - a) = 0
  have h : (a - a : EmpiricalSpace n) = 0 := by
    funext i
    show a i - a i = (0 : Fin n → ℝ) i
    simp
  rw [h]
  exact empiricalNorm_zero n
lemma dist_comm (n : ℕ) (a b : EmpiricalSpace n) : dist a b = dist b a := by
  show empiricalNorm n (a - b) = empiricalNorm n (b - a)
  have h : (a - b : EmpiricalSpace n) = -(b - a) := by
    funext i
    show a i - b i = -(b i - a i)
    ring
  rw [h]
  exact empiricalNorm_neg n _
lemma dist_triangle (n : ℕ) (a b c : EmpiricalSpace n) :
    dist a c ≤ dist a b + dist b c := by
  show empiricalNorm n (a - c) ≤ empiricalNorm n (a - b) + empiricalNorm n (b - c)
  unfold empiricalNorm
  -- Expand subtraction in EmpiricalSpace
  have eq_ac : ∀ k, (a - c : EmpiricalSpace n) k = a k - c k := fun k => rfl
  have eq_ab : ∀ k, (a - b : EmpiricalSpace n) k = a k - b k := fun k => rfl
  have eq_bc : ∀ k, (b - c : EmpiricalSpace n) k = b k - c k := fun k => rfl
  simp_rw [eq_ac, eq_ab, eq_bc]
  by_cases hn : n = 0
  · simp [hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_inv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hn_pos)
  -- Factor out √(n⁻¹) and use EuclideanSpace norm
  have h_factor : ∀ f : Fin n → ℝ, Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (f i)^2) =
      Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (∑ i, (f i)^2) := fun f => by
    rw [Real.sqrt_mul hn_inv_nonneg]
  rw [h_factor (fun i => a i - c i), h_factor (fun i => a i - b i),
      h_factor (fun i => b i - c i), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  -- Convert to EuclideanSpace norms using the equivalence
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let a' : EuclideanSpace ℝ (Fin n) := e.symm a
  let b' : EuclideanSpace ℝ (Fin n) := e.symm b
  let c' : EuclideanSpace ℝ (Fin n) := e.symm c
  -- The equivalence preserves function values
  have h_a' : ∀ i, a' i = a i := fun i => rfl
  have h_b' : ∀ i, b' i = b i := fun i => rfl
  have h_c' : ∀ i, c' i = c i := fun i => rfl
  have h_norm : ∀ (x y : EuclideanSpace ℝ (Fin n)),
      Real.sqrt (∑ i, (x i - y i)^2) = ‖x - y‖ := fun x y => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  -- Rewrite using the equalities
  simp only [← h_a', ← h_b', ← h_c']
  rw [h_norm a' c', h_norm a' b', h_norm b' c']
  -- a - c = (a - b) + (b - c), then use norm_add_le
  have h_eq : a' - c' = (a' - b') + (b' - c') := (sub_add_sub_cancel a' b' c').symm
  rw [h_eq]
  exact norm_add_le (a' - b') (b' - c')
lemma edist_dist (n : ℕ) (a b : EmpiricalSpace n) :
    edist a b = ENNReal.ofReal (dist a b) := rfl
noncomputable instance instPseudoMetricSpace (n : ℕ) : PseudoMetricSpace (EmpiricalSpace n) where
  dist_self := dist_self n
  dist_comm := dist_comm n
  dist_triangle := dist_triangle n
  edist_dist := edist_dist n
def toFun (n : ℕ) (v : EmpiricalSpace n) : Fin n → ℝ := v
def ofFun (n : ℕ) (v : Fin n → ℝ) : EmpiricalSpace n := v
end EmpiricalSpace
def empiricalMetricImage {X : Type*} (n : ℕ) (x : Fin n → X) (g : X → ℝ) : EmpiricalSpace n :=
  fun i => g (x i)
def localizedBall {n : ℕ} (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) : Set (X → ℝ) :=
  {h ∈ H | empiricalNorm n (fun i => h (x i)) ≤ δ}
noncomputable def LocalGaussianComplexity (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X) : ℝ :=
  ∫ w, ⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ∂(stdGaussianPi n)
def satisfiesCriticalInequality (n : ℕ) (σ δ : ℝ) (H : Set (X → ℝ)) (x : Fin n → X) : Prop :=
  LocalGaussianComplexity n H δ x / δ ≤ δ / (2 * σ)
def shiftedClass (F : Set (X → ℝ)) (f_star : X → ℝ) : Set (X → ℝ) :=
  {h | ∃ f ∈ F, h = f - f_star}
def isLeastSquaresEstimator {n : ℕ} (y : Fin n → ℝ) (F : Set (X → ℝ)) (x : Fin n → X)
    (f_hat : X → ℝ) : Prop :=
  f_hat ∈ F ∧ ∀ f ∈ F, ∑ i, (y i - f_hat (x i))^2 ≤ ∑ i, (y i - f (x i))^2
structure RegressionModel (n : ℕ) (X : Type*) where
  /-- Design points -/
  x : Fin n → X
  /-- True regression function -/
  f_star : X → ℝ
  /-- Noise scale -/
  σ : ℝ
  /-- σ is positive -/
  hσ_pos : 0 < σ
  /-- Noise distribution (default: n i.i.d. standard Gaussians) -/
  noiseDistribution : Measure (Fin n → ℝ) := stdGaussianPi n
variable {n : ℕ}
def RegressionModel.response (M : RegressionModel n X) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => M.f_star (M.x i) + M.σ * w i
end LeastSquares


