-- Prove2me | Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability
-- name    : MOP_HeterogeneousStability
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:23:19.184099+00:00
-- url     : https://prove2.me/theorems/93eca741-b2cd-537b-9b5d-b2b70fceab3d
-- title:
--   Saturated firing-rate model with heterogeneous leak rates and global asymptotic stability on the activity region
-- statement:
--   This defines positive leak rates, the saturation function, the activity region, Lyapunov diagonal stability, the firing-rate vector field, and the source deformation family. Forward-time solutions and preservation of the region are made explicit, and global asymptotic stability on the region is defined by existence of solutions, Lyapunov stability, and convergence from every admissible initial state.
-- source:
--   William Retnaraj, Simone Betteti, Alexander Davydov, Francesco Bullo, and Jorge Cortés, Timescale Limits of Linear-Threshold Networks, arXiv:2604.16710v1, 17 April 2026, https://arxiv.org/html/2604.16710v1 . Sections II-A and III, Definition III.1 and Appendix A. The diagonal quadratic form is half of zᵀ(AᵀΛ+ΛA)z. The qualitative stability domain is X={x:0<=d_i*x_i<=1}, as in the paper and the related general firing-rate conjecture in Simone Betteti, William Retnaraj, Alexander Davydov, Jorge Cortés, and Francesco Bullo, Competition, stability, and functionality in excitatory-inhibitory neural circuits, arXiv:2512.05252v2, 3 June 2026, https://arxiv.org/html/2512.05252v2 . Section 3.2.2, Conjecture 1. Forward solutions use one-sided derivatives at t=0; the norm is the finite-coordinate maximum norm, equivalent to the Euclidean topology.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open scoped BigOperators Topology

namespace MindUploadOpen.HeterogeneousStability

abbrev State (n : ℕ) := Fin n → ℝ

def PositiveLeak {n : ℕ} (d : State n) : Prop := ∀ i, 0 < d i

def clipped (z : ℝ) : ℝ := max 0 (min z 1)

def rateBox {n : ℕ} (d : State n) : Set (State n) :=
  {x | ∀ i, 0 ≤ d i * x i ∧ d i * x i ≤ 1}

def driftMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : State n) :
    Matrix (Fin n) (Fin n) ℝ := W - Matrix.diagonal d

def DiagonallyStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ p : State n, (∀ i, 0 < p i) ∧
    ∀ z : State n, z ≠ 0 → (∑ i, p i * z i * (∑ j, A i j * z j)) < 0

def rateField {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (d u x : State n) : State n :=
  fun i => -d i * x i + clipped ((∑ j, W i j * x j) + u i)

def tauField {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (d u : State n) (τ : ℝ) (x : State n) : State n :=
  fun i => (-d i * x i +
    clipped (d i * x i + τ * ((∑ j, driftMatrix W d i j * x j) + u i))) / τ

def ForwardSolution {n : ℕ} (f : State n → State n)
    (x : ℝ → State n) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t

def ForwardInvariant {n : ℕ} (S : Set (State n)) (f : State n → State n) : Prop :=
  ∀ x : ℝ → State n, ForwardSolution f x → x 0 ∈ S →
    ∀ t : ℝ, 0 ≤ t → x t ∈ S

def GloballyAsymptoticallyStableOn {n : ℕ} (S : Set (State n))
    (f : State n → State n) (e : State n) : Prop :=
  e ∈ S ∧ f e = 0 ∧
    (∀ x₀ ∈ S, ∃ x : ℝ → State n, ForwardSolution f x ∧ x 0 = x₀) ∧
    ForwardInvariant S f ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ → State n, ForwardSolution f x → x 0 ∈ S →
        dist (x 0) e < δ → ∀ t : ℝ, 0 ≤ t → dist (x t) e < ε) ∧
    ∀ x : ℝ → State n, ForwardSolution f x → x 0 ∈ S →
      Filter.Tendsto x Filter.atTop (nhds e)

end MindUploadOpen.HeterogeneousStability


