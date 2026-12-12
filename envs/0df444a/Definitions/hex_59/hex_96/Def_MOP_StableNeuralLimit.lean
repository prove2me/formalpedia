-- Prove2me | Definitions.hex_59.hex_96.Def_MOP_StableNeuralLimit
-- name    : MOP_StableNeuralLimit
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:28:21.979399+00:00
-- url     : https://prove2.me/theorems/59966b20-6ee0-5fc8-bfb9-610a4c547760
-- title:
--   Self-consistent limit law of a neural circuit with time-correlated stable input
-- statement:
--   Borel probability measures on continuous paths over a positive finite time interval are used. Brownian motion and the time integral of the stable input determined by the activated solution law are defined by finite-dimensional characteristic functions. Independence of the initial value and both inputs, the marginal distribution of the solution, and the integral equation at all times are imposed on the joint probability measure.
-- source:
--   Jonathan Touboul, Universality in randomly connected neural networks: old and new on a conjecture of Geman and Hwang, arXiv:2610.38893v1, 28 October 2026, https://arxiv.org/html/2610.38893v1 . Sections 2.1(A)(3), 5.3 equation (9), and Appendix C. The stable input is represented by its time primitive U(t)=integral_0^t Z(s) ds: its finite-dimensional characteristic function is obtained by integrating the stable-random-measure/LePage representation. It is not a Levy process with independent increments. The coefficient pi/(2*Gamma(alpha)*sin(pi*alpha/2)) equals the source normalization by the gamma reflection identity, including alpha=1. All laws use the Borel sigma-algebra of C([0,T],R).

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace MindUploadOpen.StableNeuralLimit

abbrev Horizon := { T : ℝ // 0 < T }
abbrev Time (T : Horizon) := Set.Icc (0 : ℝ) T.1
abbrev Path (T : Horizon) := C(Time T, ℝ)

instance pathMeasurableSpace (T : Horizon) : MeasurableSpace (Path T) :=
  borel (Path T)

instance pathBorelSpace (T : Horizon) : BorelSpace (Path T) := ⟨rfl⟩

def zeroTime (T : Horizon) : Time T := ⟨0, le_rfl, le_of_lt T.2⟩

def clipTime (T : Horizon) (s : ℝ) : Time T :=
  ⟨max 0 (min s T.1), le_max_left _ _,
    max_le (le_of_lt T.2) (min_le_right _ _)⟩

def extend {T : Horizon} (x : Path T) (s : ℝ) : ℝ := x (clipTime T s)

def integrated {T : Horizon} (g : ℝ → ℝ) (x : Path T) (t : Time T) : ℝ :=
  ∫ s in (0 : ℝ)..t.1, g (extend x s)

def boundedActivation (S : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |S x| ≤ M

def stableConstant (α : ℝ) : ℝ :=
  Real.pi / (2 * Real.Gamma α * Real.sin (Real.pi * α / 2))

def pathCharacteristic {T : Horizon} (ν : ProbabilityMeasure (Path T))
    {n : ℕ} (t : Fin n → Time T) (θ : Fin n → ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * (↑(∑ i, θ i * x (t i)) : ℂ))
    ∂(ν : Measure (Path T))

def WienerLaw {T : Horizon} (β : ProbabilityMeasure (Path T)) : Prop :=
  ∀ (n : ℕ) (t : Fin n → Time T) (θ : Fin n → ℝ),
    pathCharacteristic β t θ =
      Complex.exp (↑(-(∑ i, ∑ j, θ i * θ j * min (t i).1 (t j).1) / 2) : ℂ)

def IntegratedStableLaw {T : Horizon} (α : ℝ) (S : ℝ → ℝ)
    (Q η : ProbabilityMeasure (Path T)) : Prop :=
  ∀ (n : ℕ) (t : Fin n → Time T) (θ : Fin n → ℝ),
    pathCharacteristic η t θ =
      Complex.exp (↑(-(stableConstant α) *
        ∫ y, |∑ i, θ i * integrated S y (t i)| ^ α
          ∂(Q : Measure (Path T))) : ℂ)

def integratedMean {T : Horizon} (μ : ℝ) (S : ℝ → ℝ)
    (Q : ProbabilityMeasure (Path T)) (t : Time T) : ℝ :=
  μ * ∫ s in (0 : ℝ)..t.1,
    ∫ y, S (extend y s) ∂(Q : Measure (Path T))

abbrev JointPath (T : Horizon) := Path T × (Path T × Path T)

def LimitLaw (T : Horizon) (α noise μ : ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (f S : ℝ → ℝ) (Q : ProbabilityMeasure (Path T)) : Prop :=
  ∃ (η β : ProbabilityMeasure (Path T)) (P : ProbabilityMeasure (JointPath T)),
    WienerLaw β ∧ IntegratedStableLaw α S Q η ∧
    Measure.map (fun z : JointPath T => z.1) (P : Measure (JointPath T)) =
      (Q : Measure (Path T)) ∧
    Measure.map (fun z : JointPath T => (z.1 (zeroTime T), z.2.1, z.2.2))
      (P : Measure (JointPath T)) =
      (μ₀ : Measure ℝ).prod ((η : Measure (Path T)).prod (β : Measure (Path T))) ∧
    ∀ᵐ z ∂(P : Measure (JointPath T)), ∀ t : Time T,
      z.1 t = z.1 (zeroTime T) + integrated f z.1 t +
        integratedMean μ S Q t + z.2.1 t + noise * z.2.2 t

end MindUploadOpen.StableNeuralLimit


