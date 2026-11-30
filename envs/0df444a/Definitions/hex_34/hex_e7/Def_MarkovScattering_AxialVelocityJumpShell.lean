-- Prove2me | Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell
-- name    : MarkovScattering_AxialVelocityJumpShell
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:38:17.10558+00:00
-- url     : https://prove2.me/theorems/34e7fe38-0ec3-46c0-8222-0a48140a7351
-- title:
--   Two-phase uniform axial velocity-jump observer in an energy–momentum chart
-- statement:
--   Defines the axial observer with two phases, a uniform redraw of the axial cosine in [−1,1], and exponential tilt q·c. It also defines the Cartesian energy–momentum chart that uses the spatial momentum length as q. A positive eigenpair has two pointwise positive phase functions and generator eigenvalue E−γ.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L22-L83 and https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeLorentz.lean#L17-L35

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
namespace MarkovScattering.Spacetime
noncomputable section
open Set MeasureTheory

def axialRedraw (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, f c

abbrev AxialObservable := (ℝ → ℝ) × (ℝ → ℝ)

def axialTiltedGenerator (γ q : ℝ) (f : AxialObservable) : AxialObservable :=
  (fun c => γ * (f.2 c - f.1 c) + q * c * f.1 c,
   fun c => γ * (axialRedraw f.1 - f.2 c) + q * c * f.2 c)

def IsPositiveAxialEigenpair (γ q E : ℝ) (f : AxialObservable) : Prop :=
  ∀ c ∈ Icc (-1 : ℝ) 1,
    0 < f.1 c ∧ 0 < f.2 c ∧
    (axialTiltedGenerator γ q f).1 c = (E - γ) * f.1 c ∧
    (axialTiltedGenerator γ q f).2 c = (E - γ) * f.2 c

def axialEigenfunction (γ E q : ℝ) : AxialObservable :=
  (fun c => 1 / (E - q * c) ^ 2, fun c => 1 / (γ * (E - q * c)))

structure SpatialVector where
  x : ℝ
  y : ℝ
  z : ℝ

def SpatialVector.square (p : SpatialVector) : ℝ := p.x ^ 2 + p.y ^ 2 + p.z ^ 2

structure EnergyMomentum where
  energy : ℝ
  momentum : SpatialVector

def EnergyMomentum.square (p : EnergyMomentum) : ℝ := p.energy ^ 2 - p.momentum.square

def HasAxialVelocityJumpEigenpair (γ : ℝ) (p : EnergyMomentum) : Prop :=
  ∃ f : AxialObservable,
    IsPositiveAxialEigenpair γ (Real.sqrt p.momentum.square) p.energy f

end
end MarkovScattering.Spacetime


