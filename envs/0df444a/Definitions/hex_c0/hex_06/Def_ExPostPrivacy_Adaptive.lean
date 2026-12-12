-- Prove2me | Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive
-- name    : ExPostPrivacy_Adaptive
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:53:18.721012+00:00
-- url     : https://prove2.me/theorems/c00626a6-dfd9-50a6-9c47-82de3429a921
-- title:
--   Adaptive observation times and Brownian reports
-- statement:
--   A clock chooses each positive time from earlier observations and never increases it. Define the recursive observation law, clipped and stopped reports, the terminal Gaussian ratio, a common Gaussian walk reference and simultaneous crossing events.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Definitions 3.1, 3.2 and 3.5, Appendix B

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

def VectorBM (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ Measurable (Function.uncurry B) ∧
  (∀ j, IsBrownianReal (fun t w => B t w j) μ) ∧
  iIndepFun (fun j w t => B t w j) μ

structure Clock (d : ℕ) where
  time : ℕ → Trace d → ℝ≥0
  pos : ∀ n y, 0 < time n y
  meas : ∀ n, Measurable (time n)
  past : ∀ n y z, (∀ i < n, y i = z i) → time n y = time n z
  dec : ∀ y, Antitone (fun n => time n y)

def fixedClock (g : Schedule) (d : ℕ) : Clock d where
  time n _ := (g.t n).toNNReal
  pos n _ := Real.toNNReal_pos.mpr (g.pos n)
  meas _ := measurable_const
  past _ _ _ _ := rfl
  dec _ _ _ h := Real.toNNReal_mono (g.dec h)

def collected (T : Clock d) (Z : ℝ≥0 → Vec d) : ℕ → Trace d
  | 0 => 0
  | n+1 =>
    let y := collected T Z n
    Function.update y n (Z (T.time n y))

def sample (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (a : Vec d) (w : Ω) : Trace d :=
  fun n => collected T (fun t => a + B t w) (n+1) n

def sequenceLaw (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (a : Vec d) :=
  μ.map (sample T B a)

def stopped (T : Clock d) (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω)
    (s : Stop d) (a : Vec d) := (sequenceLaw T B μ a).map s.observe

def whenSeen (T : Clock d) (y : Report d) : ℝ := T.time y.1 y.2

def normalAt (a : Vec d) (t : ℝ) (y : Vec d) :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ ^ d * Real.exp (-(square (y-a)) / (2*t))

def Relative (P Q : Measure (Report d)) (T : Clock d) (a b : Vec d) : Prop :=
  P ≪ Q ∧ Q ≪ P ∧ ∀ᵐ y ∂P, P.rnDeriv Q y = ENNReal.ofReal
    (normalAt a (whenSeen T y) (y.2 y.1) / normalAt b (whenSeen T y) (y.2 y.1))

def walk (T : Clock d) (z : Trace d) : ℕ → Trace d
  | 0 => fun _ => Real.sqrt (T.time 0 0) • z 0
  | n+1 =>
    let y := walk T z n
    let v := (T.time n y : ℝ) - T.time (n+1) y
    fun i => if i ≤ n then y i else y n + Real.sqrt v • z (n+1)

def referenceLaw (T : Clock d) (n : ℕ) :=
  let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  (Measure.pi (fun _ : Fin (n+1) => γ)).map
    (fun u => walk T (fun i => u (Fin.ofNat (n+1) i)) n)

def Boundary (T : Clock d) (P Q : Measure (Trace d)) (ψ : ℝ → ℝ) (β : ℝ) : Prop :=
  P {y | ∃ n, let p := P.map (clip n)
              let q := Q.map (clip n)
              q.rnDeriv p (clip n y) ≤ ENNReal.ofReal (Real.exp (-ψ (T.time n y)))}
    ≤ ENNReal.ofReal β

end
end ExPostPrivacy


