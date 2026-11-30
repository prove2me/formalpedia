-- Prove2me | Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
-- name    : RefractedLevy2010_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-30T12:49:31.761888+00:00
-- url     : https://prove2.me/theorems/132ac59b-5caa-5362-baa2-4549275bf092
-- title:
--   Refracted strong solutions, scale kernels and resolvent measures
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf Sections 1–10 and Appendix.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace RefractedLevy2010

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

def Standing (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ) : Prop :=
  0 < δ ∧ (X.BoundedVariation → δ < X.drift)

def Regular (U : ℝ≥0 → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry U) ∧
  (∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) ∧
  (∀ ω t, 0 < t → ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))

def IsSolution (X : SpectrallyNegativeLevy P 𝓕) (δ b x : ℝ)
    (U : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted 𝓕 U ∧ Regular U ∧
  ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    U t ω = x + X.X t ω - δ *
      (∫ s in (0 : ℝ)..(t : ℝ),
        if b < U s.toNNReal ω then (1 : ℝ) else 0)

def upper (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ a < U t ω), (t : ℝ≥0∞)

def lower (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ U t ω < a), (t : ℝ≥0∞)

def exitValue (P : Measure Ω) (q : ℝ) (T : Ω → ℝ≥0∞)
    (A : Set Ω) : ℝ :=
  ∫ ω, if ω ∈ A ∧ T ω < ⊤ then Real.exp (-q*(T ω).toReal) else 0 ∂P

def occupation (P : Measure Ω) (U : ℝ≥0 → Ω → ℝ)
    (q : ℝ) (T : Ω → ℝ≥0∞) (B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ),
    if U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    then ENNReal.ofReal (Real.exp (-q*t)) else 0) ∂P

def IsScale (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ y < 0, W y = 0) ∧ (∀ y ≥ 0, 0 ≤ W y) ∧
  ContinuousOn W (Ici 0) ∧ MonotoneOn W (Ici 0) ∧
  ∀ θ : ℝ, 0 ≤ θ → q < ψ θ →
    IntegrableOn (fun y => Real.exp (-θ*y)*W y) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y = (ψ θ-q)⁻¹

def IsRoot (ψ : ℝ → ℝ) (q p : ℝ) : Prop :=
  IsGreatest {θ : ℝ | 0 ≤ θ ∧ ψ θ = q} p

def Z (W : ℝ → ℝ) (q x : ℝ) : ℝ :=
  1 + q * ∫ y in (0 : ℝ)..x, W y

def w (W V : ℝ → ℝ) (δ b x y : ℝ) : ℝ :=
  W (x-y) + δ * ∫ z in b..x, V (x-z)*deriv W (z-y)

def z (W V : ℝ → ℝ) (q δ b x : ℝ) : ℝ :=
  Z W q x + δ*q * ∫ y in b..x, V (x-y)*W y

def h (V : ℝ → ℝ) (δ b p x : ℝ) : ℝ :=
  Real.exp (p*x) + δ*p * ∫ y in b..x, Real.exp (p*y)*V (x-y)

def tailLaplace (f : ℝ → ℝ) (p b : ℝ) : ℝ :=
  ∫ y in Ioi b, Real.exp (-p*y)*f y

def kernel (W V : ℝ → ℝ) (δ b x y : ℝ) : ℝ :=
  if b ≤ y then V (x-y) else w W V δ b x y

def bandDensity (W V : ℝ → ℝ) (δ b a x y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ a then
    w W V δ b x 0 / w W V δ b a 0 * kernel W V δ b a y -
      kernel W V δ b x y else 0

def downDensity (W V : ℝ → ℝ) (δ b p x y : ℝ) : ℝ :=
  if 0 ≤ y then
    let c := if b ≤ y then Real.exp (-p*y)/δ
      else tailLaplace (fun z => deriv W (z-y)) p b
    w W V δ b x 0 / tailLaplace (deriv W) p b * c -
      kernel W V δ b x y else 0

def upDensity (W V : ℝ → ℝ) (δ b p a x y : ℝ) : ℝ :=
  if y ≤ a then
    h V δ b p x / h V δ b p a * kernel W V δ b a y -
      kernel W V δ b x y else 0

def fullDensity (W V : ℝ → ℝ) (δ b p r x y : ℝ) : ℝ :=
  let c := if b ≤ y then Real.exp (-r*(y-b))/δ
    else Real.exp (r*b)*tailLaplace (fun z => deriv W (z-y)) r b
  h V δ b p x * Real.exp (-p*b) * (r-p)/p * c -
    kernel W V δ b x y

def HasDensity (P : Measure Ω) (U : ℝ≥0 → Ω → ℝ) (q : ℝ)
    (T : Ω → ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    ∀ B : Set ℝ, MeasurableSet B →
      occupation P U q T B = ∫⁻ y in B, ENNReal.ofReal (f y)

def UniformOnCompacts (P : Measure Ω) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (U : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ ε > (0 : ℝ), ∃ N : ℕ,
    ∀ n ≥ N, ∀ t ≤ T, |Un n t ω - U t ω| < ε

def StrongApprox (X : SpectrallyNegativeLevy P 𝓕)
    {𝓕n : ℕ → Filtration ℝ≥0 mΩ} (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (δ : ℝ) : Prop :=
  (∀ n, (Xn n).BoundedVariation ∧ Standing (Xn n) δ) ∧
    UniformOnCompacts P (fun n => (Xn n).X) X.X ∧
    (¬ X.BoundedVariation → Tendsto (fun n => (Xn n).drift) atTop atTop)

def NoOccupationAtom (P : Measure Ω) (U : ℝ≥0 → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
    P {ω | U t.toNNReal ω = a} = 0

def leftValue (U : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then U 0 ω else Filter.liminf (fun s => U s ω) (𝓝[<] t)

def rightDeriv (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then (derivZeroPlus W).toReal else deriv W x

def dividendFormula (W V : ℝ → ℝ) (q δ b r x : ℝ) : ℝ :=
  δ/q * (1 - Z V q (x-b)) +
    w W V δ b x 0 / (r * Real.exp (r*b) * tailLaplace (deriv W) r b)

def baseProcess (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => x + X.X t ω

def baseDensity (W : ℝ → ℝ) (a x y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ a then W x * W (a-y) / W a - W (x-y) else 0

def mittagLeffler (α x : ℝ) : ℝ :=
  ∑' n : ℕ, x^n / Real.Gamma (α*(n : ℝ)+1)

def stableScale (α c x : ℝ) : ℝ :=
  if x < 0 then 0
  else (1 - mittagLeffler (α-1) (-c*Real.rpow x (α-1)))/c

def hyperExponent {n : ℕ} (c l : ℝ) (A α : Fin (n+1) → ℝ) (θ : ℝ) : ℝ :=
  c*θ-l+l*∑ i, A i * α i / (α i+θ)

end RefractedLevy2010


