-- Prove2me | Definitions.hex_1a.hex_50.Def_Prove2MeHanSphericalHarmonics
-- name    : Prove2MeHanSphericalHarmonics
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:03.046533+00:00
-- url     : https://prove2.me/theorems/1a5087f9-27fa-52aa-8de0-8b26d365ba8e
-- title:
--   One spherical-harmonic basis simultaneously saturates every sharp $L^p$ estimate — definitions
-- statement:
--   The sphere is the Euclidean unit sphere with normalized area measure. Real spherical harmonics of degree k are represented by homogeneous real polynomials of degree k with zero sum of coordinate second derivatives. Their evaluations on the sphere define the integrals and Lp norms. Orthonormality and polynomial spanning define a basis. The Sogge exponent is the maximum of the beam and zonal exponents, with reciprocal exponent zero at infinity.
-- source:
--   Xiaolong Han, Problem 1 and equation (1.1), https://arxiv.org/html/2609.14023v3

import Mathlib

namespace Prove2MeHanSphericalHarmonics

open MeasureTheory

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1
abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℝ

noncomputable def surface (n : ℕ) : Measure (Sphere n) :=
  let μ := (volume : Measure (Ambient n)).toSphere
  (μ Set.univ)⁻¹ • μ

noncomputable def value {n : ℕ} (p : Poly n) (x : Sphere n) : ℝ :=
  MvPolynomial.eval (fun i => x.val i) p

def Harmonic {n : ℕ} (k : ℕ) (p : Poly n) : Prop :=
  p.IsHomogeneous k ∧ (∑ i : Fin (n+1), MvPolynomial.pderiv i (MvPolynomial.pderiv i p))=0

noncomputable def harmonicNorm {n : ℕ} (p : Poly n) (q : ENNReal) : ℝ :=
  (eLpNorm (value p) q (surface n)).toReal

noncomputable def scalar {n : ℕ} (p q : Poly n) : ℝ :=
  ∫ x : Sphere n, value p x*value q x ∂(surface n)

def Orthonormal {n : ℕ} {I : Type*} (b : I → Poly n) : Prop :=
  (∀ i, scalar (b i) (b i)=1) ∧ ∀ i j, i ≠ j → scalar (b i) (b j)=0


def BasisOf {n m : ℕ} (k : ℕ) (b : Fin m → Poly n) : Prop :=
  Orthonormal b ∧ (∀ i, Harmonic k (b i)) ∧
  ∀ p, Harmonic k p → p ∈ Submodule.span ℝ (Set.range b)

noncomputable def reciprocal (p : ENNReal) : ℝ := if p=⊤ then 0 else p.toReal⁻¹

noncomputable def exponent (n : ℕ) (p : ENNReal) : ℝ :=
  max (((n : ℝ)-1)/2*(1/2-reciprocal p)) ((n : ℝ)*(1/2-reciprocal p)-1/2)

end Prove2MeHanSphericalHarmonics


