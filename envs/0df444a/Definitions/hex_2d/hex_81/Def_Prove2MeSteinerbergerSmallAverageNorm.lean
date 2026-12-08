-- Prove2me | Definitions.hex_2d.hex_81.Def_Prove2MeSteinerbergerSmallAverageNorm
-- name    : Prove2MeSteinerbergerSmallAverageNorm
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:27:53.7391+00:00
-- url     : https://prove2.me/theorems/2d815ef7-5ce4-56e3-88d8-974ec47c66ee
-- title:
--   Sharp small cumulative $L^1$ norms for an eigenbasis of the round three-sphere — definitions
-- statement:
--   The sphere is the Euclidean unit sphere with normalized area measure. Real spherical harmonics of degree k are represented by homogeneous real polynomials of degree k with zero sum of coordinate second derivatives. Their evaluations on the sphere define the integrals and Lp norms. Ordering by degree orders the sphere Laplace eigenvalues k(k+n−1). Spanning each harmonic degree gives the full spectral basis. The cumulative sum contains the first N elements.
-- source:
--   Stefan Steinerberger, Some Open Problems, §43, second question, in the March 31, 2026 revision and §46, p. 46 in the archived January 6, 2025 revision, https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=46

import Mathlib

namespace Prove2MeSteinerbergerSmallAverageNorm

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


def OrderedEigenbasis {n : ℕ} (degree : ℕ → ℕ) (b : ℕ → Poly n) : Prop :=
  Monotone degree ∧ Orthonormal b ∧ (∀ i, Harmonic (degree i) (b i)) ∧
  ∀ k p, Harmonic k p → p ∈ Submodule.span ℝ {p' | ∃ i, degree i=k ∧ b i=p'}

noncomputable def cumulative {n : ℕ} (b : ℕ → Poly n) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, harmonicNorm (b j) 1

end Prove2MeSteinerbergerSmallAverageNorm


