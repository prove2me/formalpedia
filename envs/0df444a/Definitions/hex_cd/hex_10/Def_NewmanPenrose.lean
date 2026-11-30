-- Prove2me | Definitions.hex_cd.hex_10.Def_NewmanPenrose
-- name    : NewmanPenrose
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T12:35:05.818478+00:00
-- url     : https://prove2.me/theorems/cd10c82b-3799-5013-b643-b5e346ed41b9
-- title:
--   The null tetrad on the complexified four-dimensional spacetime: real null pair ℓ, n, complex null m with m̄, and the Minkowski pairing of signature (-,+,+,+)
-- statement:
--   The kinematic core of the Newman-Penrose formalism: the null tetrad on the complexified four-dimensional spacetime vector space Sp = Fin 4 -> C.  The metric is the complex-bilinear extension of the Minkowski form of signature (-,+,+,+): minkC u v = sum_i eta_i u_i v_i with eta = (-1,1,1,1) - the source's adopted convention {(-,+,+,+); l n = -1, m mbar = 1}, bilinear (no conjugation) because m and mbar are independent directions of the complexified tangent space.  A null tetrad is a structure NullTetrad: two real null vectors l and n (the source's ell and n) with l n = -1, a complex null vector m, and the source's full contraction table: ell^2 = n^2 = m^2 = 0, ell m = n m = 0, m mbar = 1.  Derived notions: mbar = conjugate of m (the fourth element of the tetrad), and the real vectors x = Re m and y = Im m - the source's 'a complex null vector is then constructed by combining a pair of real, orthogonal unit space-like vectors'.  The file also carries a proven toolkit: bilinearity of minkC in each argument, symmetry, and the conjugation identities star(minkC u v) = minkC (cconj u) (cconj v) and its reality-restricted form.
-- source:
--   Wikipedia, Newman–Penrose formalism, https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism (source of the quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
The Newman–Penrose formalism — the kinematic core of the null tetrad,
formalized as a concrete algebraic framework on the complexified
four-dimensional spacetime vector space.

Source: Wikipedia, *Newman–Penrose formalism*,
https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism .  Exact
source statements:

"In the case of the NP formalism, the vector basis chosen is a null tetrad: a
set of four null vectors—two real, and a complex-conjugate pair."  "The
formalism is developed for four-dimensional spacetime, with a
Lorentzian-signature metric.  At each point, a tetrad (set of four vectors) is
introduced.  The first two vectors, ℓ_μ and n_μ are just a pair of standard
(real) null vectors such that ℓ_a n^a = −1."  "A complex null vector is then
constructed by combining a pair of real, orthogonal unit space-like vectors."

Normalizations (the source adopts the signature (−,+,+,+) convention): "Being
null (co)vectors, self-normalization of {ℓ, n} naturally vanishes,
ℓ_aℓ^a = n_an^a = m_am^a = m̄_am̄^a = 0, so the following two pairs of
cross-normalization are adopted ℓ_an^a = −1 = ℓ_an^a, m_am̄^a = 1 = m̄_am^a,
while contractions between the two pairs are also vanishing,
ℓ_am^a = ℓ_am̄^a = n_am^a = n_am̄^a = 0."  And: "Here the indices can be raised
and lowered by the global metric g_ab which in turn can be obtained via
g_ab = −ℓ_a n_b − n_a ℓ_b + m_a m̄_b + m̄_a m_b."

Scope, disclosed.  No curvature, no spin coefficients, no covariant
derivatives: the mission formalizes the algebraic kinematic core of the
formalism on the complex vector space `Sp = Fin 4 → ℂ` (spacetime vectors with
components indexed by 0 = time, 1, 2, 3 = space; the source's "four-dimensional
spacetime, with a Lorentzian-signature metric").  The Lorentzian metric is the
complex-bilinear extension of the Minkowski form of signature (−,+,+,+),
`minkC u v = ∑ i, η_i u_i v_i` with `η = (−1, 1, 1, 1)`; complex-bilinear
because the source treats the tetrad contractions over ℂ (m and m̄ are
independent directions of the complexified tangent space).  A null tetrad is a
structure `NullTetrad`: two real null vectors `l`, `n` (the source's ℓ, n with
ℓn = −1), a complex null vector `m` (the source's m), with all of the source's
normalization and orthogonality contractions carried as hypotheses.  The
conjugate vector m̄ and the real, orthogonal space-like pair x = Re m, y = Im m
(the source's "a complex null vector is then constructed by combining a pair
of real, orthogonal unit space-like vectors", here with the source's
normalization m m̄ = 1) are derived notions.  The theorems: the full derived
pairing table for m̄ (the source's m̄am̄^a = 0, m̄am^a = 1, ℓ_am̄^a = n_am̄^a = 0);
the Gram table of the real frame {ℓ, n, x, y} (x and y are real, orthogonal,
and have norm 1/2 each — the source's m = (θ̂ + i φ̂)/2 up to its 1/√2
normalization); linear independence of the real tetrad; the line element in
real-tetrad components; and the goal: the source's metric reconstruction
formula `g_ab = −ℓ_a n_b − n_a ℓ_b + m_a m̄_b + m̄_a m_b`, read as: the Minkowski
form of every pair of vectors is computable from the four tetrad contractions.

What is NOT formalized: the twelve spin coefficients, the transportation
equations, the commutators, the Weyl–NP scalars Ψ_0,…,Ψ_4 and Ricci–NP scalars
Φ_ij (all require a covariant derivative and curvature, i.e. the Weyl and
Ricci tensors), the NP field equations and Maxwell–NP equations, geodesics and
the κ/ν geodesic interpretations, Petrov classification, Goldberg–Sachs, and
the gravitational-radiation reading of Ψ_4.
-/

namespace NewmanPenrose

/-- Spacetime vectors: complex 4-tuples, components indexed by `0` (time) and
`1, 2, 3` (space).  The source: "The formalism is developed for
four-dimensional spacetime" and treats "complex forms of the usual variables
used in GR". -/
abbrev Sp := Fin 4 → ℂ

/-- The signature vector of the (−,+,+,+) convention the source adopts:
`η = (−1, 1, 1, 1)`. -/
def etaVec : Fin 4 → ℂ := ![(-1 : ℂ), 1, 1, 1]

/-- The Lorentzian metric of signature (−,+,+,+), extended complex-bilinearly
to the complexified spacetime (no conjugation in the pairing). -/
def minkC (u v : Sp) : ℂ := ∑ i, etaVec i * u i * v i

/-- Complex conjugation of a spacetime vector (the source's m̄ vs m). -/
def cconj (u : Sp) : Sp := fun i => star (u i)

/-- Reality of a spacetime vector: fixed by conjugation (the source's "two
real null vectors"). -/
def IsReal (u : Sp) : Prop := cconj u = u

/-- The real part of a vector, componentwise (the source's spacelike basis
vector x^a in m^a = x^a + i y^a). -/
def reVec (u : Sp) : Sp := fun i => (u i).re

/-- The imaginary part of a vector, componentwise (the source's y^a). -/
def imVec (u : Sp) : Sp := fun i => (u i).im

/-- The null tetrad of the source: real null vectors `l`, `n` (the source's
ℓ, n) with ℓn = −1, and a complex null vector `m`, with the source's full
normalization and orthogonality table: "ℓ_aℓ^a = n_an^a = m_am^a = 0",
"ℓ_an^a = −1", "m_am̄^a = 1", "ℓ_am^a = n_am^a = 0". -/
structure NullTetrad where
  /-- The outgoing real null vector (the source's ℓ). -/
  l : Sp
  /-- The ingoing real null vector (the source's n). -/
  n : Sp
  /-- The complex null vector (the source's m). -/
  m : Sp
  /-- ℓ is real. -/
  hreal_l : IsReal l
  /-- n is real. -/
  hreal_n : IsReal n
  /-- ℓ is null. -/
  hll : minkC l l = 0
  /-- n is null. -/
  hnn : minkC n n = 0
  /-- m is null. -/
  hmm : minkC m m = 0
  /-- The cross-normalization ℓn = −1. -/
  hln : minkC l n = -1
  /-- Orthogonality ℓm = 0. -/
  hlm : minkC l m = 0
  /-- Orthogonality nm = 0. -/
  hnm : minkC n m = 0
  /-- The cross-normalization m m̄ = 1. -/
  hmmbar : minkC m (cconj m) = 1

/-- The conjugate null vector m̄ — the fourth element of the tetrad. -/
abbrev mbar (T : NullTetrad) : Sp := cconj T.m

/-- The real spacelike vector x = Re m (the source's θ̂-direction). -/
abbrev xVec (T : NullTetrad) : Sp := reVec T.m

/-- The real spacelike vector y = Im m (the source's φ̂-direction). -/
abbrev yVec (T : NullTetrad) : Sp := imVec T.m

lemma etaVec_star (i : Fin 4) : star (etaVec i) = etaVec i := by
  fin_cases i <;> simp [etaVec]

lemma minkC_symm (u v : Sp) : minkC u v = minkC v u := by
  simp only [minkC]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma minkC_add_left (u w v : Sp) : minkC (u + w) v = minkC u v + minkC w v := by
  simp only [minkC, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma minkC_smul_left (a : ℂ) (u v : Sp) : minkC (a • u) v = a * minkC u v := by
  simp only [minkC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma minkC_add_right (u v w : Sp) : minkC u (v + w) = minkC u v + minkC u w := by
  simp only [minkC, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma minkC_smul_right (a : ℂ) (u v : Sp) : minkC u (a • v) = a * minkC u v := by
  simp only [minkC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma star_ofReal (r : ℝ) : star ((r : ℂ)) = (r : ℂ) :=
  (Complex.conj_eq_iff_im).mpr (Complex.ofReal_im r)

lemma star_eq_re_sub_im (z : ℂ) : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  refine Complex.ext ?_ ?_
  · rw [Complex.star_def, Complex.conj_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, mul_zero, sub_zero]
    ring
  · rw [Complex.star_def, Complex.conj_im, Complex.sub_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_one, zero_sub]
    ring

lemma minkC_conj_both (u v : Sp) : star (minkC u v) = minkC (cconj u) (cconj v) := by
  simp only [minkC, cconj, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (etaVec i * u i * v i) = etaVec i * star (u i) * star (v i)
  rw [star_mul', star_mul', etaVec_star]

lemma minkC_conj_right {u : Sp} (hu : IsReal u) (w : Sp) :
    minkC u (cconj w) = star (minkC u w) := by
  have hus : ∀ i : Fin 4, star (u i) = u i := fun i => congrFun hu i
  simp only [minkC, cconj, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show etaVec i * u i * star (w i) = star (etaVec i * u i * w i)
  rw [star_mul', star_mul', etaVec_star, hus]

lemma minkC_real {u v : Sp} (hu : IsReal u) (hv : IsReal v) : (minkC u v).im = 0 := by
  have h : star (minkC u v) = minkC u v := by
    rw [minkC_conj_both, hu, hv]
  rw [Complex.star_def] at h
  exact (Complex.conj_eq_iff_im).mp h

lemma cconj_reVec (u : Sp) : cconj (reVec u) = reVec u := by
  funext i
  exact star_ofReal _

lemma cconj_imVec (u : Sp) : cconj (imVec u) = imVec u := by
  funext i
  exact star_ofReal _

lemma m_eq_re_im (u : Sp) : u = reVec u + (Complex.I : ℂ) • imVec u := by
  funext i
  simp only [reVec, imVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im (u i)]
  rw [mul_comm ((u i).im : ℂ) Complex.I]

lemma mbar_eq_re_im (u : Sp) : cconj u = reVec u - (Complex.I : ℂ) • imVec u := by
  funext i
  simp only [reVec, imVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cconj]
  rw [star_eq_re_sub_im (u i), mul_comm ((u i).im : ℂ) Complex.I]

end NewmanPenrose


