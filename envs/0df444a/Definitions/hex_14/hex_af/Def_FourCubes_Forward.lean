-- Prove2me | Definitions.hex_14.hex_af.Def_FourCubes_Forward
-- name    : FourCubes_Forward
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-11T18:06:59.592237+00:00
-- url     : https://prove2.me/theorems/14af0477-5744-5cbd-9490-523da6b43689
-- title:
--   The eleven-parameter four-cube map and arithmetic
-- statement:
--   Coefficient-pair arithmetic in the basis $1,\omega$, where $\omega^2=-1-\omega$, and the structures for eleven parameters, triples and ordered quadruples. Defines the concrete polynomial map $G$, its six factors, its auxiliary cubic and recovery vector, the sum of four cubes, and the rotation of the last three coordinates. This is the formula of Section 1; the other arithmetic definitions support its proof.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 1, equations (1)–(2), and Section 3; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/Forward.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false


/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes

/-- Coefficients in the basis \(1,\omega\), with \(\omega^2=-1-\omega\). -/
@[ext] structure Eisenstein (R : Type*) where
  re : R
  im : R

namespace Eisenstein

variable {R : Type*} [CommRing R]

def mul (a b : Eisenstein R) : Eisenstein R :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩

def scalar (r : R) : Eisenstein R := ⟨r, 0⟩

instance : CommMonoid (Eisenstein R) where
  mul := mul
  one := scalar 1
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    ext <;> simp only [mul] <;> ring
  mul_comm a b := by
    change mul a b = mul b a
    ext <;> simp only [mul] <;> ring
  one_mul a := by
    change mul (scalar 1) a = a
    ext <;> simp [mul, scalar]
  mul_one a := by
    change mul a (scalar 1) = a
    ext <;> simp [mul, scalar]

instance : Add (Eisenstein R) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩

instance : Sub (Eisenstein R) where
  sub a b := ⟨a.re - b.re, a.im - b.im⟩

@[simp] theorem mul_re (a b : Eisenstein R) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl

@[simp] theorem mul_im (a b : Eisenstein R) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl

@[simp] theorem add_re (a b : Eisenstein R) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Eisenstein R) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : Eisenstein R) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : Eisenstein R) : (a - b).im = a.im - b.im := rfl

def omega : Eisenstein R := ⟨0, 1⟩
def conj (a : Eisenstein R) : Eisenstein R := ⟨a.re - a.im, -a.im⟩
def lambda (a : Eisenstein R) : R := a.re - 2 * a.im

def generator (r s : R) : Eisenstein R := ⟨r, -s⟩
def norm (r s : R) : R := r ^ 2 + r * s + s ^ 2











end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)

@[ext] structure Parameters (R : Type*) where
  u : R
  v : R
  n : R
  r1 : R
  s1 : R
  r2 : R
  s2 : R
  r3 : R
  s3 : R
  t : R
  k : R

structure Triple (R : Type*) where
  a : R
  b : R
  c : R

@[ext] structure Quadruple (R : Type*) where
  x : R
  y : R
  z : R
  w : R

namespace Quadruple

variable {R S : Type*}

def scale [Mul R] (d : R) (q : Quadruple R) : Quadruple R :=
  ⟨d * q.x, d * q.y, d * q.z, d * q.w⟩

def cubeSum [CommRing R] (q : Quadruple R) : R :=
  q.x ^ 3 + q.y ^ 3 + q.z ^ 3 + q.w ^ 3

/-- The permutation called rot in the preprint, with the first coordinate fixed. -/
def rotate (q : Quadruple R) : Quadruple R :=
  ⟨q.x, q.z, q.w, q.y⟩





def map (f : R → S) (q : Quadruple R) : Quadruple S :=
  ⟨f q.x, f q.y, f q.z, f q.w⟩



end Quadruple

 structure SixFactors (R : Type*) where
  h1 : Eisenstein R
  h2 : Eisenstein R
  h3 : Eisenstein R
  h4 : Eisenstein R
  h5 : Eisenstein R
  h6 : Eisenstein R

section Formula

variable {R : Type*} [CommRing R]

def Parameters.d1 (p : Parameters R) : R := norm p.r1 p.s1
def Parameters.d2 (p : Parameters R) : R := norm p.r2 p.s2
def Parameters.d3 (p : Parameters R) : R := norm p.r3 p.s3
def Parameters.D (p : Parameters R) : R := p.d1 * p.d2 * p.d3

 def v1 (r s : R) : Triple R := ⟨r, s, 0⟩
 def v2 (r s : R) : Triple R := ⟨r, s, r + s⟩
 def v3 (r s : R) : Triple R := ⟨r, r, -s⟩

 def line1 (x : Triple R) : Eisenstein R :=
  scalar x.a - omega * scalar x.b

 def line2 (x : Triple R) : Eisenstein R :=
  line1 x + (omega - scalar 1) * scalar x.c

 def line3 (x : Triple R) : Eisenstein R :=
  line1 x + (omega - conj omega) * scalar x.c

 def line4 (x : Triple R) : Eisenstein R :=
  line1 x + (conj omega - scalar 1) * scalar x.c

 def line5 (x : Triple R) : Eisenstein R :=
  scalar x.b + omega * scalar x.c

 def line6 (x : Triple R) : Eisenstein R :=
  scalar x.a + conj omega * scalar x.c

 def lines (x : Triple R) : SixFactors R :=
  ⟨line1 x, line2 x, line3 x, line4 x, line5 x, line6 x⟩

/-- One row of equation (2), with the conjugated factor from the j-th pair. -/
 def lift (z : Triple R) (eBar beta : Eisenstein R) (d t : R)
    (v pi pj : Triple R) (line : Triple R → Eisenstein R) : Eisenstein R :=
  eBar * beta * (scalar d * line z + scalar t * line v) +
    scalar (t * d) * (beta * line pi + eBar * line pj)

 def factors (p : Parameters R) : SixFactors R :=
  let z : Triple R := ⟨p.u, p.v, p.n⟩
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  ⟨lift z (conj e1) (conj e2) p.d3 p.t (v3 p.r3 p.s3) (v1 1 0) (v2 1 0) line1,
    lift z (conj e1) e2 p.d3 p.t (v3 p.r3 p.s3) (v1 1 0) (v2 1 0) line2,
    lift z (conj e1) (conj e3) p.d2 p.t (v2 p.r2 p.s2) (v1 1 0) (v3 1 0) line3,
    lift z (conj e1) e3 p.d2 p.t (v2 p.r2 p.s2) (v1 1 0) (v3 1 0) line4,
    lift z (conj e2) (conj e3) p.d1 p.t (v1 p.r1 p.s1) (v2 1 0) (v3 1 0) line5,
    lift z (conj e2) e3 p.d1 p.t (v1 p.r1 p.s1) (v2 1 0) (v3 1 0) line6⟩

 def products (h : SixFactors R) : Quadruple R :=
  ⟨lambda (conj h.h1 * h.h3 * h.h6), -lambda (conj h.h2 * h.h4 * conj h.h6),
    -lambda (h.h1 * conj h.h4 * conj h.h5), lambda (h.h2 * conj h.h3 * h.h5)⟩

/-- The four coordinates of the paper's eleven-parameter polynomial map G. -/
def formula (p : Parameters R) : Quadruple R :=
  (products (factors p)).scale p.k

/-- The auxiliary cubic F from the preprint. -/
def cubic (v : Triple R) : Quadruple R :=
  let p := v.a ^ 2 + v.a * v.b + v.b ^ 2
  let q := p - 3 * v.c * (v.a + v.b - v.c)
  ⟨q * v.a + p * v.c, q * v.c + p * (v.c - v.a),
    -(q * v.b) - p * v.c, -(q * v.c) + p * (v.b - v.c)⟩





/-- The vector R reconstructed from the three directions by the forward map. -/
def recoveryVector (p : Parameters R) : Triple R :=
  let e1 := p.d2 * p.d3
  let e2 := p.d1 * p.d3
  let e3 := p.d1 * p.d2
  ⟨p.D * p.u + p.t * (e1 * p.r1 + e2 * p.r2 + e3 * p.r3),
    p.D * p.v + p.t * (e1 * p.s1 + e2 * p.s2 + e3 * p.r3),
    p.D * p.n + p.t * (e2 * (p.r2 + p.s2) - e3 * p.s3)⟩



















end Formula

 def Parameters.map {R S : Type*} (f : R → S) (p : Parameters R) : Parameters S :=
  ⟨f p.u, f p.v, f p.n, f p.r1, f p.s1, f p.r2, f p.s2,
    f p.r3, f p.s3, f p.t, f p.k⟩



 def Parameters.ofValues {R : Type*} (x : Fin 11 → R) : Parameters R :=
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10⟩

 def Parameters.values {R : Type*} (p : Parameters R) (i : Fin 11) : R :=
  match i.val with
  | 0 => p.u
  | 1 => p.v
  | 2 => p.n
  | 3 => p.r1
  | 4 => p.s1
  | 5 => p.r2
  | 6 => p.s2
  | 7 => p.r3
  | 8 => p.s3
  | 9 => p.t
  | _ => p.k

 noncomputable def indeterminates : Parameters (MvPolynomial (Fin 11) ℤ) :=
  Parameters.ofValues MvPolynomial.X











end FourCubes


