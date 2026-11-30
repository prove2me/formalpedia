-- Prove2me | Definitions.hex_ec.hex_a5.Def_GM
-- name    : GM
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T18:42:25.547715+00:00
-- url     : https://prove2.me/theorems/eca5bc50-4f6e-4ad5-8668-81c5be20bb49
-- title:
--   The numerical bookkeeping of generalized moonshine: McKay's decompositions of the J-coefficients into monster irreducible dimensions, the supersingular primes, and the Norton rule structure
-- statement:
--   The numerical and structural bookkeeping of generalized moonshine.  Numerics: monsterOrder is the order of the monster group in prime factorization (2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71); supersingularPrimes is the fifteen-prime list 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71 for which the quotient of the hyperbolic plane by Gamma0(p)+ has genus zero; jCoeff gives the q-expansion coefficients of the J-invariant J(tau) = 1/q + 744 + 196884q + 21493760q^2 + 864299970q^3 + 20245856256q^4 + 333202640600q^5 + ... indexed from the constant term; monsterIrreducibleDims is 1, 196883, 21296876, 842609326, 18538750076, 19360062527, 293553734298 (the first seven irreducible representation dimensions of the monster).  Structures, abstract over a group G: McKayThompsonAssignment G carries a graded series T : G -> N -> Q with conjugation invariance hconj; NortonRule G carries Norton's 1987 rule at the bookkeeping level - graded dimensions Vdim of V(g), q-expansion coefficients fcoef of f(g, h, tau), an explicit scalar rho carrying the 'scalar ambiguity' of simultaneous-conjugation invariance, the conjugation laws hVconj and hfconj, and hJ, the normalized form of 'f(g, h, tau) is proportional to J if and only if g = h = 1' (the coefficients of f(1, 1, tau) match those of J).
-- source:
--   Wikipedia, Monstrous moonshine (section Generalized moonshine) and List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/Monstrous_moonshine , https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
Generalized moonshine — the bookkeeping of Norton's 1987 conjecture, formalized as
concrete numerics (McKay's decompositions, Ogg's supersingular primes) and the
Norton-rule structure.

Source: Wikipedia, *Monstrous moonshine* (section "Generalized moonshine") and
*List of unsolved problems in mathematics* (group theory section),
https://en.wikipedia.org/wiki/Monstrous_moonshine ,
https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics .  Exact source
statements:

The open problem, verbatim from the list: "Does generalized moonshine exist?"

"Conway and Norton suggested in their 1979 paper that perhaps moonshine is not limited
to the monster, but that similar phenomena may be found for other groups."  "In 1987,
Norton combined Queen's results with his own computations to formulate the Generalized
Moonshine conjecture.  This conjecture asserts that there is a rule that assigns to each
element g of the monster, a graded vector space V(g), and to each commuting pair of
elements (g, h) a holomorphic function f(g, h, \u03c4) on the upper half-plane, such that:"
"Each V(g) is a graded projective representation of the centralizer of g in M."
"Each f(g, h, \u03c4) is invariant under simultaneous conjugation of g and h in M, up to a
scalar ambiguity."  "f(g, h, \u03c4) is proportional to J if and only if g = h = 1."
"This is a generalization of the Conway\u2013Norton conjecture, because Borcherds's theorem
concerns the case where g is set to the identity."

McKay's observation: "The J-invariant is J(\u03c4)=1q+744+196884q+21493760q2+864299970q3+
20245856256q4+\u22ef" with "r\u2099 = 1, 196883, 21296876, 842609326, 18538750076, 19360062527,
293553734298, ..." the dimensions of irreducible representations of the monster group,
and the decompositions "1=r1", "196884=r1+r2", "21493760=r1+r2+r3",
"864299970=2r1+2r2+r3+r4", "20245856256=3r1+3r2+r3+2r4+r5=2r1+3r2+2r3+r4+r6",
"333202640600=5r1+5r2+2r3+3r4+2r5+r7=4r1+5r2+3r3+2r4+r5+r6+r7".  "McKay viewed this as
evidence that there is a naturally occurring infinite-dimensional graded representation
of M, whose graded dimension is given by the coefficients of J, and whose lower-weight
pieces decompose into irreducible representations as above."

Ogg's observation: "the Riemann surface resulting from taking the quotient of the
hyperbolic plane by \u03930(p)+ has genus zero exactly for p = 2, 3, 5, 7, 11, 13, 17, 19, 23,
29, 31, 41, 47, 59 or 71"; "he noticed that these were precisely the prime factors of
the group's size".

Physics: "They interpreted the vector spaces V(g) as twisted sectors of a conformal
field theory with monster symmetry, and interpreted the functions f(g, h, \u03c4) as genus
one partition functions, where one forms a torus by gluing along twisted boundary
conditions."

Scope (disclosed): the framework formalizes the numerical and structural bookkeeping of
the conjecture \u2014 the J-coefficients and their McKay decompositions into monster
irreducible dimensions, the order of the monster group and the fifteen supersingular
primes, the class-function property of McKay\u2013Thompson series, and the Norton-rule
structure with the reduction to the Conway\u2013Norton (McKay\u2013Thompson) level.  Simplifications
disclosed: the scalar ambiguity of simultaneous-conjugation invariance is carried by an
explicit scalar function rho; "f(g, h, \u03c4) is proportional to J" is taken as equality of
the normalized q-expansion coefficients; the graded projective representation structure
of V(g) and the centralizer action are carried by the graded-dimension bookkeeping.  Out
of scope: the Hauptmodul property of the functions f(g, h, \u03c4) and the genus-zero
theory of the groups \u03930(p)+, the SL2(\ud835\udc19) proportionality law, vertex operator algebras
and the moonshine module V\u266e, Borcherds's proof, twisted sectors of conformal field
theory, and the existence question itself for the monster group (which is the open
problem the mission is named after).
-/

namespace GM

/-- The order of the monster group, in prime factorization: "the conjectural order of
the monster group" whose prime factors "were precisely the prime factors of the group's
size" noticed by Ogg. -/
def monsterOrder : ℕ :=
  2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3
    * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71

/-- The fifteen supersingular primes: "the Riemann surface resulting from taking the
quotient of the hyperbolic plane by \u03930(p)+ has genus zero exactly for p = 2, 3, 5, 7, 11,
13, 17, 19, 23, 29, 31, 41, 47, 59 or 71.  These 15 primes are now known as the
supersingular primes". -/
def supersingularPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]

/-- The q-expansion coefficients of the J-invariant, indexed from the constant term:
"J(\u03c4)=1q+744+196884q+21493760q2+864299970q3+20245856256q4+\u22ef" (the leading 1/q term
not carried by the indexing). -/
def jCoeff : ℕ → ℚ
  | 0 => 744
  | 1 => 196884
  | 2 => 21493760
  | 3 => 864299970
  | 4 => 20245856256
  | 5 => 333202640600
  | _ => 0

/-- The dimensions of the first seven irreducible representations of the monster
group: "r\u2099 = 1, 196883, 21296876, 842609326, 18538750076, 19360062527, 293553734298, ...". -/
def monsterIrreducibleDims : List ℕ :=
  [1, 196883, 21296876, 842609326, 18538750076, 19360062527, 293553734298]

/-- A McKay\u2013Thompson assignment on a group G: a graded trace series assigned to each
element, invariant under conjugation \u2014 "the graded traces of nontrivial elements g of M
on such a representation may be interesting as well", which "appeared to be the
expansions of Hauptmoduln" and are class functions of g. -/
structure McKayThompsonAssignment (G : Type) [Group G] where
  T : G → ℕ → ℚ
  hconj : ∀ (g k : G) (n : ℕ), T (k * g * k⁻¹) n = T g n

/-- Norton's 1987 generalized moonshine rule: "a rule that assigns to each element g of
the monster, a graded vector space V(g), and to each commuting pair of elements (g, h)
a holomorphic function f(g, h, \u03c4) on the upper half-plane".  Formalized at the level of
the graded-dimension and q-expansion bookkeeping: Vdim is the graded dimension of V(g);
fcoef the q-expansion coefficients of f(g, h, \u03c4); rho the scalar of the "simultaneous
conjugation ... up to a scalar ambiguity" invariance; hJ the normalized form of
"f(g, h, \u03c4) is proportional to J if and only if g = h = 1" (the coefficient data of
f(1, 1, \u03c4) match those of J). -/
structure NortonRule (G : Type) [Group G] where
  Vdim : G → ℕ → ℤ
  fcoef : G → G → ℕ → ℚ
  rho : G → G → G → ℚ
  hVconj : ∀ (g k : G) (n : ℕ), Vdim (k * g * k⁻¹) n = Vdim g n
  hfconj : ∀ (g h k : G) (n : ℕ), fcoef (k * g * k⁻¹) (k * h * k⁻¹) n = rho g h k * fcoef g h n
  hJ : ∀ n : ℕ, fcoef 1 1 (n + 1) = jCoeff n

end GM


