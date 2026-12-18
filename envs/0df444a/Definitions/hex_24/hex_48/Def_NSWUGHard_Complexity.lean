-- Prove2me | Definitions.hex_24.hex_48.Def_NSWUGHard_Complexity
-- name    : NSWUGHard_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:48.61154+00:00
-- url     : https://prove2.me/theorems/2448bf4f-1e9e-5e8f-8855-dd220b855b18
-- title:
--   Binary encodings and NP-hardness of promise problems
-- statement:
--   Natural numbers are written in self-delimiting binary (each bit $b$ as the pair $1b$, then a terminating $0$), integers as a sign bit followed by the absolute value, rationals as numerator and denominator in lowest terms. A promise problem $(\mathrm{YES},\mathrm{NO})$ over binary strings is NP-hard if for every finite nonempty alphabet and every language $L\in\mathrm{NP}$ over it there is a polynomial-time computable map $f$ with $f(x)\in\mathrm{YES}$ for $x\in L$ and $f(x)\in\mathrm{NO}$ for $x\notin L$ (Karp reductions). NP and polynomial-time computability are the published `CookPvsNP` definitions (one-tape Turing machines).
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, pp. 8, 13-14 (PDF 8, 13-14): "NP-hard to distinguish", rational values with polynomially bounded numerators and denominators

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

noncomputable section
open Classical

namespace NSWUGHard

/-- Self-delimiting binary code of a natural number: each bit `b` of `k` (least significant
first, `Nat.bits`) is written `true, b`, and the code ends with `false`. Its length is
`2·⌈log₂(k+1)⌉ + 1`, and a concatenation of such codes is uniquely decodable. -/
def encNat (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [true, b]) ++ [false]

/-- Binary code of an integer: its sign bit, then the code of its absolute value. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- Binary code of a rational number: numerator and denominator in lowest terms
(arXiv:2605.27098v2, p. 14: instance values are "rational values with a polynomially bounded
numerator and denominator", i.e. rationals written in binary). -/
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

/-- **NP-hardness of a promise problem** ("it is NP-hard to distinguish between …",
arXiv:2605.27098v2, Conjecture 2.1 and Theorem 4.1, pp. 8, 13): for every finite nonempty
alphabet `Sym` and every language `L ∈ NP` over `Sym`, a polynomial-time computable map `f`
sends every member of `L` into `YES` and every non-member into `NO` (Karp reductions). NP,
polynomial-time computability and the machine model are the published `CookPvsNP` definitions
(one-tape Turing machines). -/
def PromiseNPHard (YES NO : Set (List Bool)) : Prop :=
  ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym] (L : CookPvsNP.Lang Sym), L ∈ CookPvsNP.NP Sym →
    ∃ f : List Sym → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ x, (x ∈ L → f x ∈ YES) ∧ (x ∉ L → f x ∈ NO)

end NSWUGHard


