-- Prove2me | Definitions.hex_83.hex_a6.Def_AutobidInapprox_Complexity
-- name    : AutobidInapprox_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:48:49.870296+00:00
-- url     : https://prove2.me/theorems/83a6ffd3-7dba-51d3-a19f-59cfc1eb5814
-- title:
--   Binary encodings and NP-hardness of promise problems
-- statement:
--   Natural numbers are written in self-delimiting binary (each bit $b$ as $1b$, then $0$), integers as a sign bit and the absolute value, rationals as numerator and denominator in lowest terms. A promise problem $(\mathrm{YES},\mathrm{NO})$ over binary strings is **NP-hard** if for every finite nonempty alphabet and every language $L\in\mathrm{NP}$ over it there is a polynomial-time computable $f$ with $f(x)\in\mathrm{YES}$ for $x\in L$ and $f(x)\in\mathrm{NO}$ for $x\notin L$. NP and polynomial-time computability are the published `CookPvsNP` definitions (one-tape Turing machines).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Sections 3-4, pp. 10-22 (PDF 12-24)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

noncomputable section
open Classical

namespace AutobidInapprox

/-- Self-delimiting binary code of a natural number: each bit `b` of `k` (least significant first,
`Nat.bits`) is written `true, b`, and the code ends with `false`. A concatenation of such codes is
uniquely decodable. -/
def encNat (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [true, b]) ++ [false]

/-- Binary code of an integer: its sign bit, then the code of its absolute value. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- Binary code of a rational number: numerator and denominator in lowest terms. -/
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

/-- **NP-hardness of a promise problem** `(YES, NO)` over binary strings (arXiv:2602.09110v1,
Sections 3-4: "it is NP-hard to compute / to decide"): for every finite nonempty alphabet `Sym` and
every language `L ∈ NP` over `Sym`, a polynomial-time computable map `f` sends every member of `L`
into `YES` and every non-member into `NO` (Karp reductions). NP, polynomial-time computability and
the machine model (one-tape Turing machines) are the published `CookPvsNP` definitions. -/
def PromiseNPHard (YES NO : Set (List Bool)) : Prop :=
  ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym] (L : CookPvsNP.Lang Sym), L ∈ CookPvsNP.NP Sym →
    ∃ f : List Sym → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ x, (x ∈ L → f x ∈ YES) ∧ (x ∉ L → f x ∈ NO)

end AutobidInapprox


