-- Prove2me | Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
-- name    : WindTurbineReversalV2_8K2RSY
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T19:59:25.997484+00:00
-- url     : https://prove2.me/theorems/ba357e01-4d31-5124-9b55-6e3600118280
-- title:
--   Core Lean 4 Definitions for Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WindTurbineReversalV2.lean` ([AIRR.SCIENCE record `ARR-2026-76FTWW50T38K2RSY`](https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean (definitions)

/-
  WindTurbineReversalV2.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization
  for AIRR Record ARR-2026-76FTWW50T38K2RSY v2:
    "Exact Distributional Envelopes, Scarf Second-Moment Curvature Bounds, Knot-Aligned
     Refinement, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals"

  Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

namespace WindTurbineReversalV2

/-! ## Section 1: Exact Rational Type `Q` and Pure-Core Integer Helpers -/

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def iabs (x : Int) : Int := if 0 ≤ x then x else -x
def ipos (x : Int) : Int := if 0 ≤ x then x else 0

/-! ## Section 2: Finite Discrete Distributions & Weighted Cauchy-Schwarz -/

/-- Sum of `w i * f i` for `i = 0, ..., n - 1` (unnormalized discrete expectation). -/
def wSum (w f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => wSum w f n + w n * f n

/-- Total weight `W = ∑_{i<n} w i`. -/
def totW (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => totW w n + w n

/-! ## Section 3: Theorem 1 — Exact Hinge-Basis / Stop-Loss Recovery & Convex-Order Contraction -/

def hingeSum (knots jumps : Nat → Int) (v : Int) : Nat → Int
  | 0 => 0
  | m + 1 => hingeSum knots jumps v m + jumps m * ipos (v - knots m)

def hingeEval (d0 s0 : Int) (knots jumps : Nat → Int) (m : Nat) (v : Int) : Int :=
  d0 + s0 * v + hingeSum knots jumps v m

/-! ## Section 4: Theorem 2 — Exact Edmundson-Madansky & Scarf-Gallego-Moon Second-Moment Bounds -/

/-! ## Section 5: Theorem 3 — Richter-Rogosinski 2-Point Envelopes & Reversal-Immunity Criterion -/

/-- Concatenation of two discrete sequences of lengths `n1` and `n2`. -/
def concatSeq (f1 f2 : Nat → Int) (n1 : Nat) : Nat → Int :=
  fun i => if i < n1 then f1 i else f2 (i - n1)

/-! ## Section 6: Exact Continuum Quadratic Moment Duality (Polynomial Dominance & Discriminant Criteria) -/

/-! ## Section 7: Exact Rational Certification of 37-Site Census & Continuum Moment Duality (Zero Axioms)
    Trust boundary: the exact `Q` literals below are produced by the AST-audited zero-float
    Python verifier `verify_wind_v2.py` directly from the SHA-256-pinned NREL SAM datasets and
    quadratic moment certificates; Lean 4 machine-checks all derived inequalities with zero axioms. -/

def qNdExact   : Q := ⟨-2925229229, 219000000, by decide⟩
def qNdPlug    : Q := ⟨371655833, 21900000, by decide⟩
def qNdHullLo  : Q := ⟨-1237220642610551, 25256649500000, by decide⟩
def qNdHullHi  : Q := ⟨223224160444114691, 11375040127500000, by decide⟩
def qNdDualLb  : Q := ⟨-3933145683480339756675191180241789239, 124903333186024244197605367680000000, by decide⟩
def qNdPrimLb  : Q := ⟨-6910385746070934653287, 219453872606718750000, by decide⟩
def qNdPrimUb  : Q := ⟨369309026317337705562476417, 28327836133007680500000000, by decide⟩
def qNdDualUb  : Q := ⟨19578439119098550311915577808986883433688751, 1500703426680256454041783771753559400000000, by decide⟩

def qMnExact   : Q := ⟨-1449867491, 109500000, by decide⟩
def qMnPlug    : Q := ⟨1647605461, 109500000, by decide⟩
def qMnHullLo  : Q := ⟨-2573906510660009, 54421938000000, by decide⟩
def qMnHullHi  : Q := ⟨11252461627698613, 615079430625000, by decide⟩
def qMnDualLb  : Q := ⟨-792417154355906925162332054911, 26214731930026450644570000000, by decide⟩
def qMnPrimLb  : Q := ⟨-203287797238431238730188547, 6725172693365819550000000, by decide⟩
def qMnPrimUb  : Q := ⟨349361003142863949740945917, 34175288541214878750000000, by decide⟩
def qMnDualUb  : Q := ⟨19512888256478228009985744446131321, 1907288693834224022137803859375000, by decide⟩

end WindTurbineReversalV2


