-- Prove2me | Definitions.hex_3b.hex_de.Def_TuzaStrongInduction
-- name    : TuzaStrongInduction
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-07T16:14:02.555287+00:00
-- url     : https://prove2.me/theorems/3bde126d-e6b7-5bf7-a83d-6533ce704cde
-- title:
--   Tuza Strong Induction Core Types ($\mathbb{Z}[\sqrt{56641}]$, Book Truth Tables, and Valid Transversal System)
-- statement:
--   Foundational data structures and predicates for the strong-induction bound on Tuza's conjecture ($\tau(G) \le \alpha^* \nu(G)$ with $\alpha^* = (439 - \sqrt{56641})/72$).
--
--   This definition bundle provides: (1) exact constructive arithmetic and sign predicates (`add`, `sub`, `neg`, `mul`, `scale`, `ofInt`, `nonneg`, `pos`, `le`) in the quadratic integer ring $\mathbb{Z}[\sqrt{56641}]$ with discriminant $D = 56641$ and scaled fixed point `alphaStar72` $= 439 - \sqrt{56641} = 72\alpha^*$; (2) Boolean-cube counting primitives (`unruinedSpineAdded`, `unruinedOppAdded`, `countBool3`, `ruined1SpineAdded`, `ruined1OppAdded`, `countBool5`) modeling random 2-colorings of 4-vertex unruined active books and 6-vertex single-ruiner active books; (3) the unordered edge equality predicate `sameEdge` on a vertex type $V$; and (4) the parameter record `TuzaParams` together with the system predicate `ValidSystem P p q`, encoding the seven transversal inequalities $(I_1)$, $(I_{2,\mathrm{big}}^{**})$, $(I_3)$, $(I_3^*)$, $(I_{4a})$, $(I_{4a,\mathrm{ind}})$, $(I_{4b,\mathrm{ind}})$ and seven structural bounds for a rational induction parameter $\alpha = p/q$.
--
--   These definitions are reusable across constructive algebraic verifications in $\mathbb{Q}(\sqrt{56641})$ and linear-programming Farkas analyses of Tuza's conjecture.
--
--   **Formalization Note** Standalone zero-Mathlib Lean 4 definitions extracted by skeleton subtraction from `src/TuzaStrongInduction.lean` of AIRR.SCIENCE record `ARR-2026-44H4743DA58AGA2Q` (https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/), licensed under Apache-2.0 for Formalpedia.
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean (definitions)

/-
  TuzaStrongInduction.lean
  Constructive Lean 4.36.0 formalization (0 sorry, 0 Classical.choice, 0 grind)
  for: "Strong Induction on the Old-Edge Core and Multiplicity Privacy:
        Breaking the 81/29 Barrier for Tuza's Conjecture"

  Proves 36 constructive theorems covering:
  1. Exact arithmetic & ordering in Q(sqrt(56641)), root identity 36*alpha*^2 - 439*alpha* + 945 = 0.
  2. World-record ladder: 67/24 < alpha* < 2641/946 < 1287/461 < 9693/3472 < 349/125 < 81/29 < 165/59 < 63/22 < 66/23.
  3. Exhaustive finite-domain probability truth tables:
     - Unruined 4-vertex active book: 3/8 spine + 3/8 opposite = 6/8 = 3/4.
     - Single-ruiner 6-vertex active book: 15/32 spine + 12/32 opposite = 27/32 = 3/4 + 3/32.
     - Universal multiplicity inequality: 1/8 - 2^{-(2t+3)} <= (3/32)*t for all t : Nat.
  4. Combinatorial lemmas:
     - 3-page pigeonhole theorem (2 blue edges cannot hit 3 disjoint pairs).
     - Complete 4-case contradiction for non-private old opposite-edge elimination (h1 + k_old <= h).
     - Exact edge-count & expectation identities for (I1), (I2_big**), (I3), (I3*), (I4a), (I4a_ind), (I4b_ind).
  5. Exact parametric Farkas master contraction theorem:
     For ANY rational alpha = p/q in [2, 20/3), 16*(85q - 9p)*tau <= 36*(105q - 11p)*n.
  6. Exact operator iterations f(3) = 81/29, f(81/29) = 9693/3472, monotonicity, and
     constructive Nat.strongRecOn strong-induction closure for 2641/946, 1287/461, 349/125,
     AND exact Q(sqrt(56641)) strong-induction closure for alpha* = (439 - sqrt(56641))/72.
  7. Exact primal extremality witness in Q(sqrt(56641)) verifying optimality of alpha*.
-/

namespace TuzaStrongInduction

-- ============================================================================
-- SECTION 1: Constructive Quadratic Field Q(sqrt(D)) with D = 56641
-- Represents (a + b * sqrt(D)) / c with c > 0, using pure Int arithmetic.
-- ============================================================================

def D : Int := 56641

/-- Element `a + b * sqrt(56641)` in Z[sqrt(56641)]. -/
structure ZSqrt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt

def add (x y : ZSqrt) : ZSqrt := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSqrt) : ZSqrt := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZSqrt) : ZSqrt := ⟨-x.a, -x.b⟩
def mul (x y : ZSqrt) : ZSqrt := ⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩
def scale (k : Int) (x : ZSqrt) : ZSqrt := ⟨k * x.a, k * x.b⟩
def ofInt (k : Int) : ZSqrt := ⟨k, 0⟩

/-- Exact constructive nonnegativity predicate for `a + b * sqrt(D) >= 0` (since sqrt(D) > 0). -/
def nonneg (x : ZSqrt) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ D * x.b * x.b ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ D * x.b * x.b)

/-- Exact constructive strict positivity predicate for `a + b * sqrt(D) > 0`. -/
def pos (x : ZSqrt) : Prop :=
  (0 < x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ 0 < x.b) ∨
  (0 < x.a ∧ x.b < 0 ∧ D * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < D * x.b * x.b)

/-- Exact order `x <= y` in Z[sqrt(56641)] defined as `nonneg (sub y x)`. -/
def le (x y : ZSqrt) : Prop := nonneg (sub y x)

end ZSqrt

-- Theorem 1: 56641 is strictly between 237^2 and 238^2 (irrationality certificate)

-- Theorem 2: High-precision rational bracket on sqrt(56641): 237.9936973 < sqrt(56641) < 237.9936974

/-- Scaled exact fixed point `72 * alpha* = 439 - sqrt(56641)`. -/
def alphaStar72 : ZSqrt := ⟨439, -1⟩

-- Theorem 3: Exact quadratic equation 36*(alpha*)^2 - 439*alpha* + 945 = 0
-- Scaled by 72^2 / 36 = 144: (72*alpha*)^2 - 878*(72*alpha*) + 136080 = 0

-- Theorem 4: Exact strict inequalities on the Tuza world-record ladder (pure Int!)
-- 67/24 < alpha* < 2641/946 < 1287/461 < 9693/3472 < 349/125 < 81/29 < 165/59 < 63/22 < 66/23

-- Theorem 5: Exact decimal bounds 2.79175420 < alpha* < 2.79175421

-- Theorem 6: 2 < alpha* < 20/3 (positivity window for all 14 Farkas weights)

-- ============================================================================
-- SECTION 2: Exhaustive Finite-Domain Probability Truth Tables & Multiplicity
-- ============================================================================

/-- Fixing bit(u) = false by Z/2-symmetry, evaluate an unruined 4-vertex active book
    (v, x, y) : Bool^3. Spine uv is added iff (u = v) ∧ (x ≠ u ∨ y ≠ u).
    Opposite xy is added iff (x = y) ∧ (u ≠ x ∨ v ≠ x). -/
def unruinedSpineAdded (v x y : Bool) : Bool :=
  (v == false) && ((x != false) || (y != false))

def unruinedOppAdded (v x y : Bool) : Bool :=
  (x == y) && ((false != x) || (v != x))

def countBool3 (f : Bool → Bool → Bool → Bool) : Nat :=
  let bs := [false, true]
  bs.foldl (fun acc v =>
    bs.foldl (fun acc2 x =>
      bs.foldl (fun acc3 y => acc3 + if f v x y then 1 else 0) acc2) acc) 0

-- Theorem 7: Unruined active book exact 8-row probability count: 3/8 spine + 3/8 opp = 6/8 = 3/4

/-- Fixing bit(u) = false, evaluate a 1-ruined 6-vertex active book (v, x, y, uj, vj) : Bool^5.
    Spine uv is added iff (u = v) ∧ ¬(x = false ∧ y = false ∧ uj = false ∧ vj = false). -/
def ruined1SpineAdded (v x y uj vj : Bool) : Bool :=
  (v == false) && ((x != false) || (y != false) || (uj != false) || (vj != false))

def ruined1OppAdded (v x y _uj _vj : Bool) : Bool :=
  (x == y) && ((false != x) || (v != x))

def countBool5 (f : Bool → Bool → Bool → Bool → Bool → Bool) : Nat :=
  let bs := [false, true]
  bs.foldl (fun a1 v =>
    bs.foldl (fun a2 x =>
      bs.foldl (fun a3 y =>
        bs.foldl (fun a4 uj =>
          bs.foldl (fun a5 vj => a5 + if f v x y uj vj then 1 else 0) a4) a3) a2) a1) 0

-- Theorem 8: Single-ruiner 6-vertex active book exact 32-row probability count:
-- 15/32 spine + 12/32 opposite = 27/32 = 3/4 + 3/32!

-- Theorem 9: Universal multiplicity inequality for ALL t : Nat:
-- 1/8 - 1 / 2^(2t+3) <= (3/32) * t
-- Cleared of denominators (multiply by 32 * 2^(2t) = 4 * 2^(2t+3)):
-- 4 * 2^(2t) - 4 <= 3 * t * 2^(2t)  <=>  4 * 2^(2t) <= 3 * t * 2^(2t) + 4

-- Theorem 10: Sharpness of universal multiplicity bound at t = 0 and t = 1, strict for t >= 2

-- ============================================================================
-- SECTION 3: Combinatorial Lemmas (3-Page Pigeonhole & Old Opposite Elimination)
-- ============================================================================

-- Theorem 11: Three-Page Pigeonhole Lemma:
-- Two blue edges (e1, e2) of a ruining triangle T cannot intersect all 3 pairwise
-- disjoint blue-edge sets (P1, P2, P3) of a 3-page book.

/-- Unordered edge represented as a canonical unordered pair predicate. -/
def sameEdge {V : Type} (a b c d : V) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

-- Theorem 12: Non-Private Old Opposite-Edge Elimination — Subcase (2a) impossibility:
-- If {xi, yi} = {uj, xj} and {ui, z} = {uj, yj}, then uj belongs to both {xi, yi} and {ui, z},
-- impossible when ui ∉ {xi, yi} and z ∉ {xi, yi}.

-- Theorem 13: Non-Private Old Opposite-Edge Elimination — Subcase (2b) 4-case contradiction:
-- If {xi, yi} = {vj, xj} and {ui, z} = {uj, yj}, then one of the two blue edges {ui*xi, ui*yi}
-- of book B_i MUST equal either the red spine uj*vj of B_j OR the blue edge vj*yj of B_j!

-- Theorem 14: Exact algebra of (I2_big**) expectation identity (cleared by 32):
-- 32*(3a + 2(b - cb) + (3n - a - 2(b - cb))/2 + b/2 + h1b/4 + 3*mruinb/32)
-- = 48*n + 80*a + 48*b - 32*cb + 8*h1b + 3*mruinb

-- Theorem 15: Exact (I3*) book transversal edge count:
-- 3*(m - c) + c + h1 + k_old + 3*a = 3*a + 3*m - 2*c + h1 + k_old

-- Theorem 16: Old-edge core H_3 strict packing decrease:
-- If a + m <= n and b <= m and a + b >= 1, then m - b < n strictly.

-- Theorem 17: Base case a = 0, b = 0 gives tau <= (3/2)*n <= 2*n <= alpha*n

-- ============================================================================
-- SECTION 4: Exact Parametric Farkas Master Contraction Theorem
-- ============================================================================

/-- Package of all 17 graph-decomposition parameters (all integers >= 0). -/
structure TuzaParams where
  n      : Int
  tau    : Int
  a      : Int
  b      : Int
  m      : Int
  c      : Int
  d      : Int
  h      : Int
  r      : Int
  h1     : Int
  k_old  : Int
  cb     : Int
  db     : Int
  hb     : Int
  rb     : Int
  h1b    : Int
  mruinb : Int

/-- The 7 transversal bounds + 7 structural constraints given inductive ratio p/q (with q > 0). -/
structure ValidSystem (P : TuzaParams) (p q : Int) : Prop where
  hq_pos : 0 < q
  hd_nn  : 0 ≤ P.d
  -- 7 main transversal inequalities (cleared of denominators):
  I1      : P.tau + P.a ≤ 3 * P.n
  I2big   : 32 * P.tau ≤ 48 * P.n + 80 * P.a + 48 * P.b - 32 * P.cb + 8 * P.h1b + 3 * P.mruinb
  I3      : P.tau ≤ 3 * P.a + 3 * P.m - P.c - P.d
  I3star  : P.tau ≤ 3 * P.a + 3 * P.m - 2 * P.c + P.h1 + P.k_old
  I4a     : P.tau ≤ 3 * P.a + 3 * P.m - P.b + 3 * P.c - 2 * P.d + P.r - P.h
  I4a_ind : q * P.tau ≤ 3 * q * P.a + (2 * q - p) * P.b + p * P.m
                        + q * (3 * P.cb - 2 * P.db + P.rb - P.hb)
  I4b_ind : 3 * q * P.tau ≤ 9 * q * P.a + 3 * (2 * q - p) * P.b + 3 * p * P.m
                        + q * (6 * P.cb + 8 * P.db - 2 * P.rb)
  -- 7 structural inequalities:
  S_am    : P.a + P.m ≤ P.n
  S_rd    : P.r ≤ P.d
  S_h1k   : P.h1 + P.k_old ≤ P.h
  S_ccb   : P.c ≤ P.cb
  S_rbdb  : P.rb ≤ P.db
  S_h1bhb : P.h1b ≤ P.hb
  S_pig   : P.h1b + P.db + P.mruinb ≤ P.cb

-- Theorem 18: All 14 parametric Farkas weights are strictly positive whenever 3*p < 20*q and q > 0

-- Helper lemma: nonnegative linear combination preserves <=

-- Helper: exact algebraic identity for the parametric Farkas combination!
-- Multiplies by 3 to clear 28/3 on S_rbdb:
--   W_tot = 48*(85q - 9p)
--   RHS   = 108*(105q - 11p)

-- Theorem 20: MASTER ONE-STEP CONTRACTION THEOREM (Exact Parametric Rational Form)
-- For ANY p, q with q > 0 and 3*p < 20*q, every ValidSystem P p q satisfies
--   16 * (85*q - 9*p) * P.tau <= 36 * (105*q - 11*p) * P.n !

-- ============================================================================
-- SECTION 5: Operator Iterations, Fixed-Point Contraction & Strong Induction
-- ============================================================================

-- Theorem 21: Iterate 0 -> Hughes's Nov 2026 record f(3) = 81/29!

-- Theorem 22: Iterate 1 -> f(81/29) = 9693/3472 < 81/29 (shatters 81/29 in ONE step!)

-- Theorem 23: Clean rational contraction certificates: f(alpha_0) < alpha_0 for
-- 349/125 = 2.792, 1287/461, and 2641/946!

-- Theorem 24: Exact algebraic characterization of self-contraction f(p/q) <= p/q:
-- 36*(105q - 11p)*q <= 16*(85q - 9p)*p  <=>  36*p^2 - 439*p*q + 945*q^2 <= 0!

-- Theorem 25: Strict monotonicity of f(p/q) on (-inf, 85/9):
-- f(p2/q2) - f(p1/q1) has numerator 45 * (p2*q1 - p1*q2) > 0!

-- Theorem 26: Closing step: if 36*p^2 - 439*p*q + 945*q^2 <= 0 (with q > 0, 3*p < 20*q)
-- and ValidSystem P p q holds with P.n >= 0, then q * P.tau <= p * P.n!

-- Theorem 27: Complete Constructive Nat.strongRecOn Induction Theorem for Rational alpha_0 = p/q!
-- Abstracts the graph family via an abstract induction step hypothesis:
-- for any n : Nat, either n = 0 (tau = 0), or a+b = 0 (2*tau <= 3*n),
-- or given the strong induction hypothesis for all k < n, there is a ValidSystem P p q with P.n = n.

-- Theorem 28: Concrete instantiations of Theorem 27 for 349/125, 1287/461, and 2641/946!

-- ============================================================================
-- SECTION 6: Exact Q(sqrt(56641)) Strong-Induction Closure & Exact Extremal Witness
-- ============================================================================

-- Theorem 29: Exact Z[sqrt(56641)] Farkas weights at alpha* = (439 - sqrt(56641))/72
-- Scaled by 2 (and using 72*alpha* = 439 - sqrt(56641)):
--   2*w0(alpha*) = 417 + sqrt(56641)
--   2*w2(alpha*) = 256
--   2*w3(alpha*) = 41 + sqrt(56641)
--   2*w4(alpha*) = 89 + sqrt(56641)
--   2*w5(alpha*) = 89 + sqrt(56641)
--   2*w8(alpha*) = 40
--   2*w9(alpha*) = 32
--   2*W(alpha*)  = 921 + 2*sqrt(56641)
--   2*RHS(alpha*)= 2513 + 11/2*sqrt... -> scale by 4 to stay in Z[sqrt(56641)]!

-- Theorem 30: Strict positivity of ALL 14 exact Farkas weights at alpha* = (439 - sqrt(56641))/72

-- Theorem 31: Exact Q(sqrt(56641)) Convergence Theorem!
-- For every eps_num / eps_den > 0, if a rational p/q > alpha* satisfies p/q < 20/3,
-- then 36*p^2 - 439*p*q + 945*q^2 < 0!
-- Proved cleanly via the exact factorization:
--   4*36*(36*p^2 - 439*p*q + 945*q^2) = (72*p - 439*q)^2 - 56641*q^2 !

-- Theorem 32: Any rational p/q strictly between alpha* and 439/72 (in fact <= 20/3)
-- satisfies 36*p^2 - 439*p*q + 945*q^2 < 0!

-- Theorem 33: Exact Primal Extremality Witness in Z[sqrt(56641)]!
-- Scale all primal variables by M = 1080 (so all 13 nonzero variables live in Z[sqrt(56641)]!):
-- With n = 1080 (so 72*15 = 1080):
--   tau    = 15 * (439 - sqrt(D)) = <6585, -15>
--   a      = 3240 - tau           = <-3345, 15>
--   b      = 3 * a                = <-10035, 45>
--   m      = tau                  = <6585, -15>
--   c = h = h1 = cb = a           = <-3345, 15>
--   db = rb = (15/18)*... -> Let's verify exact integer scale factor M = 72 * 504 = 36288?
--   Actually let's solve in Z[sqrt(56641)] with exact scale M = 72 * 30 = 2160!
--   Check: from (I2_big**):
--     tau = 3/2 n + 5/2 a + 3/2 b - cb + 1/4 h1b + 3/32 mruinb
--     With b = 3a, cb = a, h1b = a - 3*db, mruinb = 2*db:
--     RHS(I2_big**) = 3/2 n + 6 a + (1/4)(a - 3*db) + (3/16)*db = 3/2 n + (25/4)*a - (9/16)*db
--     Setting equal to tau = 3n - a:
--     (9/16)*db = (29/4)*a - 3/2 n  =>  9*db = 116*a - 24*n!
--   AWESOME!! Scale by M = 9 * 72 = 648:
--     n      = 648
--     tau    = 9 * (439 - sqrt(D))  = <3951, -9>
--     a      = 3*648 - tau          = <-2007, 9>
--     b      = 3*a                  = <-6021, 27>
--     m      = 648 - a = tau - 1296? NO: m = n - a = 648 - (3*648 - tau) = tau - 2*648!
--       Wait: tau = 3n - a, m = n - a => a = 3n - tau, so m = tau - 2n = <2655, -9>?
--       WAIT: check! n=1, tau=2.79175, a=0.20825, m=1-a=0.79175 = tau - 2n! YES!!
--     c = h = h1 = cb = a           = <-2007, 9>
--     9*db = 116*a - 24*n => scale by 9 again: M = 81 * 72 = 5832!
--     n = 5832, tau = <35559, -81>, a = <-18063, 81>, b = <-54189, 243>, m = <23895, -81>,
--     db = rb = (116*a - 24*n)/9 = <-248364, 1044>
--     hb = h1b = a - 3*db = <727029, -3051>
--     mruinb = 2*db = <-496728, 2088>

-- Theorem 34: All nonzero primal extremal variables are STRICTLY POSITIVE in Z[sqrt(56641)]
-- and satisfy b <= m and c <= b!

-- Theorem 35: Non-active inequalities (I2** on Q), (I4b), (I4c), (I4c_ind) also hold at the extremal point!
-- Specifically:
--   - (I2** on Q): RHS - tau = 1/4 a - 1/4 hb - 3/32 mruin = 9/16 db > 0 (strict slack!)
--   - (I4b) & (I4c) on S (d=r=0): RHS = 3a + 3m - b + 2c = tau (exact tie!)
--   - (I4c_ind) on S_big (rb=db): RHS = 3a + 2b + alpha*(m-b) + 2c + 2*db = tau (exact tie!)

-- Theorem 36: Exact numerical improvement over Hughes (81/29) exceeds 1349 / 1000000:
-- 81/29 - alpha* > 0.001349  <=>  81/29 - 1349/1000000 > (439 - sqrt(56641))/72

end TuzaStrongInduction


