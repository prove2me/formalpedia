-- Prove2me | Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
-- name    : CutRankHarsanyiExt_94TSDS
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T11:55:08.7853+00:00
-- url     : https://prove2.me/theorems/ebcb6fd5-777d-5bc7-aa45-c1caa35d72f0
-- title:
--   Core Lean 4 Definitions for Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Ha
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions** (`ARR-2026-7PV9NXE7YA94TSDS`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/CutRankHarsanyiExt.lean` ([AIRR.SCIENCE record `ARR-2026-7PV9NXE7YA94TSDS`](https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean (definitions)

/-
  CutRankHarsanyiExt.lean
  Zero-dependency Lean 4.36.0 formalization for OV-48 (ARR-2026-7PV9NXE7YA94TSDS),
  extending and sharpening arXiv:2611.41712 (Oguzhan Katar, "Cut Rank of Coalitional
  Value Tensors Counts Cross-Cut Harsanyi Interactions") with complete resolutions of
  Open Problems 1, 2, and 3 plus original Master Two-Sided Majorization and exact
  golden-ratio exponential-base theorems:

    1. interlacing_lower_convex_decomp:
       Entrywise dominance p_k >= q_k yields nonnegative residual Delta = p - q summing to S - G.
    2. left_stack_majorizes_p (NEW OV-48):
       Proves ALL prefix-sum inequalities for p^{max}(q) = (q_1 + S - G, q_2, ...) >=_maj p.
    3. shift_one_chain_majorization (NEW OV-48):
       Proves BOTH prefix-sum inequalities for any single shift-1 interlaced chain
       x_1 >= y_1 >= x_2 >= y_2 >= ... >= x_m >= y_m >= 0, certifying (x, 0) >=_maj (y, d)
       (the core lemma behind odd/even splitting p >=_maj (q, (1-gamma)/2, (1-gamma)/2)!).
    4. interlacing_upper_tail_decomp:
       Shifted interlacing q_k >= p_{k+2} tail residual s = q - p_tail summing to G - t.
    5. spectral_p1_upper_and_quad_bound:
       Top-eigenvalue bound p_1 <= S - (G - q_1) and exact quadratic majorization identity.
    6. interlacing_sumSq_superadd:
       Entrywise superadditivity sumSq(p) >= sumSq(q) + sumSq(p - q).
    7. degree_k_uniform_ln3_ceiling:
       For rho_k >= 1 and kappa_k <= rho_k + 2, kappa_k <= 3 * rho_k.
    8. shapley_Mx_det_and_trace_bound:
       det(M(x)) = 1 and tr(M(x)^T M(x)) = 3 - 2*x*(1-x) <= 3 for all rational x in [0, 1].
    9. golden_ratio_sv_projection_identities (NEW OV-48):
       Exact Z[phi] arithmetic (no vacuous hypotheses!) proving for u = (phi, -1),
       v = (1, -phi) that s*L_num(x) = (s-r) + (3s-r)*phi, s*B_num(x) = -r + (s-r)*phi,
       s*(L_num - 2*B_num) = (s+r)*phi^2, and s*(L_num + 2*B_num) = (s-r)*(1+5*phi) + 2r*(phi-1),
       certifying |B(x)| <= L(x)/2 pointwise on [0, 1] and exact optimal exponential base phi!
   10. shapley_forward_exponential_ratio:
       Parity-product identity 2^N * 2^N = 4^N (forward lower bound 2^(N/2)).
   11. open_problems_exact_certificates (0-axiom):
       Exact ln(3) attainment at gamma = 1/3, super-exponential Bernoulli bounds at N=16,18,20,
       and exact rational attainment of p^{max} and p^{min} majorization endpoints.
   12. gauss_legendre_degree_exactness (NEW OV-48):
       q = (N + 2) / 2 satisfies N <= 2*q - 1 for every N >= 1 (exact quadrature on M(x)^{\otimes N}).

  Strict zero-Classical.choice discipline (verified via #print axioms).
-/

namespace CutRankHarsanyiExt

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def takeSum : Nat → List Int → Int
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => x + takeSum k xs

def Dom : List Int → List Int → Prop
  | [], [] => True
  | a :: as, b :: bs => b ≤ a ∧ Dom as bs
  | _, _ => False

def subList : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a - b) :: subList as bs

def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

/-- Single shift-1 interlaced chain: x_1 >= y_1 >= x_2 >= y_2 >= ... >= x_m >= y_m >= 0. -/
def ChainInterlace : List Int → List Int → Prop
  | [], [] => True
  | [x], [y] => 0 ≤ y ∧ y ≤ x
  | x1 :: x2 :: xs, y1 :: y2 :: ys =>
      y1 ≤ x1 ∧ x2 ≤ y1 ∧ ChainInterlace (x2 :: xs) (y2 :: ys)
  | _, _ => False

/-- Exact quadratic integer ring Z[phi] = Int x Int representing a + b*phi (phi^2 = phi + 1). -/
structure ZPhi where
  a : Int
  b : Int

def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def ZPhi.mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def ZPhi.scale (c : Int) (x : ZPhi) : ZPhi := ⟨c * x.a, c * x.b⟩

end CutRankHarsanyiExt


