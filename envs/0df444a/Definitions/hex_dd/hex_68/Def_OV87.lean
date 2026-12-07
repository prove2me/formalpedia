-- Prove2me | Definitions.hex_dd.hex_68.Def_OV87
-- name    : OV87
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-07T18:25:28.889359+00:00
-- url     : https://prove2.me/theorems/dd686352-1a81-5c8f-a7b2-03220b8d4df2
-- title:
--   $\mathrm{PG}(3,2)$ Incidence Graph, Complement, Flag-Cut, and Cubic Rigidity Bitmask Definitions
-- statement:
--   Exact bitmask and combinatorial definitions for the point–hyperplane incidence graph $I(\mathrm{PG}(3,2))$ (30 vertices, 105 edges, 7-regular) and its bipartite complement $\overline{I}(\mathrm{PG}(3,2))$ (8-regular), together with the 13-edge flag cut and refined closure checkers used to attain Hartnell–Rall's universal $2\Delta - 1$ bondage bound at $\Delta = 7$.
--
--   Includes `pg32Inc`, `pg32Comp`, bitmask row encoders `incMask`/`compMask`, the 35 projective lines `projLines`, bipartite domination predicates `dominatesBip`/`hasSmallMiss`, the 13-edge flag cut `cut13A`/`cut13B`/`no4DomAfterCut13`, complement domination checker `no5DomCompPG32`, and cubic rigidity checker `refinedClosedAt`.
--
--   **Formalization Note** Standalone zero-Mathlib Lean 4 definitions extracted by skeleton subtraction from `lean/OV87PG32BondageAndGlobalMinOrder.lean` (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean (definitions)

/-!
# OV-87: Attaining 2*Delta - 1 at Delta = 7 via I(PG(3,2)), All-d Projective Dichotomy,
# Global Minimum Order n = 14, and All-v >= 17 C4-Free Cubic Rigidity

Zero external imports, zero `sorry`, zero `native_decide`, compiled with
`lean -DwarningAsError=true` under Lean 4.36.0.
All 27 theorems in this file are explicitly audited via `#print axioms`.

Scope of kernel-certified theorems (27/27):
  1. `pg32_regular_7`, `pg32_symmetric`, `pg32_edge_count_105`, `pg32_lines_count_35`,
     `pg32_all_35_lines_dominate_B`:
       I(PG(3,2)) is symmetric 7-regular on 15+15 vertices with 105 edges and 35 projective lines,
       each dominating all 15 hyperplanes.
  2. `pg32_gamma_le_6`, `pg32_no_pair_misses_le_3`, `pg32_vertex_critical_witness`:
       Explicit 6-dominating line-pair, non-existence of (1,4)/(2,3) covers, and explicit
       5-dominating witness of I(PG(3,2)) - 0_A.
  3. `pg32_cut13_has_size_13`, `pg32_flag_cut13_destroys_all_6doms`:
       Deleting the 13 edges incident to the flag (0_A, 11_B) leaves zero 6-dominating sets.
  4. `pg32_comp_regular_8`, `pg32_comp_gamma_le_6`, `pg32_comp_no_dom_5`, `pg32_comp_vertex_critical`:
       The complementary graph comp(I(PG(3,2))) (Delta = 8) satisfies gamma = 6 and
       admits a 5-dominating set of G - 0_A.
  5. `two_mul_le_pow_two`, `two_mul_eq_pow_two_iff`, `pg_comp_rank_dom_lb`,
     `pg_comp_rank_dom_lb_high`, `pg_inc_non_vc_d_ge_4`:
       Universal F_2-rank inequality 2*t <= 2^t (equality iff t in {1, 2}), rank lower bound
       |D_A| + |D_B| >= 2*d for comp(I(PG(d,2))) for ALL d >= 2, and 2^(d-1) >= 8 for d >= 4.
  6. `all_v_ge_19_case1`, `all_v_ge_19_case2a`, `all_v_ge_19_case2b_clean`,
     `all_v_ge_19_case2b_dirty`, `v17_v18_refined_closure`:
       Arithmetic closure inequalities for Theorem 5.1(a) across all v >= 17.
  7. `global_min_order_delta_le_7`, `global_min_order_delta_ge_3`, `world_record_ratios`:
       Analytic Delta in {3,4,5,6,7} restriction on n <= 13 and exact rational ratio comparisons.
-/

namespace OV87

/-! ## Part 1: Bitmask representation of I(PG(3,2)) and comp(I(PG(3,2))) -/

def popcount4 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

def pg32Inc (i j : Nat) : Bool :=
  popcount4 ((i + 1) &&& (j + 1)) % 2 == 0

def pg32Comp (i j : Nat) : Bool :=
  !pg32Inc i j

def maskOfRow (f : Nat → Nat → Bool) (i : Nat) : Nat :=
  let rec go (j acc : Nat) : Nat :=
    match j with
    | 0 => acc
    | k + 1 => go k (if f i k then acc ||| (1 <<< k) else acc)
  go 15 0

def popcount15 (m : Nat) : Nat :=
  let rec go (j acc : Nat) : Nat :=
    match j with
    | 0 => acc
    | k + 1 => go k (acc + ((m >>> k) &&& 1))
  go 15 0

def full15 : Nat := (1 <<< 15) - 1

-- Precomputed row masks for fast kernel reduction
def incMask (i : Nat) : Nat := maskOfRow pg32Inc i
def compMask (i : Nat) : Nat := maskOfRow pg32Comp i

-- All 35 projective lines {i, j, k} with (i+1) ^^^ (j+1) = (k+1) and i < j < k
def projLines : List (Nat × Nat × Nat) :=
  (List.range 15).flatMap fun i =>
    (List.range 15).flatMap fun j =>
      if i < j then
        let k := ((i + 1) ^^^ (j + 1)) - 1
        if j < k && k < 15 then [(i, j, k)] else []
      else []

/-! ## Part 2: Exact domination number gamma(I(PG(3,2))) = 6 -/

def maskBit (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc ||| (1 <<< x)) 0

def coverMask (rowFn : Nat → Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc ||| rowFn x) 0

def dominatesBip (rowA rowB : Nat → Nat) (dA dB : List Nat) : Bool :=
  ((coverMask rowA dA ||| maskBit dB) == full15) &&
  ((coverMask rowB dB ||| maskBit dA) == full15)

-- Explicit 6-dominating set: projective line {0,1,2} in A and dual line {0,1,2} in B

-- Check whether any kA-subset of {0..14} misses at most kB vertices of B (necessary for (kA, kB)-domination!)
def hasSmallMiss (rowFn : Nat → Nat) (kA kB : Nat) : Bool :=
  match kA with
  | 0 => false
  | 1 => (List.range 15).any fun a => popcount15 (full15 ^^^ rowFn a) ≤ kB
  | 2 => (List.range 15).any fun a =>
           (List.range 15).any fun b =>
             a < b && popcount15 (full15 ^^^ (rowFn a ||| rowFn b)) ≤ kB
  | _ => true

-- For kA + kB = 5: by symmetry of I(PG(3,2)), WLOG kA <= 2!
-- Since every single vertex misses 8 > 4 vertices and every pair misses 4 > 3 vertices,
-- NO subset with kA <= 2 can miss <= 5 - kA vertices!

-- Explicit 5-dominating set of I(PG(3,2)) - 0_A:
-- D_A = {4, 8, 12} (vectors 5, 9, 13 in F_2^4) and D_B = {0, 2} (vectors 1, 3).
-- D_B misses exactly {0, 4, 8, 12} = {0_A} U D_A, and D_A misses exactly {0, 2} = D_B.
def full15Minus0 : Nat := full15 ^^^ 1

-- Exact 13-edge flag cut isolating point 0_A (7 edges) and hyperplane 11_B (6 remaining edges)
def cut13A (i : Nat) : Nat :=
  if i == 0 then 0 else incMask i &&& (full15 ^^^ (1 <<< 11))

def cut13B (j : Nat) : Nat :=
  if j == 11 then 0 else incMask j &&& (full15 ^^^ 1)

-- After deleting the 13 edges of flag (0_A, 11_B), both 0_A and 11_B are isolated,
-- so ANY 6-dominating set MUST include 0_A and 11_B and have 4 remaining vertices (kA' + kB' = 4)
-- dominating A\{0} and B\{11} using cut13A / cut13B!
-- Since kA' + kB' = 4, WLOG min(kA', kB') <= 2:
-- In fact we check ALL splits (kA', kB') in {(0,4), (1,3), (2,2), (3,1), (4,0)} directly in kernel!
def full15Minus11 : Nat := full15 ^^^ (1 <<< 11)

def no4DomAfterCut13 : Bool :=
  -- Check (0,4): B\{11} of size 4 cannot dominate B\{11} (size 14) with 0 vertices in A\{0}!
  -- Check (1,3): 1 vertex a in A\{0} misses >= 15 - 7 = 8 vertices of B (at least 7 in B\{11}), > 3!
  -- Check (3,1): symmetric (1 vertex b in B\{11} misses >= 7 in A\{0} > 3)!
  -- Check (2,2): check all pairs a1<a2 in A\{0}: how many of B\{11} do they miss?
  --   Only keep pairs missing <= 2 of B\{11}; for each, check if their missed pair (or supersets) dominates A\{0}!
  let pairsA := (List.range 15).flatMap fun a1 =>
    if a1 == 0 then [] else
      (List.range 15).flatMap fun a2 =>
        if a1 < a2 then
          let missB := full15Minus11 &&& (full15 ^^^ (cut13A a1 ||| cut13A a2))
          if popcount15 missB ≤ 2 then [(a1, a2, missB)] else []
        else []
  let pairsB := (List.range 15).flatMap fun b1 =>
    if b1 == 11 then [] else
      (List.range 15).flatMap fun b2 =>
        if b1 < b2 && b2 != 11 then
          let missA := full15Minus0 &&& (full15 ^^^ (cut13B b1 ||| cut13B b2))
          if popcount15 missA ≤ 2 then [(b1, b2, missA)] else []
        else []
  let singleAOk := (List.range 15).all fun a =>
    a == 0 || popcount15 (full15Minus11 &&& (full15 ^^^ cut13A a)) > 3
  let singleBOk := (List.range 15).all fun b =>
    b == 11 || popcount15 (full15Minus0 &&& (full15 ^^^ cut13B b)) > 3
  let pair22Ok := pairsA.all fun (a1, a2, missB) =>
    let mA := (1 <<< a1) ||| (1 <<< a2)
    pairsB.all fun (b1, b2, missA) =>
      let mB := (1 <<< b1) ||| (1 <<< b2)
      !((missB &&& (full15 ^^^ mB)) == 0 && (missA &&& (full15 ^^^ mA)) == 0)
  singleAOk && singleBOk && pair22Ok

/-! ## Part 3: Complementary graph comp(I(PG(3,2))) (Delta = 8) -/

-- No 5-dominating set in comp(I(PG(3,2))):
-- Any 1 vertex misses 7 > 4 vertices; any 2 vertices miss 3 vertices (a 2-dim perp subspace W)
-- whose 3 hyperplanes are linearly dependent and miss 3 > 2 points in A!
def no5DomCompPG32 : Bool :=
  let s1 := (List.range 15).all fun a => popcount15 (full15 ^^^ compMask a) > 4
  let s2 := (List.range 15).all fun a1 =>
    (List.range 15).all fun a2 =>
      !(a1 < a2) ||
      let missB := full15 ^^^ (compMask a1 ||| compMask a2)
      -- All 3 missed hyperplanes must be in D_B; check if their union covers A \ {a1, a2}!
      let covA := (List.range 15).foldl (fun acc b => if ((missB >>> b) &&& 1) == 1 then acc ||| compMask b else acc) 0
      ((covA ||| (1 <<< a1) ||| (1 <<< a2)) != full15)
  s1 && s2

-- Explicit 5-dominating set of comp(I(PG(3,2))) - 0_A:
-- D_A = {1, 2} (vecs 2, 3; span = {1,2,3} including deleted vec 1 = idx 0!),
-- D_B = {3, 7, 11} (vecs 4, 8, 12 = perp({1,2,3})!).

/-! ## Part 4: All-d Projective Space Duality & Rank Inequality (Pure Inductive Proofs!) -/

-- Core lower bound for gamma(comp(I(PG(d,2)))) = 2d for ALL d >= 2:
-- Writing a = d + 1 - rA, b = d + 1 - rB with a + b <= d + 1:
-- |D_A| >= (2^b - 1) + (d + 1 - a - b) and |D_B| >= (2^a - 1) + (d + 1 - a - b)
-- implies |D_A| + |D_B| >= 2 * d!

-- Also when a + b > d + 1 (so rA + rB < d + 1): |D_A| + |D_B| >= (2^a - 1) + (2^b - 1) >= 2a + 2b - 2 >= 2d + 2 > 2d!

-- I(PG(d,2)) is 6-vertex-critical iff d = 3: for all d >= 4, 2^(d-1) >= 8 > 4!

/-! ## Part 5: Open Problem 1 — Complete All-v >= 17 Analytic Closure for C4-Free Cubic Complements -/

-- Exact finite verification of refined closure for v in {17, 18}:
def maxSumSq (S M : Nat) : Nat :=
  if M == 0 then 0 else (S / M) * M * M + (S % M) * (S % M)

def refinedClosedAt (v : Nat) : Bool :=
  (List.range (v - 6)).all fun idx =>
    let s := idx + 1
    let mA := v - 3 - s
    let r := min (s + 2) (v - 1 - mA)
    let c1 := 6 * v + 5 * (v - 1) + maxSumSq (v - 1) mA < v * (v - 1)
    let c2a := 6 * v - 12 + 5 * r + r * r < (v - 1) * (v - 2)
    let sub1 := 6 + r < v - 1
    let sub2 := if s == 1 then 13 < v - 1
                else let drop := if 3 * s > v - 1 then 1 else 0
                     max 9 (10 - drop) < v - s
    c1 || (c2a && sub1 && sub2)

/-! ## Part 6: Open Problem 2 (n <= 13 Global Minimum Order) & World-Record Ratios -/

end OV87


