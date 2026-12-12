-- Prove2me | Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
-- name    : MMSAuditStabilitySharp_99VAFE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T20:19:10.652913+00:00
-- url     : https://prove2.me/theorems/f2817c68-0dde-5631-8574-801de2f9dccf
-- title:
--   Core Lean 4 Definitions for Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower B
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/MMSAuditStabilitySharp.lean` ([AIRR.SCIENCE record `ARR-2026-512FGKBPZW99VAFE`](https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean (definitions)

/-
  MMSAuditStabilitySharp.lean — Zero-Dependency Lean 4.36.0 Verification Kernel (v2)
  ARR-2026-512FGKBPZW99VAFE

  Forensic Machine-Checked Audit of Fan-Chen's Proof of the 1988 Manickam-Miklos-Singhi
  Conjecture (arXiv:2611.41040v1), Constructive Lower Bound C_opt >= 209/34, and Explicit
  Effective Stability Constants (C_Bern = 177 at 0 < p <= 1/4; C_eff = 1041 uniformly for
  ALL k >= 7, n >= 4k including n = 4k; C = 25 for n >= max(5k, 35); C_2 <= 7 for k = 2, n >= 8).

  v2 Upgrades:
  * Exact symbolic polynomial equivalence engine (`polyEq`, `bEq`, `RatPoly`, `RatBPoly`)
    proving symbolically in Z[u,w] / Z[w] / Z[k] that P_A1, P_520, P_4k, bernoulli177Poly,
    pJ_half, and pJ_7_10 equal their textbook rational definitions times positive cleared
    denominators (eliminating all finite sample-point cross-checks and hardcoded Lagrange lists).
  * Complete algebraic monotonicity theorems (`mms_moment_monotonicity_and_x_relaxation`)
    justifying X -> X_c relaxation via d >= d_0(X) >= d_0(X_c) and M'(u) > 0, plus T-monotonicity.
  * Complete formal proof of the n = 4k (k >= 7) case (`mms_n_eq_4k_k_ge_7_stability_1041`),
    covering both k >= 8 (exact-e H_0 exclusion + 1-rect 2D Bernstein) and k = 7, n = 28
    (Holder K < 543/1000 lower range + K = 36/65 middle range + 1-rect 2D Bernstein upper range).
  * Zero imports, zero sorry, zero warnings (-DwarningAsError=true),
    ZERO Classical.choice across all 16 headline theorems.
-/

namespace MMSAuditStability

/-! ### Part 1: Pure-Core Univariate Polynomial, Symbolic Equivalence, and 1D Barycentric Engine -/

def evalP (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * evalP x cs

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: polyNeg xs

def polySub (p q : List Int) : List Int := polyAdd p (polyNeg q)

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polySq (p : List Int) : List Int := polyMul p p
def polyCube (p : List Int) : List Int := polyMul p (polyMul p p)

def polyShift (c : Int) : List Int → List Int
  | [] => []
  | a :: as => polyAdd [a] (polyMul [c, 1] (polyShift c as))

/-- Trim trailing zero coefficients so semantically equal polynomials have identical canonical form. -/
def polyNorm : List Int → List Int
  | [] => []
  | c :: cs =>
    match polyNorm cs with
    | [] => (match c with | 0 => [] | _ => [c])
    | ns => c :: ns

def polyEq (p q : List Int) : Bool := decide (polyNorm p = polyNorm q)

def allNonneg : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNonneg cs

def allPos : List Int → Bool
  | [] => true
  | c :: cs => decide (0 < c) && allPos cs

def isPosShift (c : Int) (p : List Int) : Bool :=
  match polyShift c p with
  | [] => false
  | a :: as => decide (0 < a) && allNonneg as

/-- Homogeneous evaluation `evalHom x y p = ∑_i p_i * x^i * y^{len - 1 - i}`. -/
def evalHom (x y : Int) : List Int → Int
  | [] => 0
  | a :: as => a * (y ^ as.length) + x * evalHom x y as

/-- Degree-`d` homogeneous evaluation `evalHomSubst a b d p = ∑_i p_i * a^i * b^{d - i}`. -/
def evalHomSubst (a b : Int) : Nat → List Int → Int
  | _, [] => 0
  | 0, c :: _ => c
  | d + 1, c :: cs => c * (b ^ (d + 1)) + a * evalHomSubst a b d cs

def homMulLin (A B : Int) (p : List Int) : List Int :=
  polyAdd (polyScale B p ++ [0]) (0 :: polyScale A p)

def homLinPow (A B : Int) : Nat → List Int
  | 0 => [1]
  | d + 1 => homMulLin A B (homLinPow A B d)

def toHomSubst (A1 B1 A2 B2 : Int) : Nat → List Int → List Int
  | d, [] => List.replicate (d + 1) 0
  | 0, c :: _ => [c]
  | d + 1, c :: cs =>
    polyAdd (polyScale c (homLinPow A2 B2 (d + 1)))
            (homMulLin A1 B1 (toHomSubst A1 B1 A2 B2 d cs))

/-! ### Part 2: Bivariate Polynomials, Symbolic `RatBPoly` Equivalence, and 2D Rectangle Engine -/

abbrev BPoly := List (List Int) -- outer = powers of w, inner = powers of u

def bAdd : BPoly → BPoly → BPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => polyAdd x y :: bAdd xs ys

def bNeg : BPoly → BPoly
  | [] => []
  | x :: xs => polyNeg x :: bNeg xs

def bSub (P Q : BPoly) : BPoly := bAdd P (bNeg Q)

def bScale (c : Int) : BPoly → BPoly
  | [] => []
  | x :: xs => polyScale c x :: bScale c xs

def bMulU (r : List Int) : BPoly → BPoly
  | [] => []
  | x :: xs => polyMul r x :: bMulU r xs

def bMul : BPoly → BPoly → BPoly
  | [], _ => []
  | r :: rs, Q => bAdd (bMulU r Q) ([] :: bMul rs Q)

def bSq (P : BPoly) : BPoly := bMul P P
def bCube (P : BPoly) : BPoly := bMul P (bMul P P)

def evalB (u w : Int) : BPoly → Int
  | [] => 0
  | r :: rs => evalP u r + w * evalB u w rs

/-- Canonical normal form for bivariate polynomials in `Z[u, w]`. -/
def bNorm : BPoly → BPoly
  | [] => []
  | r :: rs =>
    match bNorm rs with
    | [] => (match polyNorm r with | [] => [] | r' => [r'])
    | ns => polyNorm r :: ns

def bEq (P Q : BPoly) : Bool := decide (bNorm P = bNorm Q)

/-- Formal rational function over `Z[u, w]`. -/
structure RatBPoly where
  num : BPoly
  den : BPoly

def rbpConst (n d : Int) : RatBPoly := ⟨[[n]], [[d]]⟩
def rbpAdd (x y : RatBPoly) : RatBPoly := ⟨bAdd (bMul x.num y.den) (bMul y.num x.den), bMul x.den y.den⟩
def rbpSub (x y : RatBPoly) : RatBPoly := ⟨bSub (bMul x.num y.den) (bMul y.num x.den), bMul x.den y.den⟩
def rbpMul (x y : RatBPoly) : RatBPoly := ⟨bMul x.num y.num, bMul x.den y.den⟩
def rbpDiv (x y : RatBPoly) : RatBPoly := ⟨bMul x.num y.den, bMul x.den y.num⟩
def rbpSq (x : RatBPoly) : RatBPoly := rbpMul x x
def rbpCube (x : RatBPoly) : RatBPoly := rbpMul x (rbpSq x)

/-- Symbolic rational equality in `Q(u, w)`: `x.num * y.den = y.num * x.den` in `Z[u, w]`. -/
def rbpEq (x y : RatBPoly) : Bool := bEq (bMul x.num y.den) (bMul y.num x.den)

/-- Homogeneous 2D evaluation:
    `evalBHom au bu du aw bw dw P = ∑_{j=0}^{dw} (evalHomSubst au bu du P_j) * aw^j * bw^{dw - j}`. -/
def evalBHom (au bu : Int) (du : Nat) (aw bw : Int) : Nat → BPoly → Int
  | _, [] => 0
  | 0, r :: _ => evalHomSubst au bu du r
  | dw + 1, r :: rs =>
    evalHomSubst au bu du r * (bw ^ (dw + 1)) + aw * evalBHom au bu du aw bw dw rs

def getCol (idx : Nat) : BPoly → List Int
  | [] => []
  | r :: rs => (r.getD idx 0) :: getCol idx rs

def allColsPosRect (U1 U2 U3 U4 W1 W2 W3 W4 : Int) (du dw : Nat) (P : BPoly) : Bool :=
  let rowsU := P.map (toHomSubst U1 U2 U3 U4 du)
  let rec go (p : Nat) : Bool :=
    match p with
    | 0 => true
    | k + 1 => allPos (toHomSubst W1 W2 W3 W4 dw (getCol k rowsU)) && go k
  go (du + 1)

def evalColsSum (x y aw bw : Int) (dw : Nat) (M : BPoly) : Nat → Nat → Int
  | _, 0 => 0
  | k, m + 1 =>
    evalHomSubst aw bw dw (getCol k M) * (y ^ m) + x * evalColsSum x y aw bw dw M (k + 1) m

/-! ### Part 3: Headline Theorems 1-2 — Symbolic Identity & 2D Bernstein Proof of Fan-Chen Lemma A.1 -/

def Da_A1 : BPoly := [[1232, 99]]
def Na_A1 : BPoly := [[336, 27], [357, -27]]
def Ac_A1 : BPoly := bSub (bMul [[185, 6]] Da_A1) (bMul [[165, 9]] Na_A1)
def Bc_A1 : BPoly := bAdd (bMul [[588, 28]] Na_A1) (bMul [[0, 28, 1]] Da_A1)
def Dc_A1 : BPoly := bMul (bMul [[588, 49, 1]] Na_A1) Ac_A1
def TX_A1 : BPoly := bAdd (bMul [[185, 6]] Da_A1) (bScale 24 Na_A1)
def Lc_A1 : BPoly :=
  bSub (bMul [[7, -1]] (bSub (bScale 4 Dc_A1) (bMul TX_A1 Bc_A1)))
       (bScale 1764 (bMul Na_A1 Bc_A1))
def fanChenLemmaA1Poly : BPoly :=
  let Rc121 : BPoly :=
    bScale 252 (bMul [[7, -1]]
      (bMul Da_A1 (bMul Bc_A1 (bMul (bSq Dc_A1) (bMul (bSq [[119, -9]]) (bSq [[1], [-1]]))))))
  bSub (bScale 121 (bCube Lc_A1)) Rc121

/-! ### Part 4: Headline Theorems 3-5 — Prop 2.3 (Symbolic J(a)), Small-k Equality, Lemmas 2.2/2.4/H0 -/

/-- Exact symbolic numerator of `1681 * ad * k^2 * (3k + 1) * J(an/ad)` built directly from
    Fan-Chen's Appendix A formula `J(a) = (1-1/k)[(48/t)(1/t - a) - (24/t)Q + 1] + (54κ - 27)a - 54`
    at `t = 41/54`, `Q = (2k+2)/(3k+1)`, `κ = (13/54)(3+1/k)(2+1/k)` (NO hardcoded Lagrange lists!). -/
def prop23_J_num (an ad : Int) : List Int :=
  let t1_in := polyAdd
    (polySub (polyScale (48 * 54 * (54 * ad - 41 * an)) [1, 3])
             (polyScale (24 * 54 * 41 * ad) [2, 2]))
    (polyScale (1681 * ad) [1, 3])
  let t1 := polyMul (polyMul [-1, 1] [0, 1]) t1_in
  let t2 := polyMul (polyScale (1681 * an) [1, 3])
                    (polySub (polyScale 13 (polyMul [1, 3] [1, 2])) [0, 0, 27])
  let t3 := polyScale (54 * 1681 * ad) (polyMul [0, 0, 1] [1, 3])
  polySub (polyAdd t1 t2) t3

/-! ### Part 5: Headline Theorems 6-10 — Lower Bound 209/34, Bernoulli 201 & 177, Far Regime 41 & 25, k=2 -/

def bernoulli201Poly : List Int :=
  let u : List Int := [29, 21]
  let u2 : List Int := polyMul u u
  let A0 : List Int := polySub (polyAdd [3915000] (polyScale 101 u2)) (polyScale 45450 u)
  let L0 : List Int := polySub (polyAdd [299 * 3915000] (polyScale (299 * 101) u2))
                               (polyScale (400 * 45450 + 101 * 60600) u)
  let L0_3 : List Int := polyMul L0 (polyMul L0 L0)
  let R0 : List Int := polyScale (9 * 441 * 4 * 52200 * 101 * 101)
                                 (polyMul (polyMul A0 A0) (polyMul [1, -1] [1, -1]))
  polySub L0_3 R0

def bernoulli177Poly : List Int :=
  let u : List Int := [217, 158]
  let u2 : List Int := polyMul u u
  let A0 : List Int := polySub (polyAdd [193347000] (polyScale 89 u2)) (polyScale 300375 u)
  let L0 : List Int := polySub (polyAdd [263 * 193347000] (polyScale (263 * 89) u2))
                               (polyScale (352 * 300375 + 89 * 400500) u)
  let L0_3 : List Int := polyMul L0 (polyMul L0 L0)
  let R0 : List Int := polyScale 35887484739972096
                                 (polyMul (polyMul A0 A0) (polyMul [1, -1] [1, -1]))
  polySub (polyScale 125 L0_3) R0

/-! ### Part 6: Headline Theorems 11-16 — Uniform `C_eff(k ≥ 7) = 1041`, Monotonicity, and `n = 4k` -/

def Da_520 : BPoly := [[136213, 11000]]
def Na_520 : BPoly := [[37149, 3000], [39851, -3000]]
def XcDa_520 : BPoly := bAdd (bMul [[7210532, 236380]] Da_520) (bScale 962808 Na_520)
def Ac_520 : BPoly := bSub XcDa_520 (bMul [[21 * 351675, 351675]] Na_520)
def Bc_520 : BPoly := bAdd (bMul [[521 * 7 * 21, 521 * 7]] Na_520) (bMul [[0, 130 * 28, 130]] Da_520)
def Dc_520 : BPoly := bMul (bMul [[520 * 21 * 28, 520 * 49, 520]] Na_520) Ac_520
def Lc_520 : BPoly :=
  bSub (bMul [[7, -1]] (bSub Dc_520 (bMul XcDa_520 Bc_520)))
       (bScale (7 * 9846900) (bMul Na_520 Bc_520))
def uniform1041Poly : BPoly :=
  let Rc : BPoly :=
    bScale 886221 (bMul [[7, -1]]
      (bMul Da_520 (bMul Bc_520 (bMul (bSq Dc_520) (bMul (bSq [[39851, -3000]]) (bSq [[1], [-1]]))))))
  bSub (bScale 19360000 (bCube Lc_520)) Rc

/-- Exact pure-integer degree-(12, 7) bivariate polynomial `P_4k(u, w)` for `n = 4k`, `k ≥ 7`,
    `v = u/7 ∈ [0, 1/7]`, `a = ((14 - 2u) + (1 + 2u)w)/42 ∈ [(1-v)/3, 5/14]`, `t_0 = 521/520`, `κ_4 = 14/5`. -/
def Na_4k : BPoly := [[14, -2], [1, 2]]
def Ac_4k : BPoly := bSub [[21840]] (bScale 521 Na_4k)
def Bc_4k : BPoly := bAdd (bScale 521 (bMul [[28, -1]] Na_4k)) [[0, 29120]]
def Dc_4k : BPoly := bMul Na_4k Ac_4k
def Lc_4k : BPoly :=
  bSub (bScale 6 (bMul [[7, -1]] (bSub (bScale 1040 (bMul [[28, -1]] Dc_4k)) (bScale 10920 Bc_4k))))
       (bScale 521 (bMul [[28, -1]] (bMul Na_4k Bc_4k)))
def n4kUpperPoly : BPoly :=
  let Rc : BPoly :=
    bScale (2704 * 10584 * 521)
      (bMul [[7, -1]]
        (bMul (bCube [[28, -1]])
          (bMul Bc_4k (bMul (bSq Dc_4k) (bMul (bSq [[1, 2]]) (bSq [[1], [-1]]))))))
  bSub (bCube Lc_4k) Rc

/-! ### Axiom Audit (All 16 Headline Theorems — Expect ZERO Classical.choice) -/

end MMSAuditStability


