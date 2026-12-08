-- Prove2me | Definitions.hex_7f.hex_c3.Def_Turing1936_UnM
-- name    : Turing1936_UnM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:44.51112+00:00
-- url     : https://prove2.me/theorems/7fc3ae04-e990-52df-9d09-e96a5da26dd4
-- title:
--   The corrected formula Un(M) (§11 with the Correction) and the prenex form (I)
-- statement:
--   For a machine $M$ (§11, pp. 259–260, as corrected on pp. 544–545 of the Correction), with predicate variables $F$ (immediate successor), $G$ (precedes), $I$ (scanned square), $R_{S_l}$ (symbol on a square), $K_{q_m}$ (m-configuration):
--
--   * $Q$ = $(x)(\exists w)(y,z)\{F(x,w)\ \&\ (F(x,y)\to G(x,y))\ \&\ (F(x,z)\ \&\ G(z,y)\to G(x,y))\ \&\ [G(z,x)\vee(G(x,y)\ \&\ F(y,z))\vee(F(x,y)\ \&\ F(z,y))\to(-F(x,z))]\}$.
--   * $\mathrm{Inst}\{q_iS_jS_kLq_m\}$ = $(x,y,x',y')\{(R_{S_j}(x,y)\ \&\ I(x,y)\ \&\ K_{q_i}(x)\ \&\ F(x,x')\ \&\ F(y',y))\to(I(x',y')\ \&\ R_{S_k}(x',y)\ \&\ K_{q_m}(x')\ \&\ (z)[F(y',z)\vee((R_{S_0}(x,z)\to R_{S_0}(x',z))\ \&\cdots\&\ (R_{S_M}(x,z)\to R_{S_M}(x',z)))])\}$, $S_0,\dots,S_M$ the symbols of $M$'s table; for $R$ the antecedent has $F(y,y')$ and the exempted $z$ satisfy $F(z,y')$; for $N$ the antecedent has $F(y,y')$, the scanned square stays $y$, and the exempted $z$ satisfy $F(z,y')$.
--   * $\mathrm{Des}(M)$ is the conjunction of the Inst of the lines of $M$; $A(M)=Q\ \&\ (y)R_{S_0}(u,y)\ \&\ I(u,u)\ \&\ K_{q_1}(u)\ \&\ \mathrm{Des}(M)$; $\mathrm{Un}(M)=(\exists u)A(M)\to(\exists s)(\exists t)R_{S_1}(s,t)$.
--   * A formula is of the form (I) with $n$ (p. 263) if it is $(a)(\exists b)(c)(\exists d_1)\cdots(\exists d_n)\mathfrak B$ with $\mathfrak B$ free of quantors.
--
--   **Formalization Note** The reproduction prints the last conjunct of $Q$ with an `&` in place of the second `∨` (its symbols are garbled throughout); the ∨-reading is the one Lemma 1's proof needs and is true in the intended interpretation. The $R$ and $N$ forms of Inst are "other similarly constructed expressions" in the paper.
-- source:
--   Turing, Proc. London Math. Soc. (2) 42 (1937) 230–265 and (2) 43 (1937) 544–546; §11 pp. 259–260; Correction pp. 544–545

import Mathlib
import Definitions.hex_bf.hex_39.Def_Turing1936_Calculus

/-!
# The formula Un(M), as corrected (§11 and *A Correction*)

Turing, Proc. London Math. Soc. (2) 42, §11, pp. 259–260, with the corrections of
Proc. London Math. Soc. (2) 43, pp. 544–545: the new `Inst` with the frame clause over all
symbols `S₀, …, S_M`, the predicate `G` ("precedes") and the axiom `Q`, `Des(M)` a conjunction,
and the corrected `Un(M) = (∃u)A(M) → (∃s)(∃t)R_{S₁}(s,t)`,
`A(M) = Q & (y)R_{S₀}(u,y) & I(u,u) & K_{q₁}(u) & Des(M)`.

Names of the predicate variables (their arity is the number of arguments):
`F = 0` ("immediate successor"), `G = 1` ("precedes"), `I = 2` ("scanned"),
`N = 3` ("non-negative integer", §9 II), `G_α = 4` (§9 II), `H = 5` (§10), `K = 6` (§10, three
arguments), `R_{S_l} = 7 + 2l`, `K_{q_m} = 8 + 2m`.
Individual variables: `u⁽ʳ⁾ = 2r` (`u, u′, u″, …`), and the bound variables
`x = 1, y = 3, z = 5, w = 7, x′ = 9, y′ = 11, s = 13, t = 15`.
-/

namespace Turing1936

open Formula

/-- The individual variable `u⁽ʳ⁾` (`u` followed by `r` primes). -/
def uVar (r : ℕ) : ℕ := 2 * r

/-- Bound variables of `P`, `Q`, `Inst`, `Un(M)`. -/
def vx : ℕ := 1
def vy : ℕ := 3
def vz : ℕ := 5
def vw : ℕ := 7
def vx' : ℕ := 9
def vy' : ℕ := 11
def vs : ℕ := 13
def vt : ℕ := 15

/-- `F(a,b)`: "`b` is the immediate successor of `a`". -/
def pF (a b : ℕ) : Formula := pred 0 [a, b]
/-- `G(a,b)`: "`a` precedes `b`" (Correction, p. 545). -/
def pG (a b : ℕ) : Formula := pred 1 [a, b]
/-- `I(x,y)`: "in the complete configuration `x` the square `y` is scanned". -/
def pI (a b : ℕ) : Formula := pred 2 [a, b]
/-- `N(x)`: "`x` is a non-negative integer" (§9 II). -/
def pN (a : ℕ) : Formula := pred 3 [a]
/-- `G_α(x)`: "the `x`-th figure of `α` is `1`" (§9 II). -/
def pGa (a : ℕ) : Formula := pred 4 [a]
/-- `H(x,y)`: "`φ(x) = y`" (§10). -/
def pH (a b : ℕ) : Formula := pred 5 [a, b]
/-- `K(x,y,z)`: "`φ(x,y) = z`" (§10, proof of (ii)). -/
def pK3 (a b c : ℕ) : Formula := pred 6 [a, b, c]
/-- `R_{S_l}(x,y)`: "in the complete configuration `x` the symbol on the square `y` is `S_l`". -/
def pR (l a b : ℕ) : Formula := pred (7 + 2 * l) [a, b]
/-- `K_{q_m}(x)`: "in the complete configuration `x` the m-configuration is `q_m`". -/
def pKq (m a : ℕ) : Formula := pred (8 + 2 * m) [a]

/-- `A₀ & A₁ & … & Aₙ` (right-nested). -/
def conjList : Formula → List Formula → Formula
  | A, [] => A
  | A, B :: Bs => conj A (conjList B Bs)

/-- The axiom `Q` for "precedes" (Correction, p. 545):
`(x)(∃w)(y,z){F(x,w) & (F(x,y) → G(x,y)) & (F(x,z) & G(z,y) → G(x,y))
  & [G(z,x) ∨ (G(x,y) & F(y,z)) ∨ (F(x,y) & F(z,y)) → (−F(x,z))]}`. -/
def axQ : Formula :=
  all vx (ex vw (all vy (all vz
    (conjList (pF vx vw)
      [imp (pF vx vy) (pG vx vy),
       imp (conj (pF vx vz) (pG vz vy)) (pG vx vy),
       imp (disj (pG vz vx) (disj (conj (pG vx vy) (pF vy vz)) (conj (pF vx vy) (pF vz vy))))
         (neg (pF vx vz))]))))

/-- `S₀, S₁, …, S_M` are the symbols `M` can print: `M` is the largest symbol index in the
table (at least `1`, so that `S₀` and `S₁` are always included). -/
def Machine.symMax (M : Machine) : ℕ :=
  (M.lines.map (fun l => max l.j l.k)).foldr max 1

/-- The frame clause of the corrected `Inst` (Correction, p. 544):
`(R_{S₀}(x,z) → R_{S₀}(x′,z)) & … & (R_{S_M}(x,z) → R_{S_M}(x′,z))`. -/
def frame (M : Machine) : Formula :=
  conjList (imp (pR 0 vx vz) (pR 0 vx' vz))
    ((List.range M.symMax).map (fun l => imp (pR (l + 1) vx vz) (pR (l + 1) vx' vz)))

/-- The corrected `Inst{qᵢ Sⱼ Sₖ X qₘ}` (Correction, p. 544). For `X = L` it is the printed
formula
`(x,y,x′,y′){(R_{Sⱼ}(x,y) & I(x,y) & K_{qᵢ}(x) & F(x,x′) & F(y′,y))
   → (I(x′,y′) & R_{Sₖ}(x′,y) & K_{qₘ}(x′) & (z)[F(y′,z) ∨ frame])}`;
for `X = R` the scanned square moves to the successor (`F(y,y′)`, and the square left unframed
is the `z` with `F(z,y′)`); for `X = N` the scanned square stays `y` (`y′` is the successor of
`y`, and the square left unframed is again the `z` with `F(z,y′)`). The paper leaves the `R` and
`N` forms as "other similarly constructed expressions" (p. 260). -/
def inst (M : Machine) (l : Line) : Formula :=
  let unframed : Formula := all vz (disj
    (match l.X with | Move.L => pF vy' vz | Move.R => pF vz vy' | Move.N => pF vz vy')
    (frame M))
  let ante : Formula := conjList (pR l.j vx vy)
    [pI vx vy, pKq l.i vx, pF vx vx',
     match l.X with | Move.L => pF vy' vy | Move.R => pF vy vy' | Move.N => pF vy vy']
  let cons : Formula := conjList
    (match l.X with | Move.L => pI vx' vy' | Move.R => pI vx' vy' | Move.N => pI vx' vy)
    [pR l.k vx' vy, pKq l.m vx', unframed]
  all vx (all vy (all vx' (all vy' (imp ante cons))))

/-- `A(M) = Q & (y)R_{S₀}(u,y) & I(u,u) & K_{q₁}(u) & Des(M)`, with `Des(M)` the conjunction of
the `Inst` of the lines of the standard-form table of `M` (Correction, p. 545). -/
def formulaA (M : Machine) : Formula :=
  conjList axQ
    ([all vy (pR 0 (uVar 0) vy), pI (uVar 0) (uVar 0), pKq 1 (uVar 0)] ++ M.lines.map (inst M))

/-- The corrected `Un(M) = (∃u)A(M) → (∃s)(∃t)R_{S₁}(s,t)` (Correction, p. 545). -/
def unM (M : Machine) : Formula :=
  imp (ex (uVar 0) (formulaA M)) (ex vs (ex vt (pR 1 vs vt)))

/-- `P` is of the form (I) (p. 263): `(a)(∃b)(c)(∃d₁)…(∃dₙ)𝔅`, `𝔅` without quantors. -/
def IsPrenexI (P : Formula) (n : ℕ) : Prop :=
  ∃ (a b c : ℕ) (ds : List ℕ) (B : Formula), ds.length = n ∧ QuantifierFree B ∧
    P = all a (ex b (all c (ds.foldr ex B)))

end Turing1936


