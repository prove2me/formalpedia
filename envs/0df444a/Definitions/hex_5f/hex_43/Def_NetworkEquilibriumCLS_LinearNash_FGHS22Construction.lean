-- Prove2me | Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS22Construction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:54:44.986792+00:00
-- url     : https://prove2.me/theorems/5f43a7de-a83b-5b58-bcc3-0e2f7c8cea80
-- title:
--   The FGHS22 grid construction: Either-Solution(End-of-Line, Iter) to 2D-KKT
-- statement:
--   The FGHS22 grid construction behind the reduction Either-Solution(End-of-Line, Iter) $\le$ KKT on $[0,N]^2$ (Theorem 4.1 of the source, Section 4.1).
--
--   **Abstract instance.** An abstract instance consists of $n, m \in \mathbb N$, successor and predecessor maps $S, P$ on the vertices $[2^n] = \{1,\dots,2^n\}$, and an Iter map $C$ on $[2^m]$. It is *valid* when:
--
--   1. $S$ and $P$ map $[2^n]$ into itself, and $C$ maps $[2^m]$ into itself;
--   2. vertex $1$ is a source: $P(1) = 1$ and $S(1) \ne 1$;
--   3. $C(1) > 1$.
--
--   **Preprocessing** (Section 4.1.1). The maps are replaced by
--   $$S'(v) = \begin{cases} v & \text{if } S(v)\ne v \text{ and } P(S(v)) \ne v,\\ S(v) & \text{otherwise,}\end{cases}$$
--   by the symmetric $P'$, and by $C'(u) = u$ if $C(u) < u$ and $C'(u) = C(u)$ otherwise.
--
--   **Grid.** Put $V = 2^n$, $U = 2^m$, $K = 16U$, $c = K/2$ and $N = VK$. The grid $\{0,\dots,N\}^2$ is cut into $V^2$ big squares $B(x,y)$ of side $K$. Each grid point $(X,Y)$ gets a colour and an arrow (Section 4.1.2):
--
--   1. The colour fixes the value of $f$: red $X-Y+4N+20$, orange $-X-Y+4N+10$, black $X+Y$, green $-X-Y-10$, blue $X-Y-2N-20$.
--   2. The arrow fixes $\nabla f = -\tfrac12\cdot$(arrow direction).
--
--   **Big-square types** (Section 4.1.3). The type of $B(x,y)$ is read off from $S'$ and $P'$.
--
--   1. On the diagonal, $B(v,v)$ is a green or orange turn, source or sink ($G4, O4, G5, O5, G6, O6$). It is a PLS-labyrinth $LA$ (green in, orange out) or $LB$ (orange in, green out), or the environment $E1$. The square $B(1,1)$ is $S$, or $E2$ if $1$ has no outgoing edge.
--   2. Off the diagonal, the squares with $x = 1$ are $E2$. Below the diagonal the squares carry green path pieces ($G1, G2, G3$, the crossing $G7$, or $E1$); above it, orange path pieces ($O1, O2, O3, O7$, or $E1$).
--
--   Each non-labyrinth type uses the corresponding template; the local coordinate $i \in \{0,\dots,K\}$ is compressed onto the template by keeping the endpoints and the window around the centre $c$.
--
--   **PLS-Labyrinths** (Section 4.1.4). In an $LA$ square, the $U \times U$ grid of medium squares $M(u_1,u_2)$ (side $4$, lower-left corner at local position $(c+2-4u_1,\ c+2+4(u_2-1))$) carries the orange-blue and blue paths encoding $C'$. The types $LA1$–$LA7$ are determined from $C'$ as described in the docstring of `mtype`. The origin window $LAX2$ and the incoming and outgoing path rows complete the labyrinth. An $LB$ square is the $LA$ square rotated by $180^\circ$ with green $\leftrightarrow$ orange and blue $\leftrightarrow$ red exchanged.
--
--   **Solution regions** (Section 4.3, Lemma 4.3). A small square $[X,X+1]\times[Y,Y+1]$ lies in a solution region if either:
--
--   1. it lies in a big square $B(v,v)$ where $v$ is a vertex solution — $v = 1$ with $S'(1) = 1$, or $v \ne 1$ with exactly one of $S'(v) \ne v$, $P'(v) \ne v$; or
--   2. it lies in a medium square $M(u,u)$ of an $LA$ or $LB$ labyrinth with $C'(u) > u$ and $C'(C'(u)) = C'(u)$.
--
--   The function $f$ of the reduction is the bicubic interpolation `gridF` of the corner data `gridD`. This definition is the instance-level data on which Lemma 4.3 (the correctness of the reduction) is stated.
--
--   **Formalization Note.** Vertices are natural numbers; $S, P, C$ are total functions, used only on $[2^n]$ and $[2^m]$. The label `gridPt X Y` is computable and evaluates $S, P, C$ only a constant number of times. It was cross-checked point by point against an independent implementation of the source (Python, on 8 instances), which in turn reproduces the authors' full example template `X-Full Boundary` exactly. On the same instances, every small square outside the solution regions falls into one of the proved square groups.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1 (pp. 23–38: 4.1.1 preprocessing p.26, 4.1.2 value regimes p.26, 4.1.3 big squares pp. 27–33, 4.1.4 PLS-Labyrinth pp. 33–38) and Lemma 4.3 (p.42, solution regions)

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
import Definitions.hex_13.hex_47.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Templates

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-- An abstract instance of Either-Solution(End-of-Line, Iter) (FGHS22 §4.1.1): the End-of-Line
graph on the vertices `{1, …, 2^n}` given by successor `S` and predecessor `P`, and the Iter
instance on `{1, …, 2^m}` given by `C`. -/
structure AbsInst where
  n : ℕ
  m : ℕ
  S : ℕ → ℕ
  P : ℕ → ℕ
  C : ℕ → ℕ

/-- The big-square types of FGHS22 §4.1 (Figures 8–12): green paths `G1`–`G7`, orange paths
`O1`–`O7`, environments `E1`, `E2`, the origin square `S`, and the PLS-labyrinths `LA`, `LB`. -/
inductive BigType where
  | G1 | G2 | G3 | G4 | G5 | G6 | G7
  | O1 | O2 | O3 | O4 | O5 | O6 | O7
  | E1 | E2 | S | LA | LB
  deriving DecidableEq, Repr

/-- The medium-square types inside PLS-Labyrinth A (FGHS22 §4.1.4, Fig. 16). -/
inductive MedType where
  | LA1 | LA2 | LA3 | LA4 | LA5 | LA6 | LA7
  deriving DecidableEq, Repr

/-- Entry `(x, y)` of a template stored as a list of rows (row `y`, column `x`). -/
def tget (t : List (List (Colour × Arrow))) (x y : ℤ) : Colour × Arrow :=
  (t.getD y.toNat []).getD x.toNat kL

/-- The 8- or 16-template of a big-square type (the labyrinth types have no template). -/
def bigTmpl : BigType → List (List (Colour × Arrow))
  | .G1 => tG1 | .G2 => tG2 | .G3 => tG3 | .G4 => tG4 | .G5 => tG5 | .G6 => tG6 | .G7 => tG7
  | .O1 => tO1 | .O2 => tO2 | .O3 => tO3 | .O4 => tO4 | .O5 => tO5 | .O6 => tO6 | .O7 => tO7
  | .E1 => tE1 | .E2 => tE2 | .S => tS | .LA => [] | .LB => []

/-- The 5 × 5 template of a medium square (`LA7` is uniformly black with arrow left). -/
def medTmpl : MedType → List (List (Colour × Arrow))
  | .LA1 => tLA1 | .LA2 => tLA2 | .LA3 => tLA3 | .LA4 => tLA4 | .LA5 => tLA5 | .LA6 => tLA6
  | .LA7 => []

namespace AbsInst

variable (I : AbsInst)

/-- Number of End-of-Line vertices `2^n`. -/
def V : ℕ := 2 ^ I.n
/-- Number of Iter vertices `2^m`. -/
def U : ℕ := 2 ^ I.m
/-- Side length of a big square, `K = 16 · 2^m`. -/
def K : ℕ := 16 * I.U
/-- Centre offset of a big square, `K / 2`. -/
def c : ℕ := 8 * I.U
/-- Side length of the grid, `N = 2^n · K`. -/
def N : ℕ := I.V * I.K

/-- Validity of the abstract instance: `S`, `P` map `{1, …, 2^n}` into itself, `C` maps
`{1, …, 2^m}` into itself, `1` is a source (`P 1 = 1`, `S 1 ≠ 1`) and `C 1 > 1`. -/
structure Valid : Prop where
  S_mem : ∀ v, 1 ≤ v → v ≤ I.V → 1 ≤ I.S v ∧ I.S v ≤ I.V
  P_mem : ∀ v, 1 ≤ v → v ≤ I.V → 1 ≤ I.P v ∧ I.P v ≤ I.V
  C_mem : ∀ u, 1 ≤ u → u ≤ I.U → 1 ≤ I.C u ∧ I.C u ≤ I.U
  P_one : I.P 1 = 1
  S_one : I.S 1 ≠ 1
  C_one : 1 < I.C 1

/-- Preprocessed successor `S'`: an edge `v → S v` is kept only if `P (S v) = v`. -/
def Sp (v : ℕ) : ℕ := if I.S v ≠ v ∧ I.P (I.S v) ≠ v then v else I.S v
/-- Preprocessed predecessor `P'`: an edge `P v → v` is kept only if `S (P v) = v`. -/
def Pp (v : ℕ) : ℕ := if I.P v ≠ v ∧ I.S (I.P v) ≠ v then v else I.P v
/-- Preprocessed Iter map `C'`: `C' u = u` if `C u < u`, else `C u`. -/
def Cp (u : ℕ) : ℕ := if I.C u < u then u else I.C u

/-- The type of the big square `B(x, y)` (FGHS22 §4.1.3). -/
def bigType (x y : ℕ) : BigType :=
  if x = y then
    if x = 1 then (if I.Sp 1 ≠ 1 then .S else .E2)
    else if I.Pp x < x ∧ I.Sp x > x then .G4
    else if I.Pp x > x ∧ I.Sp x < x then .O4
    else if I.Pp x < x ∧ I.Sp x < x then .LA
    else if I.Pp x > x ∧ I.Sp x > x then .LB
    else if I.Sp x > x then .G5
    else if I.Sp x < x then .O5
    else if I.Pp x < x then .G6
    else if I.Pp x > x then .O6
    else .E1
  else if x = 1 then .E2
  else if y < x then
    if I.Sp y = x then .G3
    else if (I.Sp y > y ∧ x < I.Sp y) ∧ (I.Pp x < x ∧ I.Pp x < y) then .G7
    else if I.Sp y > y ∧ x < I.Sp y then .G1
    else if I.Pp x < x ∧ I.Pp x < y then .G2
    else .E1
  else
    if I.Sp y = x then .O3
    else if (I.Sp y < y ∧ I.Sp y < x) ∧ (I.Pp x > x ∧ y < I.Pp x) then .O7
    else if I.Sp y < y ∧ I.Sp y < x then .O1
    else if I.Pp x > x ∧ y < I.Pp x then .O2
    else .E1

/-- Template compression of a local coordinate `i ∈ {0, …, K}` to a template of size `2·half`:
the endpoints are kept, the `2·half - 1` coordinates around the centre are kept, and all other
coordinates are identified with their neighbours of the centre window. -/
def tau (i half : ℤ) : ℤ :=
  if i = 0 then 0
  else if i = (I.K : ℤ) then 2 * half
  else if |i - I.c| ≤ half - 1 then i - I.c + half
  else if i < I.c then 1 else 2 * half - 1

/-- `u` is an orange-blue vertex: `C' u > u`. -/
def ob (u : ℕ) : Prop := I.Cp u > u
/-- `u` starts a blue path: `C' u > u` and `C'(C' u) > C' u`. -/
def bl (u : ℕ) : Prop := I.Cp u > u ∧ I.Cp (I.Cp u) > I.Cp u

instance (u : ℕ) : Decidable (I.ob u) := by unfold ob; infer_instance
instance (u : ℕ) : Decidable (I.bl u) := by unfold bl; infer_instance

/-- The type of the medium square `M(u₁, u₂)` of PLS-Labyrinth A (FGHS22 §4.1.4): on the diagonal
`u₁ = u₂` the orange-blue path of `u₁` turns (`LA4` if a blue path starts there, `LA2` if it ends),
above the diagonal nothing happens (`LA7`); below the diagonal, inside the horizontal range of
the blue path starting at `u₂` (i.e. `u₂ < u₁ ≤ C'(u₂)`), the square is `LA5`/`LA1`
(crossed by the vertical orange-blue path of `u₁`, with/without the blue path present) or
`LA3`/`LA6` (blue path traversing / restarting after a crossing); here the blue path is present
on entering column `u₁` iff `u₁ - 1 = u₂` or `u₁ - 1` has no orange-blue path. Outside that
range the square is `LA1` if `u₁` has an orange-blue path and `LA7` otherwise. -/
def mtype (u1 u2 : ℕ) : MedType :=
  if u1 = u2 then (if I.ob u1 then (if I.bl u1 then .LA4 else .LA2) else .LA7)
  else if u1 < u2 then .LA7
  else if I.bl u2 ∧ u1 ≤ I.Cp u2 then
    (if u1 - 1 = u2 ∨ ¬ I.ob (u1 - 1) then
      (if I.ob u1 then .LA5 else .LA3)
    else (if I.ob u1 then .LA1 else .LA6))
  else if I.ob u1 then .LA1 else .LA7

/-- The label of the local point `(i, j)` of a big square of type PLS-Labyrinth A. -/
def labA (i j : ℤ) : Colour × Arrow :=
  let c : ℤ := I.c
  let U : ℤ := I.U
  let L0 := c + 2 - 4 * U
  if L0 ≤ i ∧ i ≤ c + 2 ∧ c + 2 ≤ j ∧ j ≤ c + 2 + 4 * U then
    let dx := i - L0
    let dy := j - (c + 2)
    let kx := min (dx / 4) (U - 1)
    let u2 := min (dy / 4) (U - 1) + 1
    tget (medTmpl (I.mtype (U - kx).toNat u2.toNat)) (dx - 4 * kx) (dy - 4 * (u2 - 1))
  else if c - 3 ≤ i ∧ i ≤ c + 2 ∧ c - 3 ≤ j ∧ j ≤ c + 6 then tget tLAX2 (i - c + 3) (j - c + 3)
  else if i < c - 3 ∧ j = c - 1 then kD
  else if i < c - 3 ∧ j = c then oR
  else if i < c - 3 ∧ j = c + 1 then oU
  else if j < c - 3 ∧ i = c - 1 then kD
  else if j < c - 3 ∧ i = c then gR
  else if j < c - 3 ∧ i = c + 1 then gU
  else kL

/-- The label (colour and arrow) of the grid point `(X, Y)` of `{0, …, N}²` (coordinates
outside are clamped). -/
def gridPt (X Y : ℤ) : Colour × Arrow :=
  let X' := max 0 (min (I.N : ℤ) X)
  let Y' := max 0 (min (I.N : ℤ) Y)
  let K : ℤ := I.K
  let bx := min (X' / K) ((I.V : ℤ) - 1)
  let by' := min (Y' / K) ((I.V : ℤ) - 1)
  let i := X' - bx * K
  let j := Y' - by' * K
  match I.bigType (bx + 1).toNat (by' + 1).toNat with
  | .LA => I.labA i j
  | .LB => let p := I.labA (K - i) (K - j); (p.1.swap, p.2)
  | .G7 => tget tG7 (I.tau i 8) (I.tau j 8)
  | .O7 => tget tO7 (I.tau i 8) (I.tau j 8)
  | t => tget (bigTmpl t) (I.tau i 4) (I.tau j 4)

/-- The corner data of the construction: value of the regime of the colour, and gradient
prescribed by the arrow. -/
noncomputable def gridD (X Y : ℤ) : Corner := ptCorner (I.gridPt X Y) I.N X Y

/-- `v` is a vertex solution: `1` without (preprocessed) successor, or `v ≠ 1` with exactly one of
a successor and a predecessor. -/
def SolV (v : ℕ) : Prop :=
  (v = 1 ∧ I.Sp 1 = 1) ∨ (v ≠ 1 ∧ ((I.Sp v = v ∧ I.Pp v ≠ v) ∨ (I.Sp v ≠ v ∧ I.Pp v = v)))

/-- `u` is a solution of the preprocessed Iter instance: `C' u > u` and `C'(C' u) = C' u`. -/
def SolIter (u : ℕ) : Prop := I.Cp u > u ∧ I.Cp (I.Cp u) = I.Cp u

/-- The small square `[X, X+1] × [Y, Y+1]` lies in a solution region (FGHS22 §4.1.5): in a
big square `B(v, v)` of a vertex solution `v`, or in a medium square `M(u, u)` of an Iter
solution `u` inside a PLS-labyrinth of type `LA` (for `LB` the labyrinth is rotated by 180°). -/
def CellInRegion (X Y : ℤ) : Prop :=
  (∃ v : ℕ, 1 ≤ v ∧ v ≤ I.V ∧ I.SolV v ∧
    ((v : ℤ) - 1) * I.K ≤ X ∧ X + 1 ≤ ((v : ℤ) - 1) * I.K + I.K ∧
    ((v : ℤ) - 1) * I.K ≤ Y ∧ Y + 1 ≤ ((v : ℤ) - 1) * I.K + I.K) ∨
  (∃ v u : ℕ, 1 ≤ v ∧ v ≤ I.V ∧ 1 ≤ u ∧ u ≤ I.U ∧ I.SolIter u ∧ I.bigType v v = .LA ∧
    ((v : ℤ) - 1) * I.K + I.c + 2 - 4 * u ≤ X ∧ X + 1 ≤ ((v : ℤ) - 1) * I.K + I.c + 2 - 4 * u + 4 ∧
    ((v : ℤ) - 1) * I.K + I.c + 2 + 4 * ((u : ℤ) - 1) ≤ Y ∧
      Y + 1 ≤ ((v : ℤ) - 1) * I.K + I.c + 2 + 4 * ((u : ℤ) - 1) + 4) ∨
  (∃ v u : ℕ, 1 ≤ v ∧ v ≤ I.V ∧ 1 ≤ u ∧ u ≤ I.U ∧ I.SolIter u ∧ I.bigType v v = .LB ∧
    ((v : ℤ) - 1) * I.K + I.K - (I.c + 6 - 4 * u) ≤ X ∧
      X + 1 ≤ ((v : ℤ) - 1) * I.K + I.K - (I.c + 6 - 4 * u) + 4 ∧
    ((v : ℤ) - 1) * I.K + I.K - (I.c + 6 + 4 * ((u : ℤ) - 1)) ≤ Y ∧
      Y + 1 ≤ ((v : ℤ) - 1) * I.K + I.K - (I.c + 6 + 4 * ((u : ℤ) - 1)) + 4)

end AbsInst

end NetworkEquilibriumCLS.LinearNash.FGHS22


