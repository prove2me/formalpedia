-- Prove2me | Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
-- name    : CEPolytopeHard_Red
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:03.813614+00:00
-- url     : https://prove2.me/theorems/4b94acda-8e5a-51c1-b7ea-141a73cc7ca7
-- title:
--   Reduction data of Theorem 4: the constructed game, parameters, instance and answer maps
-- statement:
--   Explicit data of the reduction in the proof of Theorem 4 of Anagnostides, Daskalakis, Farina, Golowich, Sandholm and Zhang (Section 4, pp.19–25).
--
--   **The game.** Given a generalized circuit with gates $g_1,\dots,g_d$, a tolerance $\tau$, the Bernstein degree $p$, $r$ layers, $m$ interpolation levels, a base $b$, a weight $M$ and a padding count, `buildGame` is the multilinear polytope game with $q+2$ players, $q = 2p+1$: player $x$ (index $0$), player $y$ (index $1$) and copy players $2,\dots,q+1$. Every player's strategy set is the product of $D = rd$ copies of the polytope (13),
--   $$0\le x_a,t_a,w_{1,a},\dots,w_{m,a}\le 1,\quad w_{j,a}\le 2w_{j-1,a},\quad w_{j,a}\le 2(1-w_{j-1,a}),\quad t_a\ge x_a-\sum_{j=1}^m 4^{-j}w_{j,a},$$
--   with $w_{0,a}=x_a$, written as dense rows over the coordinates (slot $\cdot D + a$; slot $0$ is $x$, slot $1$ is $t$, slot $j+1$ is $w_j$); player $x$ also has `pad` trivial rows $0\le 1$. Coordinate $a=\ell d+i$ is node $i$ of layer $\ell$. The utilities are $(1+u)/3$ with the utilities $u$ of p.23:
--   $$u_x=\tfrac{2}{D(1+qM)}\langle x,y+M\textstyle\sum_j z^{(j)}\rangle-c(s_x),\quad u_y=\tfrac2D\langle y,\tilde g(z)\rangle-c(s_y),\quad u_j=\tfrac2D\langle z^{(j)},x\rangle-c(s_j),$$
--   $c(s)=D^{-1}\sum_a t_a$, where the copy map $\tilde g^{(\ell)}=(1-b^{-(\ell+1)})z^{(q,\ell)}+b^{-(\ell+1)}\tilde f(z^{(1,\ell)},\dots,z^{(2p,\ell)})$ is written as an explicit list of multilinear monomials: the products $\prod_j(\xi_jz_j+(1-\xi_j)(1-z_j))$ of the Bernstein copy map are expanded, the coefficient of $\prod_{j\in T}z_j$ being $\sum_{\xi\subseteq T}(-1)^{|T|-|\xi|}h_i(|\xi\cap[0,p)|/p,|\xi\cap[p,2p)|/p)$ (`coefT`).
--
--   **Parameters.** `mkParams` computes, for $\delta=\delta_c/\max(d,1)^e$: $p=\lceil(4\lambda/\tau)^2\rceil$, $r=\lceil128(L+1)^2/\delta^2\rceil(1+a)$ with $L=3\lambda$, $b$ as in (12), $\zeta=\delta/(16rb^r)$, $M$ and $\rho_0$ as in (18), and the least admissible $m\ge1$ (up to rounding) with $4^{-(m+1)}\le\rho_0^2/4$.
--
--   **Instance map.** `instMapCore` reads an input $1^a0s$, parses the circuit coded by $s$ and outputs the code of the game with $r=R_0(1+a)$ layers (support bound $K=2^a$) and padding $|s|$. `prefixBy h` is $s\mapsto 1^{h(|s|)}0s$.
--
--   **Answer map.** `decodePair` reads, from the code of a listed distribution over profiles of $n_0$ players, for every entry $e$ and layer $\ell$ the candidate assignment formed by coordinates $\ell d+i$ of player $x$'s strategy, and returns (encoded) the first candidate that takes values in $[0,1]$ and satisfies at least $(1-\gamma)d$ gates at tolerance $\tau$ (`checkQ`).
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665, Section 4, pp.19–25 (polytope (13), utilities p.23, parameters (12) and (18))

import Mathlib
import Definitions.hex_1e.hex_86.Def_CorrelatedAuctionComplexity_Main_BinaryCodec
import Definitions.hex_a0.hex_dd.Def_CEPolytopeHard_lenList
import Definitions.hex_87.hex_ec.Def_CEPolytopeHard_MLGame
import Definitions.hex_b6.hex_18.Def_CEPolytopeHard_MLGame_encode
import Definitions.hex_21.hex_e3.Def_CEPolytopeHard_GCircuit
import Definitions.hex_a9.hex_f9.Def_CEPolytopeHard_gcircuitProblem

set_option autoImplicit false

/-!
# The reduction of Theorem 4: from generalized circuits to correlated equilibria

Explicit data of the reduction in the proof of Theorem 4 (Anagnostides–Daskalakis–Farina–
Golowich–Sandholm–Zhang, *The Complexity of Correlated Equilibria Beyond Normal-Form Games*,
arXiv:2605.17665, Section 4, pp.19–25): the multilinear polytope game built from a generalized
circuit, its parameters, the instance map and the answer (decoding) map.
-/

namespace CEPolytopeHard.Red

open CorrelatedAuctionComplexity.Main

/-- clipping to `[0, 1]` over `ℚ` -/
def clipQ (x : ℚ) : ℚ := max 0 (min x 1)

/-- the rational gate maps `h_i` of p.20 (the rational version of `gateMap`) -/
def hQ (τ : ℚ) : GGate → ℚ → ℚ → ℚ
  | .const β => fun _ _ => clipQ β
  | .scale β _ => fun a _ => clipQ (β * a)
  | .copy _ => fun a _ => clipQ a
  | .add _ _ => fun a b => clipQ (a + b)
  | .sub _ _ => fun a b => clipQ (a - b)
  | .cmp _ _ => fun a b => clipQ (1 / 2 + (b - a) / (2 * τ))

/-- `λ = max(1, 1/(2τ))` over `ℚ` -/
def lamQ (τ : ℚ) : ℚ := max 1 (1 / (2 * τ))

/-- the Bernstein degree `p = ⌈(4λ/τ)²⌉` -/
def pOf (τ : ℚ) : ℕ := ⌈(4 * lamQ τ / τ) ^ 2⌉₊

/-- the subsets `T ⊆ {0, …, 2p−1}` (as sorted lists) whose positions refer to existing inputs of
`g`: positions `< p` read input `a`, positions `≥ p` read input `b` -/
def subsetsFor (p : ℕ) (g : GGate) : List (List ℕ) :=
  (List.range (2 * p)).sublists.filter fun T =>
    T.all fun j => (decide (j < p) && g.argA.isSome) || (decide (p ≤ j) && g.argB.isSome)

/-- the node read at position `j` of the copy map -/
def inputOf (p : ℕ) (g : GGate) (j : ℕ) : ℕ := if j < p then g.argA.getD 0 else g.argB.getD 0

/-- the coefficient of the multilinear monomial `∏_{j ∈ T} z_j` in the expansion of the copy
map `f̃_i` (expansion of `∏_j (ξ_j z_j + (1 − ξ_j)(1 − z_j))`) -/
def coefT (τ : ℚ) (p : ℕ) (g : GGate) (T : List ℕ) : ℚ :=
  (T.sublists.map fun ξ => (-1 : ℚ) ^ (T.length - ξ.length) *
    hQ τ g (((ξ.filter fun j => decide (j < p)).length : ℚ) / p)
      (((ξ.filter fun j => decide (p ≤ j)).length : ℚ) / p)).sum

/-- a dense row of length `dim` -/
def denseRow (dim : ℕ) (c : ℕ → ℚ) : List ℚ := (List.range dim).map c

/-- index of `w_j` (with `w_0 = x`) of coordinate `a`: slot `0` is `x`, slot `1` is `t`, slot
`j + 1` is `w_j` for `j ≥ 1`; index `= slot · D + a` -/
def wix (D : ℕ) (j a : ℕ) : ℕ := (if j = 0 then 0 else j + 1) * D + a

/-- the inequality rows of the polytope (13) for coordinate `a` -/
def rowsFor (D m : ℕ) (a : ℕ) : List (List ℚ × ℚ) :=
  let dim := D * (m + 2)
  let u (c : ℕ) (v : ℚ) : List ℚ := denseRow dim fun c' => if c' = c then v else 0
  let two (c₁ : ℕ) (v₁ : ℚ) (c₂ : ℕ) (v₂ : ℚ) : List ℚ :=
    denseRow dim fun c' => (if c' = c₁ then v₁ else 0) + (if c' = c₂ then v₂ else 0)
  [(u a (-1), 0), (u a 1, 1), (u (D + a) (-1), 0), (u (D + a) 1, 1)] ++
  (List.range m).flatMap (fun j => [(u (wix D (j + 1) a) (-1), 0), (u (wix D (j + 1) a) 1, 1),
      (two (wix D (j + 1) a) 1 (wix D j a) (-2), 0), (two (wix D (j + 1) a) 1 (wix D j a) 2, 2)]) ++
  [(denseRow dim (fun c' => if c' % D ≠ a then 0 else
      if c' / D = 0 then 1 else if c' / D = 1 then -1 else -((1 : ℚ) / 4) ^ (c' / D - 1)), 0)]

/-- the rows of a player: `D` copies of (13), plus `pad` trivial rows `0 ≤ 1` for player `x` -/
def playerRows (D m pad : ℕ) (isX : Bool) : List (List ℚ × ℚ) :=
  (List.range D).flatMap (rowsFor D m) ++
    (if isX then List.replicate pad (List.replicate (D * (m + 2)) 0, 1) else [])

/-- monomials of `(1 + u_x)/3`, `u_x = 2/(D(1+qM)) ⟨x, y + M ∑_j z_j⟩ − c(s_x)` -/
def monosX (D q M : ℕ) : List (ℚ × List (ℕ × ℕ)) :=
  ((1 : ℚ) / 3, []) :: (List.range D).flatMap fun a =>
    (((2 : ℚ) / (3 * (D : ℚ) * (1 + (q : ℚ) * M)), [(0, a), (1, a)]) ::
      (List.range q).map (fun j => ((2 : ℚ) * M / (3 * (D : ℚ) * (1 + (q : ℚ) * M)),
        [(0, a), (2 + j, a)]))) ++
    [((-1 : ℚ) / (3 * (D : ℚ)), [(0, D + a)])]

/-- monomials of `(1 + u_j)/3`, `u_j = 2/D ⟨z_j, x⟩ − c(s_j)` (copy player `j`) -/
def monosCopy (D j : ℕ) : List (ℚ × List (ℕ × ℕ)) :=
  ((1 : ℚ) / 3, []) :: (List.range D).flatMap fun a =>
    [((2 : ℚ) / (3 * (D : ℚ)), [(2 + j, a), (0, a)]),
      ((-1 : ℚ) / (3 * (D : ℚ)), [(2 + j, D + a)])]

/-- monomials of `(1 + u_y)/3`, `u_y = 2/D ⟨y, g̃(z)⟩ − c(s_y)`, with the copy map `g̃` expanded
into multilinear monomials; coordinate `a = ℓ·d + i` is layer `ℓ`, node `i` -/
def monosY (τ : ℚ) (p r d b : ℕ) (gates : List GGate) : List (ℚ × List (ℕ × ℕ)) :=
  ((1 : ℚ) / 3, []) :: (List.range r).flatMap fun ℓ => (List.range d).flatMap fun i =>
    ((2 * (1 - 1 / (b : ℚ) ^ (ℓ + 1)) / (3 * ((r * d : ℕ) : ℚ)),
        [(1, ℓ * d + i), (2 + 2 * p, ℓ * d + i)]) ::
      (subsetsFor p (gates.getD i (.const 0))).map (fun T =>
        (2 * (1 / (b : ℚ) ^ (ℓ + 1)) * coefT τ p (gates.getD i (.const 0)) T /
            (3 * ((r * d : ℕ) : ℚ)),
          (1, ℓ * d + i) :: T.map fun j => (2 + j, ℓ * d + inputOf p (gates.getD i (.const 0)) j)))) ++
    [((-1 : ℚ) / (3 * ((r * d : ℕ) : ℚ)), [(1, r * d + (ℓ * d + i))])]

/-- **The game of the proof of Theorem 4** (pp.21–23): players `x` (index 0), `y` (index 1) and
`q = 2p + 1` copy players (indices `2, …, q + 1`), each with strategy set the product of `D = r·d`
copies of the polytope (13) (dimension `D(m+2)`), and the utilities `(1 + u)/3` of p.23. -/
def buildGame (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate) : MLGame where
  players :=
    { dim := r * d * (m + 2), rows := playerRows (r * d) m pad true,
      monos := monosX (r * d) (2 * p + 1) M } ::
    { dim := r * d * (m + 2), rows := playerRows (r * d) m pad false,
      monos := monosY τ p r d b gates } ::
    (List.range (2 * p + 1)).map fun j =>
      { dim := r * d * (m + 2), rows := playerRows (r * d) m pad false,
        monos := monosCopy (r * d) j }

/-! ## Parsing a circuit code -/

/-- the gate whose code starts at position `pos`, and the length of its code -/
def readGate (ns : List ℕ) (pos : ℕ) : GGate × ℕ :=
  match ns.getD pos 0 with
  | 0 => (.const (ratAt ns (pos + 1)), 3)
  | 1 => (.scale (ratAt ns (pos + 1)) (ns.getD (pos + 3) 0), 4)
  | 2 => (.copy (ns.getD (pos + 1) 0), 2)
  | 3 => (.add (ns.getD (pos + 1) 0) (ns.getD (pos + 2) 0), 3)
  | 4 => (.sub (ns.getD (pos + 1) 0) (ns.getD (pos + 2) 0), 3)
  | _ => (.cmp (ns.getD (pos + 1) 0) (ns.getD (pos + 2) 0), 3)

/-- the gates read from the natural-number list of a circuit code `d :: codes` -/
def parseGates (ns : List ℕ) : List GGate :=
  ((List.range (min (ns.getD 0 0) ns.length)).foldl
    (fun (acc : List GGate × ℕ) _ =>
      (acc.1 ++ [(readGate ns acc.2).1], acc.2 + (readGate ns acc.2).2)) ([], 1)).1

/-! ## Parameters (12), (18) -/

/-- `δ = δc / max(d,1)^e` -/
def deltaOf (δc : ℚ) (e d : ℕ) : ℚ := δc / ((max d 1 : ℕ) : ℚ) ^ e

/-- the Lipschitz constant `L = 3λ` -/
def LQ (τ : ℚ) : ℚ := 3 * lamQ τ

/-- `⌈128 (L+1)²/δ²⌉` -/
def R0Of (τ δ : ℚ) : ℕ := ⌈128 * (LQ τ + 1) ^ 2 / δ ^ 2⌉₊

/-- the base `b` of (12) -/
def bOf (τ δ : ℚ) : ℕ := ⌈max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3)⌉₊

/-- `ζ = δ/(16 r b^r)` -/
def zetaOf (δ : ℚ) (r b : ℕ) : ℚ := δ / (16 * (r : ℚ) * (b : ℚ) ^ r)

/-- `M = ⌈64(3q+1)²/ζ²⌉` -/
def MOf (q : ℕ) (ζ : ℚ) : ℕ := ⌈64 * (3 * (q : ℚ) + 1) ^ 2 / ζ ^ 2⌉₊

/-- `ρ₀ = ζ/(32(q+1)M)` -/
def rho0Of (q M : ℕ) (ζ : ℚ) : ℚ := ζ / (32 * ((q : ℚ) + 1) * (M : ℚ))

/-- a positive `m` with `4^{−(m+1)} ≤ ρ₀²/4` -/
def mOf (ρ₀ : ℚ) : ℕ := max 1 (Nat.clog 4 ⌈1 / ρ₀ ^ 2⌉₊)

/-- the parameters of the construction -/
structure Params where
  p : ℕ
  r : ℕ
  m : ℕ
  b : ℕ
  M : ℕ

/-- the parameters for tolerance `τ`, precision rule `δ = δc/max(d,1)^e`, `r = R0·(1 + a)`
layers (support bound `K = 2^a`), and `d` nodes -/
def mkParams (τ δc : ℚ) (e a d : ℕ) : Params :=
  let p := pOf τ
  let δ := deltaOf δc e d
  let r := R0Of τ δ * (1 + a)
  let b := bOf τ δ
  let ζ := zetaOf δ r b
  let M := MOf (2 * p + 1) ζ
  ⟨p, r, mOf (rho0Of (2 * p + 1) M ζ), b, M⟩

/-- the game built from the gate list, with `pad = n` -/
def gameOf (τ δc : ℚ) (e a n : ℕ) (gates : List GGate) : MLGame :=
  let P := mkParams τ δc e a gates.length
  buildGame τ P.p P.r gates.length P.m P.b P.M n gates

/-- **The instance map** on inputs `1^a 0 s`: the code of the game built from the circuit coded
by `s`, with `r = R0·(1 + a)` layers and `pad = |s|`. -/
def instMapCore (τ δc : ℚ) (e : ℕ) (w : Bits) : Bits :=
  let a := (w.takeWhile id).length
  let s := w.drop (a + 1)
  (gameOf τ δc e a s.length (parseGates ((unpack s).getD []))).encode

/-- the prefix map `s ↦ 1^{h(|s|)} 0 s` -/
def prefixBy (h : ℕ → ℕ) (s : Bits) : Bits := List.replicate (h s.length) true ++ false :: s

/-! ## The answer map -/

/-- value of node `a` in a rational assignment (`0` out of range) -/
def valQ (gs : List GGate) (v : List ℚ) (a : ℕ) : ℚ := if a < gs.length then v.getD a 0 else 0

/-- gate satisfaction at tolerance `τ` over `ℚ` -/
def gateSatQ (τ : ℚ) (gs : List GGate) (v : List ℚ) (i : ℕ) : Bool :=
  match gs.getD i (.const 0) with
  | .const β => decide (|v.getD i 0 - β| ≤ τ)
  | .scale β a => decide (|v.getD i 0 - β * valQ gs v a| ≤ τ)
  | .copy a => decide (|v.getD i 0 - valQ gs v a| ≤ τ)
  | .add a b => decide (|v.getD i 0 - min (valQ gs v a + valQ gs v b) 1| ≤ τ)
  | .sub a b => decide (|v.getD i 0 - max (valQ gs v a - valQ gs v b) 0| ≤ τ)
  | .cmp a b => decide ((valQ gs v a < valQ gs v b - τ → 1 - τ ≤ v.getD i 0) ∧
      (valQ gs v b + τ < valQ gs v a → v.getD i 0 ≤ τ))

/-- the answer check: values in `[0,1]` and at least `(1 − γ)d` satisfied gates -/
def checkQ (τ γ : ℚ) (gs : List GGate) (v : List ℚ) : Bool :=
  v.all (fun x => decide (0 ≤ x ∧ x ≤ 1)) &&
    decide ((1 - γ) * (gs.length : ℚ) ≤
      (((List.range gs.length).filter (gateSatQ τ gs v)).length : ℚ))

/-- the candidate assignment read from entry `e`, layer `ℓ` of an answer code (stride `S`) -/
def candAt (ns : List ℕ) (S d e ℓ : ℕ) : List ℚ :=
  (List.range d).map fun i => ratAt ns (1 + e * S + 4 + 2 * (ℓ * d + i))

/-- **The answer map**: from the circuit code `s` and a distribution code `t` over profiles of
`n₀` players, the first candidate (entry `e`, layer `ℓ`, read from player `x`'s strategy) passing
`checkQ`, encoded as a gcircuit answer. -/
def decodePair (τ γ : ℚ) (n₀ : ℕ) (st : Bits × Bits) : Bits :=
  let gs := parseGates ((unpack st.1).getD [])
  let ns := (unpack st.2).getD []
  let S := 3 + n₀ * (1 + 2 * ns.getD 4 0)
  match ((List.range ns.length).flatMap fun e =>
      (List.range ns.length).map fun ℓ => candAt ns S gs.length e ℓ).find? (checkQ τ γ gs) with
  | some v => pack (lenList ratCode v)
  | none => []

end CEPolytopeHard.Red


