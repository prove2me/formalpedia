-- Prove2me | Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet
-- name    : NetworkEquilibriumCLS_LinearNash_DissNet
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:20.962649+00:00
-- url     : https://prove2.me/theorems/e11ef38d-9fda-5783-bf26-2c997dfeea23
-- title:
--   The graph $G_C$ of Tscheuschner's Theorem 4.4.2 (Circuit-Flip $\le_{PLS}$ Local Max-Cut)
-- statement:
--   This file defines the biased network `dissNet D` built from a normal-form NOR circuit $D$ (Circuit-Flip, `NorCkt`) in the proof of Tscheuschner's Theorem 4.4.2. It also defines the decoder `dissDecode`.
--
--   **Core (Types 2–7, pp.98–103).** The network contains two copies $\kappa\in\{0,1\}$ of the circuit. Copy $\kappa$ has:
--
--   1. input nodes $x^\kappa_k$;
--   2. for each gate $G_i$, the 29-node subgraph $S^\kappa_i$ of Fig. 4.5: $g$, $\alpha_{1,2}$, $\beta_{1..3}$, $\gamma_{1..3}$, $u_{1..12}$, $\sigma_{1,2}$, $\tau_{1,2}$, $\pi$, $\varphi$ and $\delta_{1,2}$, with the weights of Fig. 4.5 multiplied by $2^{12i-2}$;
--   3. the nodes $u_{i,13..16}$ of Fig. 4.7;
--   4. the check chains $y^\kappa_j$ and $z^\kappa_j$;
--   5. for each input $k$, the better-neighbour transfer nodes $\hat d$, $\theta_{1,2}$, $\eta$ and $\lambda$ of Fig. 4.8.
--
--   There are also the comparison nodes $d^0,d^1$ and the nodes $U^0,U^1$. Edge Types 2, 3–4, 5, 6 and 7 get scales $s_2>s_{34}>s_5>s_6>s_7$. Each scale exceeds eight times the total weight of all lighter edges, as on pp.99–100.
--
--   **Bias gadgets (Types 8–15, pp.103–106).** These are realised as NOR gadgets (`BNet`):
--
--   1. Type 8 biases $x^\kappa_k$ to the colour of $\lambda^\kappa_k$.
--   2. Type 9 biases the check chains $y^\kappa,z^\kappa$ to their unnatural values exactly when the circuit comparison $C(x^0)<C(x^1)$ (resp. $\ge$) holds, the better neighbour $w(x^{1-\kappa})$ equals the colours of $\lambda^\kappa$, and these differ from $x^\kappa$.
--   3. Type 10 biases $U^0,U^1$ by the comparison and $y^0_1,y^1_1$.
--   4. Types 12, 13 and 14 bias the gate-subgraph nodes by the check chain, as specified on pp.104–106.
--   5. Type 15 biases $g_i$ to $\alpha_{i,1}\wedge\alpha_{i,2}$.
--
--   Type 11 is omitted. The scales satisfy $b_8>b_9>b_{10}>b_{12}>b_{13}>b_{14}>b_{15}=1$, each eight times the total weight of the lighter gadgets, and all gadgets together weigh less than $s_7/8$. The constant edge $T$–$F$ (Type 1) is added by `BNet.compileW`.
--
--   **Decoder.** `dissDecode D c` reads the input $x^0$ of copy $0$: bit $k$ is $1$ iff $x^0_k$ has a colour different from $F$.
--
--   This is the instance map of the PLS reduction CIRCUIT FLIP $\le$ LOCAL MAX-CUT. The analysis (Lemmas 4.4.3–4.4.25 and the final case analysis, pp.106–118) shows that every robust local optimum decodes to a local optimum of the circuit.
--
--   **Formalization Note** The graph is the undegraded graph of Section 4.4: comparing nodes stay single nodes and Section 4.3 is not used. Types 8 and 15 use their simplified unconditional forms. The bias functions are written as explicit NOR programs (`Bld`), in which a copy of $D$ is evaluated gate by gate.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2, construction of $G_C$: Types 1–15 of edges and gadgets, Figures 4.4–4.10, printed pp.98–106 (PDF pp.108–116)

import Mathlib
import Definitions.hex_8b.hex_95.Def_NetworkEquilibriumCLS_LinearNash_DissBNet
import Definitions.hex_37.hex_ee.Def_NetworkEquilibriumCLS_LinearNash_NorFlip

namespace NetworkEquilibriumCLS.LinearNash.Diss

open NetworkEquilibriumCLS.LinearNash

/-! ### Vertex layout of the graph `G_C` (Tscheuschner, proof of Theorem 4.4.2, pp.98–106)
Vertex `0` = `T` (constant 1, black), `1` = `F` (constant 0), `2+κ` = `d^κ`, `4+κ` = `U^κ`
(the nodes `u^κ` of Fig 4.4), then two copies `κ = 0, 1` of a block. -/

section Layout
variable (D : NorCkt)

/-- Size of the block of one copy. -/
def blkSize : ℕ := 6 * D.n + 33 * D.N + 4 * D.m + 4
def base (κ : ℕ) : ℕ := 6 + κ * blkSize D
/-- Number of core vertices. -/
def nV : ℕ := 6 + 2 * blkSize D
def vd (κ : ℕ) : ℕ := 2 + κ
def vU (κ : ℕ) : ℕ := 4 + κ
/-- input node `x^κ_k`, `1 ≤ k ≤ n`. -/
def vx (κ k : ℕ) : ℕ := base D κ + (k - 1)
/-- node `t` of the gate subgraph `S^κ_i` (Fig 4.5): `t = 0` g, `1,2` α₁,α₂, `3,4,5` β₁,β₂,β₃,
`6,7,8` γ₁,γ₂,γ₃, `8+j` u_j (`1 ≤ j ≤ 12`), `21,22` σ₁,σ₂, `23,24` τ₁,τ₂, `25` π, `26` φ,
`27,28` δ₁,δ₂. -/
def vg (κ i t : ℕ) : ℕ := base D κ + D.n + 29 * (i - 1) + t
/-- nodes `u^κ_{i,j}`, `13 ≤ j ≤ 16`, `1 ≤ i ≤ m` (Fig 4.7). -/
def vu (κ i j : ℕ) : ℕ := base D κ + D.n + 29 * D.N + 4 * (i - 1) + (j - 13)
/-- `y^κ_j`, `z^κ_j`, `0 ≤ j ≤ 2N+1` (Fig 4.6). -/
def vy (κ j : ℕ) : ℕ := base D κ + D.n + 29 * D.N + 4 * D.m + j
def vz (κ j : ℕ) : ℕ := base D κ + D.n + 29 * D.N + 4 * D.m + (2 * D.N + 2) + j
/-- Type 6/7 nodes for `1 ≤ k ≤ n`: `t = 0` d̂, `1,2` θ₁,θ₂, `3` η, `4` λ (Figs 4.9, 4.10). -/
def v7 (κ k t : ℕ) : ℕ :=
  base D κ + D.n + 29 * D.N + 4 * D.m + 2 * (2 * D.N + 2) + 5 * (k - 1) + t
/-- The node representing the wire `r` of `D` in copy `κ` (gate `g^κ_r` or input `x^κ_{r-N}`). -/
def vref (κ r : ℕ) : ℕ := if r ≤ D.N then vg D κ r 0 else vx D κ (r - D.N)

end Layout

/-! ### Edges of Types 2–7 with relative weights (Figs 4.4–4.10). -/

section Edges
variable (D : NorCkt)

def e2 : List (ℕ × ℕ × ℕ) :=
  [(vd 0, vU 0, 1), (vU 0, vU 1, 1), (vU 1, vd 1, 1), (0, vd 0, 1), (0, vd 1, 1)]

/-- Fig 4.5 (Type 3), gate `i` of copy `κ`, relative weights including `2^{12i-2}`. -/
def e3 (κ i : ℕ) : List (ℕ × ℕ × ℕ) :=
  let g := vg D κ i
  let I1 := vref D κ (D.inp i).1
  let I2 := vref D κ (D.inp i).2
  let u := fun j => g (8 + j)
  ([(I1, 0, 11), (I1, g 1, 11), (g 1, 0, 10), (g 1, g 3, 10), (g 3, 1, 10),
    (g 3, u 1, 9), (u 1, u 2, 9), (u 2, g 0, 9), (g 0, u 3, 9), (u 3, u 4, 9), (u 4, g 6, 9),
    (g 3, g 6, 9), (g 6, 1, 8),
    (I2, 0, 3), (I2, g 2, 3), (g 2, 0, 2), (g 2, g 4, 2), (g 4, 1, 2),
    (g 4, u 5, 1), (u 5, u 6, 1), (u 6, g 0, 1), (g 0, u 7, 1), (u 7, u 8, 1), (u 8, g 7, 1),
    (g 4, g 7, 1), (g 7, 1, 0),
    (I1, 1, 9), (I1, g 21, 9), (g 21, 1, 8), (g 21, g 23, 8), (g 23, 0, 7), (g 23, g 25, 7),
    (g 25, 1, 6), (g 25, g 26, 6), (g 26, 0, 5), (g 26, g 27, 5), (g 27, 1, 5),
    (g 27, g 28, 4), (g 27, g 5, 4), (g 28, g 5, 4),
    (I2, 1, 7), (I2, g 22, 7), (g 22, 1, 6), (g 22, g 24, 6), (g 24, 0, 5), (g 24, g 28, 5),
    (g 28, 1, 5),
    (g 5, u 9, 3), (u 9, u 10, 3), (u 10, g 0, 3), (g 0, u 11, 3), (u 11, u 12, 3), (u 12, g 8, 3),
    (g 5, g 8, 3), (g 8, 0, 2)] : List (ℕ × ℕ × ℕ)).map
    (fun e => (e.1, e.2.1, 2 ^ (12 * i - 2) * 2 ^ e.2.2))

/-- Fig 4.6 (Type 4), the part attached to gate `i` of copy `κ` (absolute relative weights). -/
def e4 (κ i : ℕ) : List (ℕ × ℕ × ℕ) :=
  let y := vy D κ
  let z := vz D κ
  [(vg D κ i 6, z (2 * i + 1), 2 ^ (12 * i + 6)), (vg D κ i 8, y (2 * i), 2 ^ (12 * i)),
   (vg D κ i 7, z (2 * i), 2 ^ (12 * i - 2)),
   (y (2 * i + 1), 0, 2 ^ (4 * i + 5)), (y (2 * i + 1), z (2 * i + 1), 2 ^ (4 * i + 5)),
   (z (2 * i + 1), 1, 2 ^ (12 * i + 6) + 2 ^ (4 * i + 4)), (z (2 * i + 1), y (2 * i), 2 ^ (4 * i + 4)),
   (y (2 * i), 0, 2 ^ (12 * i) + 2 ^ (4 * i + 3)), (y (2 * i), z (2 * i), 2 ^ (4 * i + 3)),
   (z (2 * i), 1, 2 ^ (12 * i - 2) + 2 ^ (4 * i + 2)), (z (2 * i), y (2 * i - 1), 2 ^ (4 * i + 2))]

/-- Fig 4.6 (Type 4), top and bottom of the chain of copy `κ`. -/
def e4b (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  let y := vy D κ
  let z := vz D κ
  [(y (2 * D.N + 1), 1, 2 ^ (4 * D.N + 6)),
   (y 1, 0, 2 ^ 5), (y 1, z 1, 2 ^ 5), (z 1, 1, 2 ^ 4), (z 1, y 0, 2 ^ 4),
   (y 0, 0, 2 ^ 2), (y 0, z 0, 2 ^ 2), (y 0, vd κ, 2 ^ 3), (vd κ, 1, 2 ^ 3),
   (z 0, 1, 1), (z 0, 1, 1), (z 0, vd (1 - κ), 2), (vd (1 - κ), 0, 2)]

def e34 : List (ℕ × ℕ × ℕ) :=
  [0, 1].flatMap fun κ => e4b D κ ++ (List.range D.N).flatMap fun t => e3 D κ (t + 1) ++ e4 D κ (t + 1)

/-- Figs 4.7, 4.8 (Type 5). -/
def e5 : List (ℕ × ℕ × ℕ) :=
  [(vd 0, 0, 1), (vd 0, 0, 1), (vd 1, 1, 1), (vd 1, 1, 1)] ++
  [0, 1].flatMap fun κ => (List.range D.m).flatMap fun t =>
    let i := t + 1
    let w := 4 ^ i
    [(vg D κ i 0, 1, w), (vg D κ i 0, vu D κ i 13, w), (vu D κ i 13, vu D κ i 14, w),
     (vu D κ i 14, vd κ, w), (vg D κ (D.m + i) 0, 0, w), (vg D κ (D.m + i) 0, vu D κ i 15, w),
     (vu D κ i 15, vu D κ i 16, w), (vu D κ i 16, vd (1 - κ), w)]

/-- Fig 4.9 (Type 6). -/
def e6 : List (ℕ × ℕ × ℕ) :=
  [0, 1].flatMap fun κ => (List.range D.n).flatMap fun t =>
    [(0, vd κ, 4 ^ (t + 1)), (v7 D κ (t + 1) 0, vd κ, 4 ^ (t + 1))]

/-- Fig 4.10 (Type 7); `η^κ_k` is joined to `λ^{1-κ}_k`. -/
def e7 : List (ℕ × ℕ × ℕ) :=
  [0, 1].flatMap fun κ => (List.range D.n).flatMap fun t =>
    let k := t + 1
    let w := 4 ^ k
    let a := v7 D κ k
    let w1 := vg D κ (2 * D.m + k) 0
    let w2 := vg D κ (2 * D.m + D.n + k) 0
    [(vd κ, a 1, w), (vd κ, 1, w), (1, a 1, w), (a 1, w1, 1), (a 1, a 3, 2), (w1, a 3, 1),
     (w2, a 3, 1), (a 2, w2, 1), (a 2, a 3, 2), (a 2, a 0, 2), (a 2, 0, 2),
     (a 3, v7 D (1 - κ) k 4, 1)]

end Edges

/-! ### NOR-circuit builder for the bias gadgets. Wire refs are absolute (inputs first). -/

/-- A partial gate list together with the number of gadget inputs. -/
structure Bld where
  k : ℕ
  gs : List (ℕ × ℕ)

namespace Bld
def nor (B : Bld) (a b : ℕ) : Bld × ℕ := (⟨B.k, B.gs ++ [(a, b)]⟩, B.k + B.gs.length)
def not (B : Bld) (a : ℕ) : Bld × ℕ := B.nor a a
def and (B : Bld) (a b : ℕ) : Bld × ℕ :=
  let p := B.not a; let q := p.1.not b; q.1.nor p.2 q.2
def or (B : Bld) (a b : ℕ) : Bld × ℕ := let p := B.nor a b; p.1.not p.2
def xor (B : Bld) (a b : ℕ) : Bld × ℕ :=
  let p := B.or a b; let q := p.1.and a b; let r := q.1.not q.2; r.1.and p.2 r.2
def eqb (B : Bld) (a b : ℕ) : Bld × ℕ := let p := B.xor a b; p.1.not p.2
/-- `(s ∧ a) ∨ (¬s ∧ b)`. -/
def mux (B : Bld) (s a b : ℕ) : Bld × ℕ :=
  let p := B.and s a; let q := p.1.not s; let r := q.1.and q.2 b; r.1.or p.2 r.2
/-- Append a copy of the gates of `D`, in the order `G_N, …, G_1`, with input `X_k` read from
wire `xin k`. Gate `G_i` lands on wire `B.k + B.gs.length + (N - i)`. -/
def evalD (B : Bld) (D : NorCkt) (xin : ℕ → ℕ) : Bld :=
  let s := B.k + B.gs.length
  let src := fun r => if r ≤ D.N then s + (D.N - r) else xin (r - D.N)
  ⟨B.k, B.gs ++ (List.range D.N).map (fun t => (src (D.inp (D.N - t)).1, src (D.inp (D.N - t)).2))⟩
/-- Strict comparison `a < b` of two bit vectors given LSB first as wire pairs `(aᵢ, bᵢ)`,
starting from the wire `lt0` (constant false). -/
def ltBits (B : Bld) (lt0 : ℕ) (ab : List (ℕ × ℕ)) : Bld × ℕ :=
  ab.foldl (fun acc p =>
    let q := acc.1.not p.1
    let r := q.1.and q.2 p.2
    let e := r.1.eqb p.1 p.2
    let f := e.1.and e.2 acc.2
    f.1.or r.2 f.2) (B, lt0)
/-- Conjunction of the bitwise equalities of the wire pairs, starting from wire `t0` (true). -/
def eqVec (B : Bld) (t0 : ℕ) (ab : List (ℕ × ℕ)) : Bld × ℕ :=
  ab.foldl (fun acc p => let e := acc.1.eqb p.1 p.2; e.1.and acc.2 e.2) (B, t0)
end Bld

/-! ### The bias gadgets (Types 8–15, pp.103–106), with scale `1`; scales are set below. -/

section Gadgets
variable (D : NorCkt)

/-- Biases `same` to the colour of `src` and `opp` to the opposite colour. -/
def copyGad (src : ℕ) (same opp : List ℕ) : Gadget :=
  ⟨[src], [(0, 0), (1, 1)], same.map (fun v => (1, v)) ++ opp.map (fun v => (2, v)), 1⟩

/-- Type 8 (simplified, see PLAN2): `x^κ_k` is biased to `c(λ^κ_k)`. -/
def gad8 : List Gadget :=
  [0, 1].flatMap fun κ => (List.range D.n).map fun t => copyGad (v7 D κ (t + 1) 4) [vx D κ (t + 1)] []

/-- Common prefix of Types 9 and 10: evaluate `D` on `x⁰` (wires `0..n-1`) and `x¹`
(wires `n..2n-1`) and compare the values; returns the builder, the wire of `C(x⁰) < C(x¹)`. -/
def cmpPart (k : ℕ) (fw : ℕ) : Bld × ℕ :=
  let B0 : Bld := ⟨k, []⟩
  let B1 := B0.evalD D (fun kk => kk - 1)
  let B2 := B1.evalD D (fun kk => D.n + kk - 1)
  let r0 := fun i => k + (D.N - i)
  let r1 := fun i => k + D.N + (D.N - i)
  B2.ltBits fw ((List.range D.m).map fun t => (r0 (t + 1), r1 (t + 1)))

/-- Type 9: the nodes `y^κ_j, z^κ_j` are biased to their unnatural values iff
(κ = 0) `C(x⁰) < C(x¹) ∧ w(x¹) = c(λ⁰) ∧ c(λ⁰) ≠ c(x⁰)`, resp.
(κ = 1) `C(x⁰) ≥ C(x¹) ∧ w(x⁰) = c(λ¹) ∧ c(λ¹) ≠ c(x¹)`. Inputs `x⁰, x¹, λ^κ, F`. -/
def gad9 (κ : ℕ) : Gadget :=
  let n := D.n
  let k := 3 * n + 1
  let fw := 3 * n
  let r0 := fun i => k + (D.N - i)
  let r1 := fun i => k + D.N + (D.N - i)
  let p := cmpPart D k fw
  let q := p.1.not fw                                   -- constant true
  let ge := q.1.not p.2                                 -- C(x⁰) ≥ C(x¹)
  let selw := if κ = 0 then p.2 else ge.2
  let wv := fun i => if κ = 0 then r1 (2 * D.m + i) else r0 (2 * D.m + i)
  let xv := fun i => if κ = 0 then i - 1 else n + i - 1
  let e1 := ge.1.eqVec q.2 ((List.range n).map fun t => (wv (t + 1), 2 * n + t))
  let e2 := e1.1.eqVec q.2 ((List.range n).map fun t => (2 * n + t, xv (t + 1)))
  let ne := e2.1.not e2.2
  let a1 := ne.1.and selw e1.2
  let un := a1.1.and a1.2 ne.2
  let nun := un.1.not un.2
  ⟨(List.range n).map (fun t => vx D 0 (t + 1)) ++ (List.range n).map (fun t => vx D 1 (t + 1)) ++
      (List.range n).map (fun t => v7 D κ (t + 1) 4) ++ [1],
    nun.1.gs,
    (List.range (2 * D.N + 2)).map (fun j => (un.2, vy D κ j)) ++
      (List.range (2 * D.N + 2)).map (fun j => (nun.2, vz D κ j)), 1⟩

/-- Type 10: if `C(x⁰) ≥ C(x¹)` then `U⁰ ← c(y⁰₁)`, `U¹ ← ¬c(y⁰₁)`; otherwise `U¹ ← c(y¹₁)`,
`U⁰ ← ¬c(y¹₁)`. Inputs `x⁰, x¹, y⁰₁, y¹₁, F`. -/
def gad10 : Gadget :=
  let n := D.n
  let k := 2 * n + 3
  let fw := 2 * n + 2
  let p := cmpPart D k fw
  let ge := p.1.not p.2
  let ny0 := ge.1.not (2 * n)
  let ny1 := ny0.1.not (2 * n + 1)
  let t0 := ny1.1.mux ge.2 (2 * n) ny1.2       -- target of U⁰
  let t1 := t0.1.mux ge.2 ny0.2 (2 * n + 1)    -- target of U¹
  let o0 := t1.1.not t0.2
  let o1 := o0.1.not t1.2
  ⟨(List.range n).map (fun t => vx D 0 (t + 1)) ++ (List.range n).map (fun t => vx D 1 (t + 1)) ++
      [vy D 0 1, vy D 1 1, 1],
    o1.1.gs, [(o0.2, vU 0), (o1.2, vU 1)], 1⟩

/-- Type 12: `α₁,α₂,γ₁,γ₂,β₃,τ₁,τ₂,φ` biased to `c(y_{2i+1})`, `β₁,β₂,γ₃,σ₁,σ₂,π,δ₁,δ₂` to the
opposite. -/
def gad12 : List Gadget :=
  [0, 1].flatMap fun κ => (List.range D.N).map fun t =>
    let g := vg D κ (t + 1)
    copyGad (vy D κ (2 * (t + 1) + 1)) [g 1, g 2, g 6, g 7, g 5, g 23, g 24, g 26]
      [g 3, g 4, g 8, g 21, g 22, g 25, g 27, g 28]

/-- Type 13 (biases of `u_{i,1..12}`). Inputs `y_{2i+1}, y_{2i-1}, α₁, α₂`. -/
def gad13 : List Gadget :=
  [0, 1].flatMap fun κ => (List.range D.N).map fun t =>
    let i := t + 1
    let u := fun j => vg D κ i (8 + j)
    ⟨[vy D κ (2 * i + 1), vy D κ (2 * i - 1), vg D κ i 1, vg D κ i 2],
     [(0, 0), (1, 1), (0, 1), (4, 5), (6, 7), (8, 8), (2, 2), (3, 3), (10, 11), (9, 10), (13, 13),
      (9, 11), (15, 15), (9, 12), (17, 17)],
     [(14, u 1), (13, u 2), (9, u 3), (8, u 4), (16, u 5), (15, u 6), (9, u 7), (8, u 8),
      (17, u 9), (18, u 10), (8, u 11), (9, u 12)], 1⟩

/-- Type 14 (biases of `u_{i,13..16}`). Inputs `y_{2i-1}, α_{i,1}, α_{i,2}`, `1 ≤ i ≤ 2m`. -/
def gad14 : List Gadget :=
  [0, 1].flatMap fun κ => (List.range (2 * D.m)).map fun t =>
    let i := t + 1
    let ins := [vy D κ (2 * i - 1), vg D κ i 1, vg D κ i 2]
    if i ≤ D.m then
      ⟨ins, [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 7), (8, 8)],
        [(9, vu D κ i 14), (8, vu D κ i 13)], 1⟩
    else
      ⟨ins, [(0, 0), (1, 1), (2, 2), (4, 5), (6, 6), (3, 6), (8, 8)],
        [(9, vu D κ (i - D.m) 15), (8, vu D κ (i - D.m) 16)], 1⟩

/-- Type 15 (simplified, see PLAN2): `g_i ← c(α_{i,1}) ∧ c(α_{i,2})`. -/
def gad15 : List Gadget :=
  [0, 1].flatMap fun κ => (List.range D.N).map fun t =>
    let i := t + 1
    ⟨[vg D κ i 1, vg D κ i 2], [(0, 0), (1, 1), (2, 3), (4, 4)], [(5, vg D κ i 0)], 1⟩

end Gadgets

/-! ### Scales (p.99–100: each type outweighs eight times all lighter types). -/

section Scales
variable (D : NorCkt)

def relTot (l : List (ℕ × ℕ × ℕ)) : ℕ := (l.map (fun e => e.2.2)).sum
def gTot (l : List Gadget) : ℕ := (l.map Gadget.tot).sum
def withScale (s : ℕ) (l : List Gadget) : List Gadget := l.map fun g => { g with scale := s }
def scaleE (s : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := l.map fun e => (e.1, e.2.1, s * e.2.2)

def b15 : ℕ := 1
def b14 : ℕ := 8 * (b15 * gTot (gad15 D)) + 1
def b13 : ℕ := 8 * (b15 * gTot (gad15 D) + b14 D * gTot (gad14 D)) + 1
def b12 : ℕ := 8 * (b15 * gTot (gad15 D) + b14 D * gTot (gad14 D) + b13 D * gTot (gad13 D)) + 1
def b10 : ℕ := 8 * (b15 * gTot (gad15 D) + b14 D * gTot (gad14 D) + b13 D * gTot (gad13 D) +
  b12 D * gTot (gad12 D)) + 1
def b9 : ℕ := 8 * (b15 * gTot (gad15 D) + b14 D * gTot (gad14 D) + b13 D * gTot (gad13 D) +
  b12 D * gTot (gad12 D) + b10 D * gTot [gad10 D]) + 1
def b8 : ℕ := 8 * (b15 * gTot (gad15 D) + b14 D * gTot (gad14 D) + b13 D * gTot (gad13 D) +
  b12 D * gTot (gad12 D) + b10 D * gTot [gad10 D] + b9 D * gTot [gad9 D 0, gad9 D 1]) + 1
/-- Total weight of all gadgets (Types 8–15). -/
def lightG : ℕ := b15 * gTot (gad15 D) + b14 D * gTot (gad14 D) + b13 D * gTot (gad13 D) +
  b12 D * gTot (gad12 D) + b10 D * gTot [gad10 D] + b9 D * gTot [gad9 D 0, gad9 D 1] +
  b8 D * gTot (gad8 D)
def s7 : ℕ := 8 * lightG D + 1
def s6 : ℕ := 8 * (lightG D + s7 D * relTot (e7 D)) + 1
def s5 : ℕ := 8 * (lightG D + s7 D * relTot (e7 D) + s6 D * relTot (e6 D)) + 1
def s34 : ℕ := 8 * (lightG D + s7 D * relTot (e7 D) + s6 D * relTot (e6 D) + s5 D * relTot (e5 D)) + 1
def s2 : ℕ := 8 * (lightG D + s7 D * relTot (e7 D) + s6 D * relTot (e6 D) + s5 D * relTot (e5 D) +
  s34 D * relTot (e34 D)) + 1

end Scales

/-- **The biased network of Theorem 4.4.2** (undegraded; Types 2–7 as weighted core edges,
Types 8, 9, 10, 12, 13, 14, 15 as bias gadgets; Type 1 = the `T–F` edge added by
`BNet.compileW`). -/
def dissNet (D : NorCkt) : BNet where
  V := nV D
  E := scaleE (s2 D) (e2) ++ scaleE (s34 D) (e34 D) ++ scaleE (s5 D) (e5 D) ++
    scaleE (s6 D) (e6 D) ++ scaleE (s7 D) (e7 D)
  G := withScale (b8 D) (gad8 D) ++ withScale (b9 D) [gad9 D 0, gad9 D 1] ++
    withScale (b10 D) [gad10 D] ++ withScale (b12 D) (gad12 D) ++ withScale (b13 D) (gad13 D) ++
    withScale (b14 D) (gad14 D) ++ withScale b15 (gad15 D)

/-- The decoder: the colours of `x⁰₁, …, x⁰ₙ` relative to `F` (vertex `1`). -/
def dissDecode (D : NorCkt) (c : ℕ → Bool) : List Bool :=
  (List.range D.n).map fun t => c (vx D 0 (t + 1)) != c 1

end NetworkEquilibriumCLS.LinearNash.Diss


