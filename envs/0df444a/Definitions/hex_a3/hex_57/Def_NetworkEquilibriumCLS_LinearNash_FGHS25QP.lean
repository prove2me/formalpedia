-- Prove2me | Definitions.hex_a3.hex_57.Def_NetworkEquilibriumCLS_LinearNash_FGHS25QP
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS25QP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:28.084057+00:00
-- url     : https://prove2.me/theorems/a357148d-9d38-52da-8f65-339c32ce9a56
-- title:
--   The FGHS25 quadratic program of a truncated linear circuit
-- statement:
--   The quadratic program of the reduction from 2D-linear-KKT to quadratic-KKT (FGHS25, Section 3.1).
--
--   Let $C$ be a truncated linear circuit with variables $x_1,\dots,x_n$ ($x_1,x_2$ the inputs, $x_n$ the output), where gate $i\ge3$ computes $x_i=T\big(\sum_{j<i}a_{ij}x_j+c_i\big)$. Let $K\ge1$ be at least $\sum_{j<i}|a_{ij}|+|c_i|$ for every gate, and for a parameter $\delta'>0$ set
--   $$\delta:=\min\Big\{\frac{\delta'}{8K^2},\ \frac{1}{32K^2}\Big\}.$$
--   The QP has variables $y_1,\dots,y_n$ and, for each gate $i$, auxiliary variables $z_i^+,z_i^-$ ($3n-4$ variables in total), and objective
--   $$p(y,z)=\delta^{n+1}y_n+\sum_{i=3}^{n}\delta^i q_i(y,z),$$
--   $$q_i(y,z)=\Big(y_i+Kz_i^+-Kz_i^- -\sum_{j<i}a_{ij}y_j-c_i\Big)^2+2K^2z_i^+z_i^-+2Kz_i^+(1-y_i)+2Kz_i^-y_i,$$
--   to be minimized over the unit box $[0,1]^{3n-4}$.
--
--   This definition writes $p$ (up to an additive constant, which does not affect KKT points) in the platform's normal form $\tfrac12 v^\top Qv+c^\top v$ with symmetric rational $Q$, and fixes the coordinate layout. It is the instance map of Proposition 3.1.
--
--   **Formalization Note** Variables are 0-based: $y_j$ sits at coordinate $j<n$ where $n$ is the gate count plus two; gate $k$ (0-based) computes circuit variable $k+2$ (1-based index $k+3$, weight $\delta^{k+3}$) and owns $z^+_k$ at coordinate $n+2k$ and $z^-_k$ at $n+2k+1$. Here $K := 1+\sum_{\text{gates}}(|a|+|b|+|c|)$, which satisfies the required bound. `inIdx` selects the coordinates of $y_1,y_2$.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 3.1, construction of q_i and p, Eq. (3), and the choice of delta in the proof of Proposition 3.1 (pp. 15-16)

import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

def tlDefault : TLGate := ⟨0, 0, 0, 0, 0⟩

def gateAt (gates : List TLGate) (k : ℕ) : TLGate := gates[k]?.getD tlDefault

/-- Number of circuit variables `n` (two inputs plus one per gate). -/
def nV (gates : List TLGate) : ℕ := gates.length + 2

/-- Number of QP variables `3n - 4`: `y_0..y_{n-1}`, then `z⁺_k, z⁻_k` for each gate `k`. -/
def mV (gates : List TLGate) : ℕ := nV gates + 2 * gates.length

/-- The constant `K ≥ 1`, at least `|a| + |b| + |c|` for every gate. -/
def bigK (gates : List TLGate) : ℚ := 1 + (gates.map (fun g => |g.a| + |g.b| + |g.c|)).sum

/-- The scale `δ = min(δ'/(8K²), 1/(32K²))`. -/
def qpDelta (gates : List TLGate) (δ' : ℚ) : ℚ :=
  min (δ' / (8 * bigK gates ^ 2)) (1 / (32 * bigK gates ^ 2))

def ind (b : Prop) [Decidable b] : ℚ := if b then 1 else 0

/-- Coefficients of the linear form `y_{k+2} + K z⁺_k - K z⁻_k - a y_l - b y_r`
of gate `k` (the constant `-c` is kept separately). -/
def wCoef (gates : List TLGate) (k j : ℕ) : ℚ :=
  ind (j = k + 2) + bigK gates * ind (j = nV gates + 2 * k) -
    bigK gates * ind (j = nV gates + 2 * k + 1) - (gateAt gates k).a * ind (j = (gateAt gates k).l) -
    (gateAt gates k).b * ind (j = (gateAt gates k).r)

/-- Hessian of `q_k`. -/
def hessQ (gates : List TLGate) (k i j : ℕ) : ℚ :=
  let K := bigK gates
  let y := k + 2
  let zp := nV gates + 2 * k
  let zm := nV gates + 2 * k + 1
  2 * wCoef gates k i * wCoef gates k j +
    2 * K ^ 2 * (ind (i = zp ∧ j = zm) + ind (i = zm ∧ j = zp)) -
    2 * K * (ind (i = zp ∧ j = y) + ind (i = y ∧ j = zp)) +
    2 * K * (ind (i = zm ∧ j = y) + ind (i = y ∧ j = zm))

/-- Linear part of `q_k`. -/
def linQ (gates : List TLGate) (k i : ℕ) : ℚ :=
  -2 * (gateAt gates k).c * wCoef gates k i + 2 * bigK gates * ind (i = nV gates + 2 * k)

theorem hessQ_symm (gates : List TLGate) (k i j : ℕ) : hessQ gates k i j = hessQ gates k j i := by
  simp only [hessQ, ind, and_comm]
  ring

/-- The QP of FGHS25 §3.1: `p = δ^{n+1} y_n + Σ_i δ^i q_i`, written as `½ vᵀQv + cᵀv`
(up to an additive constant); gate `k` is the circuit variable with 1-based index `k + 3`. -/
def fghsQuad (gates : List TLGate) (δ' : ℚ) : Quadratic (mV gates) where
  Q i j := ∑ k ∈ Finset.range gates.length, qpDelta gates δ' ^ (k + 3) * hessQ gates k i j
  c i := qpDelta gates δ' ^ (nV gates + 1) * ind (i.val = nV gates - 1) +
    ∑ k ∈ Finset.range gates.length, qpDelta gates δ' ^ (k + 3) * linQ gates k i
  symmetric i j := Finset.sum_congr rfl (fun k _ => by rw [hessQ_symm])

/-- The two QP coordinates holding the circuit inputs `y_1, y_2`. -/
def inIdx (gates : List TLGate) (i : Fin 2) : Fin (mV gates) :=
  ⟨i.val, by unfold mV nV; omega⟩

end NetworkEquilibriumCLS.LinearNash.FGHS25


