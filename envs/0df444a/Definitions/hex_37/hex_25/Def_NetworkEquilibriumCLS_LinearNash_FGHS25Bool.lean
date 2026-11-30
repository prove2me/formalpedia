-- Prove2me | Definitions.hex_37.hex_25.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Bool
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS25Bool
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:31:31.063544+00:00
-- url     : https://prove2.me/theorems/372559a6-073d-5dda-8abc-07695a78b6ca
-- title:
--   Grid data read from a Boolean circuit (FGHS25 §5.1 binary variables)
-- statement:
--   Binary encodings used to hand the mesa data $a:G\to\mathbb R$ and $g:G\to\mathbb R^2$ of FGHS25 Lemma 4.5 / Lemma 5.1 to a circuit construction as a Boolean circuit.
--
--   Let $n\ge1$, $N=2^n-1$, and let $G=\{0,\tfrac1N,\dots,1\}^2$ be the grid, whose points are indexed by integer pairs $q=(q_1,q_2)\in\{0,\dots,N\}^2$. A Boolean circuit $B$ with $w$ input wires (a `ConstrSOSP.Circuit`) is evaluated at the grid point $q$ on the word
--   $$\mathrm{gridWord}_{n,w}(q)=\big(\text{the }n\text{ binary digits of }q_1\big)\,\big(\text{the }n\text{ binary digits of }q_2\big)\,0\cdots0,$$
--   digits most significant first, padded with zeros to length $w$.
--
--   For a bit string $b$, the $m$-bit binary fraction stored at positions $o,\dots,o+m-1$ is $\mathrm{fracVal}(b,o,m)=\sum_{j<m} b_{o+j}\,2^{-(j+1)}$. With $\beta=B(\mathrm{gridWord}_{n,w}(q))$ the circuit output,
--
--   1. the height is $a(q)=\mathrm{fracVal}(\beta,0,m)$;
--   2. the slope has coordinates $g_i(q)=\mathrm{fracVal}(\beta,(1+2i)m,m)-\mathrm{fracVal}(\beta,(2+2i)m,m)$ for $i\in\{0,1\}$, i.e. a positive part minus a negative part (the sign–magnitude encoding $x^+,x^-$ of FGHS25 §5.1).
--
--   These are the "Boolean circuits computing $a:G\to[0.45,0.55]$ and $g:G\to[-0.01,0.01]^2$, with outputs represented in binary as described in Section 5.1" in the statement of Lemma 4.5 (footnote 13) and Lemma 5.1 of FGHS25.
--
--   **Formalization Note** A single circuit produces both $a$ and $g$ (its outputs are the concatenation of the outputs of the two circuits of the paper). Positions out of range read `false`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.3 (Lemma 4.5 and footnote 13, p.29–30) and Section 5.1 (binary variables, p.34)

import Mathlib
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

/-- The `n` binary digits of `k`, most significant first (FGHS25 §5.1 binary variables). -/
def binDigits (n k : ℕ) : List Bool := (List.range n).map (fun j => k.testBit (n - 1 - j))

/-- The input word of width `w` fed to the data circuit at the grid point with integer
coordinates `q = (q₁, q₂)`: the `n` digits of `q₁`, then the `n` digits of `q₂`, then `false`
padding up to length `w`. -/
def gridWord (n w : ℕ) (q : ℕ × ℕ) : List Bool :=
  binDigits n q.1 ++ binDigits n q.2 ++ List.replicate (w - 2 * n) false

/-- The value `∑_{j<m} b_{o+j} 2^{-(j+1)}` of the `m`-bit binary fraction stored at positions
`o, …, o + m - 1` of the bit list `bs` (positions out of range read `false`). -/
def fracVal (bs : List Bool) (o m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, if bs.getD (o + j) false then (1 / 2 : ℝ) ^ (j + 1) else 0

/-- The height function `a : G → ℝ` computed by the Boolean data circuit `B` on the grid
`G = {0, ℓ, …, 1}²`, `ℓ = 1/(2ⁿ-1)`: the output bits `0, …, m-1` of `B` at the grid point. -/
def circA (n m : ℕ) (B : ConstrSOSP.Circuit) (q : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1)) : ℝ :=
  fracVal (B.eval (gridWord n B.n (q.1.val, q.2.val))) 0 m

/-- The slope function `g : G → ℝ²` computed by `B` in sign–magnitude form (FGHS25 §5.1):
coordinate `i` is the value of the output bits `(1+2i)m, …` (positive part) minus the value of the
output bits `(2+2i)m, …` (negative part). -/
def circG (n m : ℕ) (B : ConstrSOSP.Circuit) (q : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1))
    (i : Fin 2) : ℝ :=
  fracVal (B.eval (gridWord n B.n (q.1.val, q.2.val))) ((1 + 2 * i.val) * m) m -
    fracVal (B.eval (gridWord n B.n (q.1.val, q.2.val))) ((2 + 2 * i.val) * m) m

end NetworkEquilibriumCLS.LinearNash.FGHS25


