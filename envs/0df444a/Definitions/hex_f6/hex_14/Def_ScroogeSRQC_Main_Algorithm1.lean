-- Prove2me | Definitions.hex_f6.hex_14.Def_ScroogeSRQC_Main_Algorithm1
-- name    : ScroogeSRQC_Main_Algorithm1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:08.919026+00:00
-- url     : https://prove2.me/theorems/f6146e12-b065-5e33-aec4-2bafa28aecc6
-- title:
--   The expected conditional-dependence gap and the regions $A_1(j),A_2(j),B(j),C(j)$ of Algorithm 1
-- statement:
--   1. **Conditional-dependence gap.** For a random circuit with output distribution $p$ and disjoint regions $A_1,B,C$,
--   $$\mathbb E_U\,\mathbb E_{x_Bx_C\sim p_{BC}}\sum_{x_{A_1}}\big|p_{A_1|BC}(x_{A_1}|x_Bx_C)-p_{A_1|B}(x_{A_1}|x_B)\big|,$$
--   the left side of Eq. (8) and the column terms of Eq. (13) (with $\|\cdot\|_1$ as in Eq. (14), no factor $1/2$).
--   2. **Algorithm 1 (end matter).** Columns are numbered $1,\dots,\sqrt n$. For a noise set $S$, a column $j$ and $w^*$: $A_1(j)$ is the set of qubits of column $j$ not in $S$; $A_2(j)$ the qubits in columns $\ge j+1$ together with all of $S$; $B(j)$ the qubits not in $S$ in the $w^*$ columns preceding $j$, together with the qubits not in $S$ in columns $1,\dots,j-1$ within distance $w^*$ of a qubit of $S$; $C(j)$ the remaining qubits of $[n]\setminus S$.
--   3. **Conditions (1)–(2) on $S$.** (1) $\tfrac12\beta\log(n/\epsilon)\le|S|\le\tfrac32\beta\log(n/\epsilon)$; (2) $|\partial S'|\ge\tfrac14\beta\log(n/\epsilon)$, where $G'$ is the grid without its rightmost column, $S'=S\cap G'$ and $\partial S'$ is its boundary in $G'$.
--
--   These are the quantities of Lemma 1 and Claim 1.
--
--   **Formalization Note** The outer expectation over $x_Bx_C\sim p_{BC}$ is written $\sum_xp(x)\,f(x_B,x_C)$; outcomes with $p_{BC}(x_Bx_C)=0$ carry weight $0$. $\log$ is the natural logarithm. Condition (3) of the end matter (no $r$-connected subset of $S$ of size $q$) is used only for the runtime and is not part of this module.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Eq. (8) (PDF p. 5), end matter PDF pp. 8–9: Conditions (1)–(2), regions of step j (Fig. 4), Eqs. (13)–(14)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit

/-!
# The expected conditional-dependence gap and the regions of Algorithm 1

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1:
* Eq. (8) (PDF p. 5) and Eqs. (13)–(14) (PDF p. 9): the averaged L1 distance
  `E_U E_{x_B x_C ∼ p_BC} Σ_{x_{A1}} |p_{A1|BC}(x_{A1}|x_B x_C) - p_{A1|B}(x_{A1}|x_B)|`;
* the end matter (PDF pp. 8–9): the noise set `S`, its Conditions (1)–(2), and the regions
  `A1(j), A2(j), B(j), C(j)` of step `j` of Algorithm 1 (Fig. 4).

Columns are numbered `1, …, √n` from left to right as in the paper: the qubit `q` lies in column
`(q.2 : ℕ) + 1`.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory

/-! ## The conditional-dependence gap -/

/-- For a fixed circuit `g`: `E_{x_B x_C ∼ p_BC} Σ_{x_{A1}} |p_{A1|BC}(x_{A1}|x_B x_C) -
p_{A1|B}(x_{A1}|x_B)|`. The outer expectation is written as `Σ_x p(x) f(x_B, x_C)`, since the
summand depends on `x` only through its values on `B ∪ C`; outcomes with `p_BC(x_B x_C) = 0` get
weight `0`. -/
def condGap {m d : ℕ} (g : Gates m d) (A1 B C : Finset (GQ m)) : ℝ :=
  ∑ x : GQ m → Bool, outProb g x * ∑ y : ↥A1 → Bool,
    |cond (outProb g) A1 (B ∪ C) (glue x A1 y) - cond (outProb g) A1 B (glue x A1 y)|

/-- `E_U E_{x_B x_C ∼ p_BC} Σ_{x_{A1}} |p_{A1|BC} - p_{A1|B}|` for a random depth-`d` brickwork
circuit with gate law `ν` (left side of Eq. (8), PDF p. 5; the column terms of Eq. (13)). The
integrand is a bounded (by `2`) measurable function of the gates. -/
def expCondGap (ν : Measure Gate2) (m d : ℕ) (A1 B C : Finset (GQ m)) : ℝ :=
  ∫ g, condGap g A1 B C ∂(circuitLaw m d ν)

/-! ## Algorithm 1 (end matter, PDF pp. 8–9) -/

/-- The column `1, …, m` of a qubit. -/
def colOf {m : ℕ} (q : GQ m) : ℕ := (q.2 : ℕ) + 1

/-- `A1(j)`: the qubits of column `j` that are not in `S`. -/
def alg1A1 {m : ℕ} (S : Finset (GQ m)) (j : ℕ) : Finset (GQ m) :=
  Finset.univ.filter (fun q => q ∉ S ∧ colOf q = j)

/-- `A2(j)`: all qubits in columns `≥ j + 1`, together with all qubits of `S`. -/
def alg1A2 {m : ℕ} (S : Finset (GQ m)) (j : ℕ) : Finset (GQ m) :=
  Finset.univ.filter (fun q => j + 1 ≤ colOf q ∨ q ∈ S)

/-- `B(j)`: the qubits not in `S` that lie in the `w*` columns preceding column `j`, together
with the qubits not in `S` of columns `1, …, j - 1` within distance `w*` of a qubit of `S`. -/
def alg1B {m : ℕ} (S : Finset (GQ m)) (w j : ℕ) : Finset (GQ m) :=
  Finset.univ.filter (fun q => q ∉ S ∧ colOf q + 1 ≤ j ∧
    (j ≤ colOf q + w ∨ ∃ s ∈ S, gridDist q s ≤ w))

/-- `C(j)`: the qubits of `[n] \ S` that are not in `A1(j) ∪ A2(j) ∪ B(j)`. -/
def alg1C {m : ℕ} (S : Finset (GQ m)) (w j : ℕ) : Finset (GQ m) :=
  Finset.univ.filter (fun q => q ∉ S ∧ q ∉ alg1A1 S j ∧ q ∉ alg1A2 S j ∧ q ∉ alg1B S w j)

/-- `G'`: the grid without its rightmost column. -/
def gridMinusLast (m : ℕ) : Finset (GQ m) :=
  Finset.univ.filter (fun q => colOf q < m)

/-- The boundary of `X` inside the subgrid `G`: the qubits of `X` with a grid neighbour in `G`
that is not in `X`. -/
def bdryIn {m : ℕ} (G X : Finset (GQ m)) : Finset (GQ m) :=
  X.filter (fun x => ∃ y ∈ G, gridDist x y = 1 ∧ y ∉ X)

/-- `log(n/ε)` for `n = m²` qubits (natural logarithm). -/
def logNEps (m : ℕ) (ε : ℝ) : ℝ := Real.log ((m : ℝ) ^ 2 / ε)

/-- Conditions (1)–(2) on the noise set `S` (PDF p. 8):
(1) `(1/2) β log(n/ε) ≤ |S| ≤ (3/2) β log(n/ε)`;
(2) `|∂S'| ≥ (1/4) β log(n/ε)`, where `S' = S ∩ G'` and the boundary is taken in `G'`. -/
def Alg1Conditions12 {m : ℕ} (β ε : ℝ) (S : Finset (GQ m)) : Prop :=
  (1 / 2) * β * logNEps m ε ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (3 / 2) * β * logNEps m ε ∧
    (1 / 4) * β * logNEps m ε ≤
      ((bdryIn (gridMinusLast m) (S ∩ gridMinusLast m)).card : ℝ)

end ScroogeSRQC.Main


