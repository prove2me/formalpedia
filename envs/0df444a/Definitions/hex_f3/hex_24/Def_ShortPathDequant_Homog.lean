-- Prove2me | Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog
-- name    : ShortPathDequant_Homog
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:48.993551+00:00
-- url     : https://prove2.me/theorems/f324ae3f-11d4-52d5-9caf-0829a7a092b8
-- title:
--   Homogeneous degree-$k$ objectives, the correlated-pair objects and the algorithm of Theorem 4.1
-- statement:
--   A **homogeneous degree-$k$ objective** on $\{-1,1\}^n$ is
--   $$H(x)=\sum_{S\in\mathcal F}c_S\prod_{i\in S}x_i,$$
--   where $\mathcal F$ is a family of $k$-element subsets of $[n]$ and $c_S\in\mathbb R$. A MAX-Ek-LIN2 instance is identified with its centered objective of this form (Section 4.1).
--
--   The correlated-pair objects of Section 3.1 are the following.
--
--   1. The product distribution on $\{-1,1\}^n$ with independent coordinates and $\Pr[t_i=-1]=q$. Its point masses are $q^{\mathrm{wt}(t)}(1-q)^{n-\mathrm{wt}(t)}$, and probabilities of sets are sums of point masses.
--   2. The flip rates $q_{\eta,n}=\bigl(1-(1-\eta+\eta/n)^{1/k}\bigr)/2$ and $q_\eta=\bigl(1-(1-\eta)^{1/k}\bigr)/2$.
--   3. The typical shell $A_\eta=\{t:|\mathrm{wt}(t)-q_{\eta,n}n|\le n^{2/3}\}$.
--   4. The successful set around an optimum $x^*$:
--   $$S^{\mathrm{ns}}_\eta=\{x^*\odot t:\ t\in A_\eta,\ H(x^*\odot t)\le(1-\eta)H_{\min}\}.$$
--   5. The search radius $r^{\mathrm{ns}}_\eta=\lceil q_\eta n+2n^{2/3}\rceil$.
--
--   The module also defines the algorithm of Theorem 4.1, which is given $H_{\min}$. It draws uniform raw samples until one lies in $T_\eta$, enumerates the Hamming ball $B(x,r^{\mathrm{ns}}_\eta)$ around the accepted sample $x$, and stops at a point of value $H_{\min}$. It is charged one step per raw sample and one step per enumerated point.
--
--   These objects carry the correlated-pair regime (Theorems 3.3, 4.1, B.2).
--
--   **Formalization Note** Real powers $a^{1/k}$ are `Real.rpow`. The definition of $S^{\mathrm{ns}}_\eta$ takes $x^*$ as an argument, and the theorems quantify over every optimum $x^*$.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Section 3.1 (pp. 12–14) and Section 4.1 (p. 19), p. 12–19 (PDF 14–21)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

/-!
# Homogeneous degree-`k` objectives and the correlated-pair objects

Le Gall and Tamaki, *Dequantizing Short-Path Quantum Algorithms*, arXiv:2604.12131v1,
Section 3.1 (pp. 12–14, PDF 14–16) and Section 4.1 (p. 19, PDF 21).

`H(x) = Σ_{S ∈ F} c_S Π_{i ∈ S} x_i` on `{−1, 1}^n`, `F` a family of `k`-element subsets of `[n]`
(MAX-Ek-LIN2 is identified with this centered objective, Section 4.1). The product distribution
with parameter `q` on `{−1, 1}^n` (independent coordinates, `Pr[t_i = −1] = q`) is represented by
its point masses `flipWeight q t = q^{wt t} (1 − q)^{n − wt t}`; probabilities and expectations under
it are the corresponding finite weighted sums.
-/

noncomputable section

namespace ShortPathDequant

open Finset

/-- A homogeneous degree-`k` objective `H(x) = Σ_{S ∈ F} c_S Π_{i ∈ S} x_i` on `{−1, 1}^n`: `F` is a
family of `k`-element subsets of `[n]` and `c_S ∈ ℝ` (p. 12). -/
structure HomogPoly (n k : ℕ) where
  /-- The family `F` of monomial supports. -/
  F : Finset (Finset (Fin n))
  /-- Every monomial has degree exactly `k`. -/
  card_eq : ∀ S ∈ F, S.card = k
  /-- The coefficients `c_S`. -/
  c : Finset (Fin n) → ℝ

namespace HomogPoly

variable {n k : ℕ}

/-- The value `H(x) = Σ_{S ∈ F} c_S Π_{i ∈ S} x_i`. -/
def eval (P : HomogPoly n k) (x : Cube n) : ℝ :=
  ∑ S ∈ P.F, P.c S * ∏ i ∈ S, sgn (x i)

end HomogPoly

/-- The point mass `Pr[t] = q^{wt(t)} (1 − q)^{n − wt(t)}` of the product distribution on
`{−1, 1}^n` with independent coordinates, `Pr[t_i = −1] = q`, `Pr[t_i = 1] = 1 − q`. -/
def flipWeight {n : ℕ} (q : ℝ) (t : Cube n) : ℝ :=
  q ^ wt t * (1 - q) ^ (n - wt t)

/-- The probability `Pr[t ∈ E]` of a set `E` under the product distribution with parameter `q`. -/
def flipProb {n : ℕ} (q : ℝ) (E : Finset (Cube n)) : ℝ :=
  ∑ t ∈ E, flipWeight q t

/-- The finite-`n` flip rate `q_{η,n} = (1 − (1 − η + η/n)^{1/k}) / 2` (p. 14). -/
def qEtaN (k n : ℕ) (η : ℝ) : ℝ :=
  (1 - (1 - η + η / n) ^ ((1 : ℝ) / k)) / 2

/-- The limiting flip rate `q_η = (1 − (1 − η)^{1/k}) / 2` (p. 14). -/
def qEta (k : ℕ) (η : ℝ) : ℝ :=
  (1 - (1 - η) ^ ((1 : ℝ) / k)) / 2

/-- The typical shell `A_η = {t : |wt(t) − q_{η,n} n| ≤ n^{2/3}}` (p. 14). -/
def typicalShell (k n : ℕ) (η : ℝ) : Finset (Cube n) :=
  univ.filter fun t => |(wt t : ℝ) - qEtaN k n η * n| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)

/-- The correlated-pair successful set
`S^ns_η = {x* ⊙ t : t ∈ A_η, H(x* ⊙ t) ≤ (1 − η) H_min}` around the optimum `x*` (p. 14). -/
def nsSuccessfulSet {n : ℕ} (k : ℕ) (H : Cube n → ℝ) (η : ℝ) (xstar : Cube n) :
    Finset (Cube n) :=
  ((typicalShell k n η).filter fun t => H (odot xstar t) ≤ (1 - η) * Hmin H).image (odot xstar)

/-- The correlated-pair search radius `r^ns_η = ⌈q_η n + 2 n^{2/3}⌉` (p. 14). -/
def rNs (k n : ℕ) (η : ℝ) : ℕ :=
  ⌈qEta k η * n + 2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊

open Classical in
/-- The algorithm of Theorem 4.1 (given `H_min`), as a rejection-sampling conditioning-and-search
process: raw uniform samples `x` are accepted when `H(x) ≤ (1 − η) H_min`, and the Hamming ball
`B(x, r^ns_η)` of an accepted sample is enumerated, stopping at a point `y` with `H(y) = H_min`.
Steps: one per raw sample (evaluation of `H` and test), one per enumerated point. -/
def linSteps {n k : ℕ} (P : HomogPoly n k) (η : ℝ) (z : ℕ → Cube n) : ENNReal :=
  rsSteps (thresholdSet P.eval η) (fun x => ball x (rNs k n η))
    (fun y => decide (P.eval y = Hmin P.eval)) 1 (fun x => ((ball x (rNs k n η)).card : ENNReal)) z

open Classical in
/-- The output of the algorithm of Theorem 4.1 on the raw samples `z`. -/
def linOutput {n k : ℕ} (P : HomogPoly n k) (η : ℝ) (z : ℕ → Cube n) : Option (Cube n) :=
  rsOutput (thresholdSet P.eval η) (fun x => ball x (rNs k n η))
    (fun y => decide (P.eval y = Hmin P.eval)) z

end ShortPathDequant


