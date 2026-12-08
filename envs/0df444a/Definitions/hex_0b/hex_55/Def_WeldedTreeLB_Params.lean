-- Prove2me | Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params
-- name    : WeldedTreeLB_Params
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:55.02879+00:00
-- url     : https://prove2.me/theorems/0b557a6d-b906-504f-80a3-f6dddd2a3aa1
-- title:
--   Call counts and the error terms E_Q, V_Q, Δ_Q
-- statement:
--   - $N^{1/4}=(2^n)^{1/4}$.
--   - Component call counts that $Q$ must dominate: $6q+2s$ for the evaluation circuit of Lemma 3.4 (two inverse and one forward label-injection query per welded query, two permutation calls each, at most two weld calls; two calls per initial label), $6q+2$ for Lemma 4.2, and $10(q+1)$ for Theorem 4.3 (algorithm plus path verifier, p. 26).
--   - $E_Q=\varepsilon_{\mathrm{perm}}(Q,M)+\sum_c\varepsilon_{\mathrm{perm}}(Q,K_c)$, $V_Q=Q\sqrt{K/(M-Q)}+Q\sqrt{Q/(K_{\min}-Q)}$ (Theorem 4.3), $\Delta_Q=\sigma_{\mathrm{perm}}(Q,M)+\sum_c\sigma_{\mathrm{perm}}(Q,K_c)+q\sqrt{K/(M-Q)}+q\sqrt{Q/(K_{\min}-Q)}$ (Lemma 4.2).
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 3.4 (proof), p. 14; Lemma 4.2, p. 23; Theorem 4.3, pp. 25-26

import Mathlib
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded

/-!
# Error parameters and component call counts

The error terms `E_Q`, `V_Q` (Theorem 4.3, p. 25) and `Δ_Q` (Lemma 4.2, p. 23) of
arXiv:2609.26712v1, and the explicit counts of component permutation calls that the bound `Q` of
Lemma 3.4, Lemma 4.2 and Theorem 4.3 must dominate.
-/

namespace WeldedTreeLB

/-- `N^{1/4}` for `N = 2^n`. -/
noncomputable def quarterN (n : ℕ) : ℝ := ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4)

/-- The number of calls to each component permutation in the evaluation circuit of Lemma 3.4
(p. 14): per welded query two inverse and one forward label-injection query, each using at most
two calls to the label permutation, and at most two calls to the selected weld matching; two
label-permutation calls per initial label. The maximum over components is `6q + 2s`. -/
def simCalls (q s : ℕ) : ℕ := 6 * q + 2 * s

/-- The component call count of Lemma 4.2 (`s = 1`, the entrance label): `6q + 2`. -/
def lbCalls (q : ℕ) : ℕ := simCalls q 1

/-- The component call count of Theorem 4.3: the algorithm's `6q + 2` label-permutation calls
plus the path verifier of p. 26 (membership checks of the first `q + 2` labels, or decoding of at
most `q + 1` labels, each computed and uncomputed by inverse label queries of two permutation calls
each; at most `2q` weld calls for the edge checks), at most `10(q + 1)` in total. -/
def pathCalls (q : ℕ) : ℕ := 10 * (q + 1)

/-- `E_Q := ε_perm(Q, M) + ∑_{c ∈ {r,g,b}} ε_perm(Q, K_c)` (Theorem 4.3, p. 25). -/
noncomputable def EQ (eps : ℕ → ℕ → ℝ) (n Q : ℕ) : ℝ :=
  eps Q (bigM n) + ∑ c : Color, eps Q (Kc n c)

/-- `V_Q := Q √(K/(M − Q)) + Q √(Q/(K_min − Q))` (Theorem 4.3, p. 25). -/
noncomputable def VQ (n Q : ℕ) : ℝ :=
  Q * Real.sqrt ((bigK n : ℝ) / ((bigM n : ℝ) - Q)) +
    Q * Real.sqrt ((Q : ℝ) / ((Kmin n : ℝ) - Q))

/-- `Δ_Q = σ_perm(Q, M) + ∑_c σ_perm(Q, K_c) + q √(K/(M − Q)) + q √(Q/(K_min − Q))`
(Lemma 4.2, p. 23). -/
noncomputable def DeltaQ (nu : ℕ → ℕ → ℝ) (n q Q : ℕ) : ℝ :=
  sigmaPerm nu Q (bigM n) + ∑ c : Color, sigmaPerm nu Q (Kc n c) +
    q * Real.sqrt ((bigK n : ℝ) / ((bigM n : ℝ) - Q)) +
    q * Real.sqrt ((Q : ℝ) / ((Kmin n : ℝ) - Q))

end WeldedTreeLB


