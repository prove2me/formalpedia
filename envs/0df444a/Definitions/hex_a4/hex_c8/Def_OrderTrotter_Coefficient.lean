-- Prove2me | Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient
-- name    : OrderTrotter_Coefficient
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:34.189489+00:00
-- url     : https://prove2.me/theorems/a4c85d18-74f7-542a-93d0-87693cc7a99c
-- title:
--   The nondegenerate coefficient $f_p$, the constant $E_{H,p}$, the per-term bound (A7), its depth-restricted variant and the wave patterns
-- statement:
--   $f_p(c')$ is the coefficient $\beta$ of the canonical commutator $[H_j,[\dots,[H_{j+p-1},H_{j+p}]]]$ in the nondegenerate leading-order error $\tilde A^{ND}_{p,c}=-(-i)^{p+1}\tau^{p+1}\sum_j\beta_{p,c,j}[H_j,[\dots]]$ (A4), defined formally: the coefficient of the word $X_1X_2\cdots X_{p+1}$ in the $\tau^{p+1}$ part of $e^{-i\tau(X_1+\dots+X_{p+1})}-S^{(p)}_{c'}(\tau)$ for free non-commuting $X_i$, divided by $-(-i)^{p+1}$. It is computed exactly in the path representation $Y_i=E_{i-1,i}\in\mathrm{Mat}_{p+2}(\mathbb R)$ as the entry $(0,p+1)$ of $S_Y-e^{Y_1+\dots+Y_{p+1}}$, $S_Y$ the gate product with gates $e^{\alpha_\ell Y_{j_\ell}}$. $E_{H,p}=\|[H_1,[H_2,\dots,[H_p,H_{p+1}]]]\|$ (A6). The per-term bound (A7) of a pattern $c\in\{0,1\}^{N+p-1}$ is $B_N(c)=\frac1N\tau^{p+1}E_{H,p}\sum_{j=1}^N|f_p(c_j,\dots,c_{j+p-1})|$; $\min_cB_N(c)$; the mean $\frac1N\sum_j|f_p(\dots)|$ and its minimum over patterns of depth $\le d$; the wave pattern $b^{d-1}(\neg b)^{d-1}b^{d-1}\cdots$.
--
--   **Formalization Note** The matrix coefficient $\beta$ is not determined when the canonical commutator vanishes (e.g. the transverse-field Ising model), hence the formal definition. In the path representation $Y_iY_j=0$ unless $j=i+1$, so non-adjacent letters commute (as for the chain) and only the word $Y_1\cdots Y_{p+1}$ reaches entry $(0,p+1)$; substituting $-i\tau X_i\mapsto Y_i$ turns the normalization $-(-i)^{p+1}$ into $+1$. The stage sequence is the canonical sequence with pattern $c'$ (any sequence with that pattern gives the same value by Lemma 2 applied to this representation).
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Appendix A, Eqs. (A1)-(A7), pp. 23-24

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_5c.hex_74.Def_OrderTrotter_Depth

set_option autoImplicit false

/-!
The nondegenerate leading-order coefficient `f_p` and the per-term bound (A7)
(arXiv:2610.03672v1, Appendix A, Eqs. (A1)-(A7), pp. 23-24).

The paper writes the nondegenerate part of the leading-order error as
`Ã^{ND}_{p,c} = −(−i)^{p+1} τ^{p+1} ∑_j β_{p,c,j} [H_j, [H_{j+1}, …, [H_{j+p−1}, H_{j+p}]]]`
with `β_{p,c,j} = f_p(c_j, …, c_{j+p−1})`. Since the canonical commutator may vanish, `f_p` is
defined formally: for free non-commuting `X_1, …, X_{p+1}` and the permuted Suzuki formula
`S^{(p)}_{c'}` of `X_1, …, X_{p+1}` with ordering pattern `c'`, `f_p(c')` is the coefficient of the
word `X_1 X_2 ⋯ X_{p+1}` in the `τ^{p+1}` part of `e^{−iτ(X_1+⋯+X_{p+1})} − S^{(p)}_{c'}(τ)`,
divided by `−(−i)^{p+1}`. It is computed exactly in the path representation: with the real
nilpotent matrices `Y_i = E_{i−1,i} ∈ Mat_{p+2}(ℝ)` (`Y_iY_j = 0` unless `j = i + 1`), substituting
`−iτX_i ↦ Y_i` gives `f_p(c') = (S_Y − e^{Y_1+⋯+Y_{p+1}})_{0,p+1}`, where `S_Y` is the gate product
with gates `e^{α_ℓ Y_{j_ℓ}}`; only the word `Y_1 ⋯ Y_{p+1}` reaches entry `(0, p+1)`.
-/

namespace OrderTrotter

/-- The path matrices `Y_i = E_{i−1,i} ∈ Mat_{p+2}(ℝ)` for labels `1 ≤ i ≤ p + 1` (`0` otherwise). -/
noncomputable def pathMat (p i : ℕ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  if h : 1 ≤ i ∧ i ≤ p + 1 then Matrix.single ⟨i - 1, by omega⟩ ⟨i, by omega⟩ 1 else 0

/-- The nondegenerate coefficient `f_p(c')`, `c' ∈ {0,1}^p` (Appendix A): the permuted Suzuki
formula of order `p` with stage sequence `seqOfPattern c'` (a sequence of `1, …, p+1` with
ordering pattern `c'`), evaluated in the path representation. -/
noncomputable def fP (p : ℕ) (c' : Fin p → Bool) : ℝ :=
  ((suzukiList p (seqOfPattern (ofFin c') p)).map
      (fun g => NormedSpace.exp (g.2 • pathMat p g.1))).prod 0 (Fin.last (p + 1)) -
    NormedSpace.exp (∑ i ∈ Finset.Icc 1 (p + 1), pathMat p i) 0 (Fin.last (p + 1))

/-- `E_{H,p} := ‖[H_1, [H_2, …, [H_p, H_{p+1}]]]‖` for the translation-invariant chain with local
operator `h0` (Eq. (A6)), computed on `p + 1` terms (`p + 2` qubits). -/
noncomputable def Ehp (h0 : TwoQubit) (p : ℕ) : ℝ :=
  ‖nestedComm (fun i : Fin (p + 1) => term (p + 1) (fun _ => h0) ((i : ℕ) + 1))‖

/-- The per-term nondegenerate leading-order bound (A7) for a pattern `c` of length `N + p − 1`
(`N = n − p` full blocks): `(1/N) τ^{p+1} E_{H,p} ∑_{j=1}^{N} |f_p(c_j, …, c_{j+p−1})|`. -/
noncomputable def perTermBound (h0 : TwoQubit) (p : ℕ) (τ : ℝ) (N : ℕ) (c : ℕ → Bool) : ℝ :=
  (1 / (N : ℝ)) * (τ ^ (p + 1) * Ehp h0 p * ∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)|)

/-- The minimum of the per-term bound (A7) over all patterns `c ∈ {0,1}^{N+p−1}`. -/
noncomputable def minPerTermBound (h0 : TwoQubit) (p : ℕ) (τ : ℝ) (N : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun c : Fin (N + p - 1) → Bool => perTermBound h0 p τ N (ofFin c))

/-- The mean `(1/N) ∑_{j=1}^{N} |f_p(c_j, …, c_{j+p−1})|` (the `h`-independent factor of (A7)). -/
noncomputable def meanAbsF (p N : ℕ) (c : ℕ → Bool) : ℝ :=
  (∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)|) / N

/-- Its minimum over patterns `c ∈ {0,1}^{N+p−1}` of single-stage depth at most `d`
(`1 + longestRun ≤ d`, Lemma 8). A minimum over a finite set, nonempty for `d ≥ 2`. -/
noncomputable def minMeanAbsFDepth (p d N : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ c : Fin (N + p - 1) → Bool,
    1 + longestRun (N + p) (ofFin c) ≤ d ∧ m = meanAbsF p N (ofFin c)}

/-- The wave-like `2(d−1)`-periodic pattern `c = b^{d−1} (¬b)^{d−1} b^{d−1} …` (`c_1, …, c_{d−1} = b`). -/
def wave (d : ℕ) (b : Bool) (k : ℕ) : Bool :=
  if ((k - 1) / (d - 1)) % 2 = 0 then b else !b

end OrderTrotter


