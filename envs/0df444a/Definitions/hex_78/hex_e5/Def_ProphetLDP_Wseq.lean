-- Prove2me | Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq
-- name    : ProphetLDP_Wseq
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:04.259865+00:00
-- url     : https://prove2.me/theorems/78e51ed3-16ac-5ab9-8833-273ae321f5b9
-- title:
--   φ (eq. (13)), the randomized response R_{w,ε} (eq. (14)), the recursion W_i (eq. (16)) and τ* = first report 1
-- statement:
--   - $\varphi(x,w)=\frac{e^\varepsilon}{1+e^\varepsilon}\max(x,w)+\frac1{1+e^\varepsilon}\min(x,w)$ (eq. (13)).
--   - `rr ε w` is randomized response on the event $\{x\ge w\}$: report $1$ with probability $\frac{e^\varepsilon}{1+e^\varepsilon}$ if $x\ge w$, $\frac1{1+e^\varepsilon}$ if $x<w$.
--   - $R_{w,\varepsilon}$ (eq. (14)) for $X\sim F$: `rr ε w` if $\mathbb E[\varphi(X,w)]\ge\max(\mathbb E[X],w)$; the constant report $1$ if $\mathbb E[X]>\max(w,\mathbb E[\varphi(X,w)])$; the constant report $0$ if $w\ge\max(\mathbb E[X],\mathbb E[\varphi(X,w)])$, the cases tried in this order.
--   - $W_{n+1}=0$, $W_i=\max(\mathbb E[X_i],W_{i+1},\mathbb E[\varphi(X_i,W_{i+1})])$ (eq. (16)); `Wseq ε F i` is $W_{i+1}$ (0-based).
--   - `firstTrue Z` is $\min\{i:Z_i=1\}$, $\infty$ if there is none.
--
--   **Formalization Note.** Computed in $[0,\infty]$. The printed cases of (14) overlap only when $\mathbb E[\varphi]=w\ge\mathbb E[X]$; the first applies. They are exhaustive, so the last branch is exactly the third case.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 4.3, eqs. (13)–(14), p. 10; Theorem 4.4, eq. (16), p. 11

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# `φ`, the randomized-response mechanism `R_{w,ε}`, the recursion `W_i` and the rule "stop at the first `1`"

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, Proposition 4.3, eqs. (13)–(14), p. 10 (PDF 11); Theorem 4.4, eq. (16), p. 11
(PDF 12).

"`φ(x, w) := e^ε/(1+e^ε) max(x, w) + 1/(1+e^ε) min(x, w)`, for `x, w ≥ 0` (13)." "The mechanism
`R_{w,ε}(· | x) := Ber(e^ε/(1+e^ε) 1[x ≥ w] + 1/(1+e^ε) 1[x < w])` if `E[φ(X, w)] ≥ max(E[X], w)`; `1` if
`E[X] > max(w, E[φ(X, w)])`; `0` if `w ≥ max(E[X], E[φ(X, w)])` (14)." Theorem 4.4: "`W_{n+1}(X) = 0` and for
`i ∈ [n]`, `W_i(X) = max(E[X_i], W_{i+1}(X), E[φ(X_i, W_{i+1}(X))])` (16) … `τ* = min{i ∈ [n] : Z_i = 1}`."

**Formalization Note.**
* `phi ε x w` is computed in `[0, ∞]` (the paper's `x, w ≥ 0` are finite there).
* `rr ε w` is randomized response on the predicate `x ≥ w` (weak inequality, as printed): report
  `true` (`1`) with probability `e^ε/(1+e^ε)` when `x ≥ w` and `1/(1+e^ε)` when `x < w`.
* `R ε F w` is eq. (14) for `X ∼ F`; the three printed cases are tried in the printed order (the
  first and third overlap when `E[φ(X, w)] = w ≥ E[X]`; the first applies). They are exhaustive, so
  the last branch is exactly the third case. The constant reports `1`, `0` are `dirac true`,
  `dirac false`.
* `Wseq ε F i` is the paper's `W_{i+1}(X)` (0-based `i`): `Wseq ε F i = 0` for `i ≥ n`.
* `firstTrue Z s = min {i : Z_i(s) = true}`, with `min ∅ = ⊤` (`∞`, never stop).
-/

/-- `φ(x, w) = e^ε/(1+e^ε) max(x, w) + 1/(1+e^ε) min(x, w)` (eq. (13)). -/
noncomputable def phi (ε : ℝ) (x w : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) * max x w +
    ENNReal.ofReal (1 / (1 + Real.exp ε)) * min x w

/-- Binary randomized response on the event `{x ≥ w}`. -/
noncomputable def rr (ε : ℝ) (w : ℝ≥0∞) : Kernel ℝ≥0 Bool :=
  haveI : DecidablePred (· ∈ {x : ℝ≥0 | w ≤ (x : ℝ≥0∞)}) := Classical.decPred _
  Kernel.piecewise (s := {x : ℝ≥0 | w ≤ (x : ℝ≥0∞)})
    (measurableSet_le measurable_const measurable_coe_nnreal_ennreal)
    (Kernel.const ℝ≥0 (bern (ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)))))
    (Kernel.const ℝ≥0 (bern (ENNReal.ofReal (1 / (1 + Real.exp ε)))))

/-- The mechanism `R_{w,ε}` of eq. (14) for `X ∼ F`. -/
noncomputable def R (ε : ℝ) (F : Measure ℝ≥0) (w : ℝ≥0∞) : Kernel ℝ≥0 Bool :=
  haveI := Classical.propDecidable
  if max (mean F) w ≤ ∫⁻ x, phi ε x w ∂F then rr ε w
  else if max w (∫⁻ x, phi ε x w ∂F) < mean F then Kernel.const ℝ≥0 (Measure.dirac true)
  else Kernel.const ℝ≥0 (Measure.dirac false)

/-- The recursion (16): `Wseq ε F i = W_{i+1}(X)` (0-based `i`), `0` for `i ≥ n`. -/
noncomputable def Wseq {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) (i : ℕ) : ℝ≥0∞ :=
  if h : i < n then
    max (max (mean (F ⟨i, h⟩)) (Wseq ε F (i + 1))) (∫⁻ x, phi ε x (Wseq ε F (i + 1)) ∂(F ⟨i, h⟩))
  else 0
termination_by n - i

/-- `min {i : Z_i(s) = true}`, and `⊤` (never stop) if there is no such `i`. -/
def firstTrue {n : ℕ} {S : Type*} (Z : Fin n → S → Bool) (s : S) : WithTop (Fin n) :=
  (Finset.univ.filter fun i => Z i s = true).min

end ProphetLDP


