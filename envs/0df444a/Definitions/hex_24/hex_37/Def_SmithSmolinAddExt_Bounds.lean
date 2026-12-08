-- Prove2me | Definitions.hex_24.hex_37.Def_SmithSmolinAddExt_Bounds
-- name    : SmithSmolinAddExt_Bounds
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:54:54.228506+00:00
-- url     : https://prove2.me/theorems/243730cf-b19b-57eb-852a-527bb8e1faad
-- title:
--   $\Delta(p)$, the greatest convex minorant $\mathrm{co}[f_1,\dots,f_n]$ and $\gamma(p)=4\sqrt{1-p}(1-\sqrt{1-p})$
-- statement:
--   $H$ is the binary entropy in bits.
--
--   * $\Delta(p)=\min\;H\big(\tfrac12[1+\sin u\sin v]\big)-H\big(\tfrac12[1+\cos u\cos v]\big)$ over all real $(u,v)$ with $\cos^2(u/2)\cos^2(v/2)=1-p$, written as an infimum (for $p\in[0,1]$ the set is nonempty, the values lie in $[-1,1]$ and the minimum is attained).
--   * $\mathrm{co}[f_1,\dots,f_n]$ on a domain $D$: the pointwise supremum of all functions convex on $D$ that are $\le f_i$ on $D$ for every $i$ — the maximal convex function below all $f_i$.
--   * $\gamma(p)=4\sqrt{1-p}\,(1-\sqrt{1-p})$ (Corollary 7).
--
--   **Formalization Note** $H$ is the published `WildeQIT.binaryEntropy`. The theorems use $D=[0,1/4]$, where every supremum here is over a nonempty set bounded above.
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Theorem 6 and Corollary 7, PDF p. 3

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Theorem 6 and
Corollary 7 (PDF p. 3): the function `Δ(p)`, the greatest convex minorant `co[f₁, …, fₙ]` and
`γ(p) = 4√(1 − p)(1 − √(1 − p))`. `H` is the published binary entropy `WildeQIT.binaryEntropy`
(bits, `H(0) = H(1) = 0`).
-/

namespace SmithSmolinAddExt

/-- **`Δ(p)`** (Theorem 6, PDF p. 3): the minimum of
`H(½[1 + sin u sin v]) − H(½[1 + cos u cos v])` over all real `(u, v)` with
`cos²(u/2) cos²(v/2) = 1 − p`, as an infimum. For `p ∈ [0, 1]` the constraint set is nonempty
and compact modulo `2π` and the values lie in `[−1, 1]`, so the infimum is attained (the paper's
minimum). -/
noncomputable def Delta (p : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ u v : ℝ, Real.cos (u / 2) ^ 2 * Real.cos (v / 2) ^ 2 = 1 - p ∧
    y = WildeQIT.binaryEntropy ((1 + Real.sin u * Real.sin v) / 2) -
      WildeQIT.binaryEntropy ((1 + Real.cos u * Real.cos v) / 2)}

/-- **`co[f₁, …, fₙ]`** (Theorem 6, PDF p. 3: "the maximal convex function that is less than or
equal to all `fᵢ`"), on a domain `D`: the pointwise supremum of all functions convex on `D` that
are `≤ fᵢ` on `D` for every `i`. This supremum is itself convex and `≤ every fᵢ`, so it is the
maximal one. -/
noncomputable def convexMinorant (D : Set ℝ) {n : ℕ} (f : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ g : ℝ → ℝ, ConvexOn ℝ D g ∧ (∀ i, ∀ t ∈ D, g t ≤ f i t) ∧ g x = y}

/-- `γ(p) = 4√(1 − p)(1 − √(1 − p))` (Corollary 7, PDF p. 3). -/
noncomputable def gammaDep (p : ℝ) : ℝ := 4 * Real.sqrt (1 - p) * (1 - Real.sqrt (1 - p))

end SmithSmolinAddExt


