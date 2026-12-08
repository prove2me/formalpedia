-- Prove2me | Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
-- name    : OrderTrotter_ProductFormula
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:51.587618+00:00
-- url     : https://prove2.me/theorems/c74e0884-4b85-57b7-b443-229b2ab039ac
-- title:
--   Product formulas, gate deletion and the ($\pi$-permuted) Suzuki-Trotter formulas $S^{(p)}_\pi$
-- statement:
--   A product formula is a gate list $(j_\ell,\alpha_\ell)_{\ell=1}^M$ of labels and real coefficients, $S(\tau)=\prod_{\ell=1}^Me^{-i\alpha_\ell\tau H_{j_\ell}}$ in the forward product convention $\prod_{j=1}^kA_j=A_1\cdots A_k$ (Eqs. (7)-(8)). Deleting gates (replacing them by $I$) keeps the others in order with their durations. The second-order formula with stage sequence $s_1,\dots,s_n$ is $\prod_{j=1}^ne^{-iH_{s_j}\tau/2}\prod_{j=n}^1e^{-iH_{s_j}\tau/2}$ (Eqs. (9), (11)); for even $p\ge4$, $S^{(p)}(\tau)=S^{(p-2)}(\mu_p\tau)^2S^{(p-2)}((1-4\mu_p)\tau)S^{(p-2)}(\mu_p\tau)^2$ with $\mu_p=(4-4^{1/(p-1)})^{-1}$ (Eqs. (10), (12)). With $s=(\pi(1),\dots,\pi(n))$ this is the $\pi$-permuted formula $S^{(p)}_\pi$ (Definition 6); $s=(1,\dots,n)$ gives Definition 5.
--
--   **Formalization Note** Formulas are gate lists (`List (ℕ × ℝ)`), evaluated by `prodFormula X gs τ` in any complex topological algebra; `keep P` deletes the gates whose label fails `P`. `suzukiList p s` is defined for even $p\ge2$ (index $p/2-1$ of the recursion). The published `HamSimTradeoff_AncillaDepth_Suzuki` multiplies the reversed sweep first and carries weights, so it is not reused.
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Eqs. (7)-(13), Definitions 5-7, p. 5; Eq. (28), p. 8

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern

set_option autoImplicit false

/-!
Product formulas, gate deletion and (permuted) Suzuki-Trotter formulas (arXiv:2610.03672v1,
Eqs. (7)-(13), Definitions 5-6, p. 5; Eq. (28), p. 8).

A product formula is a gate list `[(j_1, α_1), …, (j_M, α_M)]` of term labels and real
coefficients; with terms `X : ℕ → 𝔸` it is `S(τ) = ∏_{ℓ=1}^{M} e^{−i α_ℓ τ X_{j_ℓ}}` in the
forward product convention (Eq. (7)): the factor `ℓ = 1` is leftmost. Deleting a gate (replacing
it by `I`, Eq. (28)) is removing it from the list; the other gates keep their order and durations.
-/

namespace OrderTrotter

/-- A gate list `(j_ℓ, α_ℓ)_{ℓ=1..M}` (label, real coefficient). -/
abbrev GateList := List (ℕ × ℝ)

section Generic

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- The gate `e^{−i α τ X_j}` of `g = (j, α)` at step size `τ` (duration `δ = α τ`). -/
noncomputable def gate (X : ℕ → 𝔸) (τ : ℝ) (g : ℕ × ℝ) : 𝔸 :=
  evol (X g.1) (g.2 * τ)

/-- The product formula `S(τ) = ∏_{ℓ=1}^{M} e^{−i α_ℓ τ X_{j_ℓ}}` (forward order, Eq. (8)). -/
noncomputable def prodFormula (X : ℕ → 𝔸) (gs : GateList) (τ : ℝ) : 𝔸 :=
  (gs.map (gate X τ)).prod

end Generic

/-- Gate deletion: keep exactly the gates whose label satisfies `P` (the others are replaced by
`I`), in their original order and with their original coefficients. -/
def keep (P : ℕ → Prop) [DecidablePred P] (gs : GateList) : GateList :=
  gs.filter (fun g => decide (P g.1))

/-- Multiply every coefficient by `c`: `S(c τ)` as a gate list. -/
def scaleList (c : ℝ) (gs : GateList) : GateList :=
  gs.map fun g => (g.1, c * g.2)

/-- `µ_p = (4 − 4^{1/(p−1)})^{−1}` (Definition 5). -/
noncomputable def suzukiMu (p : ℕ) : ℝ :=
  (4 - (4 : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)))⁻¹

/-- The second-order formula with stage sequence `s = [s_1, …, s_n]` of labels (Eqs. (9), (11)):
`∏_{j=1}^{n} e^{−i H_{s_j} τ/2} ∏_{j=n}^{1} e^{−i H_{s_j} τ/2}` (forward sweep first). -/
noncomputable def suzuki2List (s : List ℕ) : GateList :=
  s.map (fun j => (j, (1 : ℝ) / 2)) ++ s.reverse.map (fun j => (j, (1 : ℝ) / 2))

/-- `suzukiListAux s k` is the Suzuki formula of order `2k + 2` (Eqs. (10), (12)):
`S^{(p)}(τ) = S^{(p−2)}(µ_pτ) S^{(p−2)}(µ_pτ) S^{(p−2)}((1−4µ_p)τ) S^{(p−2)}(µ_pτ) S^{(p−2)}(µ_pτ)`. -/
noncomputable def suzukiListAux (s : List ℕ) : ℕ → GateList
  | 0 => suzuki2List s
  | k + 1 =>
      scaleList (suzukiMu (2 * k + 4)) (suzukiListAux s k) ++
      scaleList (suzukiMu (2 * k + 4)) (suzukiListAux s k) ++
      scaleList (1 - 4 * suzukiMu (2 * k + 4)) (suzukiListAux s k) ++
      scaleList (suzukiMu (2 * k + 4)) (suzukiListAux s k) ++
      scaleList (suzukiMu (2 * k + 4)) (suzukiListAux s k)

/-- The `p`-th order Suzuki-Trotter formula (`p` even, `p ≥ 2`) with stage sequence `s`, as a
gate list. With `s = seq π = [π(1), …, π(n)]` it is the `π`-permuted Suzuki formula
`S^{(p)}_π` of Definition 6; with `s = [1, …, n]` it is `S^{(p)}` of Definition 5. -/
noncomputable def suzukiList (p : ℕ) (s : List ℕ) : GateList :=
  suzukiListAux s (p / 2 - 1)

/-- The `π`-permuted `p`-th order Suzuki-Trotter formula `S^{(p)}_π(τ)` of terms `X`
(Definition 6, Eq. (11)-(12)). -/
noncomputable def suzuki {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (X : ℕ → 𝔸) (p : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : ℝ) : 𝔸 :=
  prodFormula X (suzukiList p (seq π)) τ

end OrderTrotter


