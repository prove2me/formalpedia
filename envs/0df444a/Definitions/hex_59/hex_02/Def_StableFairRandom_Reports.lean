-- Prove2me | Definitions.hex_59.hex_02.Def_StableFairRandom_Reports
-- name    : StableFairRandom_Reports
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:31.384576+00:00
-- url     : https://prove2.me/theorems/5902aff2-00cf-5ee4-a187-14c69ad0bd57
-- title:
--   Ordinal reports and compatible valuation profiles
-- statement:
--   (Section 4.1, p. 15.) Agent $k$ of the true market reports the weak order $s\succsim_k t\iff v_k(s)\ge v_k(t)$ on $\{0,\dots,q\}^{A_k}$ (infeasible bundles have value $-\infty$ and tie below every feasible one). A market $(I,J,(u_k))$ with the same $q$ is **compatible** with these reports if every $u_k$ is M♮-concave, $\mathrm{dom}(u_k)\subseteq\{0,\dots,q\}^{A_k}$, $u_k(0)=0$, and $u_k$ induces the same weak order on $\{0,\dots,q\}^{A_k}$.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Section 4.1, p. 15

import Mathlib
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market

/-!
# Ordinal reports and compatible valuation profiles

Imamura and Kawase, arXiv:2606.18574v2, Section 4.1 (p. 15).
-/

namespace StableFairRandom

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Compatible valuation profile** (Section 4.1, p. 15). Agent `k` of the true market `M`
reports the weak order `s ≿_k t ⟺ v_k(s) ≥ v_k(t)` on `{0,…,q}^{A_k}` (infeasible bundles,
value `−∞`, tied below every feasible one). The market `M'` (same agents) is compatible with
these reports if every `u_k` is M♮-concave, has `dom(u_k) ⊆ {0,…,q}^{A_k}` and `u_k(0) = 0`
(`M'.IsValid`, `M'.IsMNat`, with the same `q`), and induces the same weak order on
`{0,…,q}^{A_k}`. -/
def Market.CompatibleWith (M' M : Market I J) : Prop :=
  M'.q = M.q ∧ M'.IsValid ∧ M'.IsMNat ∧
    (∀ i (s t : J → ℤ), InBox M.q s → InBox M.q t → (M'.vW i t ≤ M'.vW i s ↔ M.vW i t ≤ M.vW i s)) ∧
    (∀ j (s t : I → ℤ), InBox M.q s → InBox M.q t → (M'.vF j t ≤ M'.vF j s ↔ M.vF j t ≤ M.vF j s))

end StableFairRandom


