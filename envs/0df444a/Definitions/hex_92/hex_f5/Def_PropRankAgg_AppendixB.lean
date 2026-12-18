-- Prove2me | Definitions.hex_92.hex_f5.Def_PropRankAgg_AppendixB
-- name    : PropRankAgg_AppendixB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:44.538609+00:00
-- url     : https://prove2.me/theorems/92f53039-3ade-57bf-b98c-14ca202cff6a
-- title:
--   The construction of Appendix B: $\succ_1, \succ_2, \succ_3, \succ_4$, the profile $R$, $\rhd^*$, $\Delta$ and $d$
-- statement:
--   For $m \ge 5$ and $z = \lfloor (m-1)(m-2)/4 \rfloor$: $\succ_1 = x_1, x_2, \dots, x_m$; $\succ_2 = x_1, x_m, \dots, x_2$; $\succ_3$ is any ranking that puts $x_1$ last and agrees with $\succ_1$ on exactly $z$ pairs; $\succ_4$ puts $x_1$ last and orders $x_2, \dots, x_m$ inversely to $\succ_3$. The profile is $R(\succ_1) = \frac{m/5}{\binom m2}$, $R(\succ_2) = R(\succ_3) = R(\succ_4) = \frac13\left(1 - \frac{m/5}{\binom m2}\right)$. Further $\rhd^* = x_m, \dots, x_1$, $\Delta(\succ, \rhd) = |\{(x,y) \in (C \setminus \{x_1\})^2 : x \succ y,\ y \rhd x\}|$, and $d = 1 + |\{x \ne x_1 : x \rhd x_1\}|$ is the rank of $x_1$ in $\rhd$.
--
--   **Formalization Note** $x_1$ is index $0$. Appendix B writes the weights multiplied by $\binom m2$; the normalized weights of the proof sketch (p. 7) are used, which the paper notes does not change the outcome. The profile is the sum of four indicator terms (the four rankings are distinct for $m \ge 3$). $\succ_2$ is built as the reversal followed by the cyclic shift $i \mapsto i + 1 \bmod m$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Appendix B, p. 26 (PDF 27); proof sketch of Proposition 3.1, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- `≻₁ = x₁, x₂, …, x_m` of the proof of Proposition 3.1 (arXiv:2508.16177v2, Appendix B, p. 26,
PDF 27): candidate `xⱼ` (index `j - 1`) at position `j`. -/
def appB_r1 (m : ℕ) : Ranking m := Equiv.refl _

/-- `≻₂ = x₁, x_m, …, x₂` (arXiv:2508.16177v2, Appendix B, p. 26): `x₁` first, then `x₂, …, x_m` in
reverse order. As a position map, index `0 ↦ 0` and index `j ↦ m - j` for `1 ≤ j ≤ m - 1`
(the reversal `j ↦ m - 1 - j` followed by the cyclic shift `i ↦ i + 1 mod m`). -/
def appB_r2 (m : ℕ) : Ranking m := Fin.revPerm.trans (finRotate m)

/-- `▷* = x_m, …, x₁` (arXiv:2508.16177v2, Appendix B, p. 26): the inverse of `≻₁`; as a position map
`j ↦ m - 1 - j`. -/
def appB_rstar (m : ℕ) : Ranking m := Fin.revPerm

/-- `z = ⌊(m - 1)(m - 2)/4⌋` (arXiv:2508.16177v2, Appendix B, p. 26), the number of pairs on which
`≻₃` agrees with `≻₁`. -/
def appB_z (m : ℕ) : ℕ := (m - 1) * (m - 2) / 4

/-- `≻₃` is admissible (arXiv:2508.16177v2, Appendix B, p. 26): it "puts `x₁` last and agrees with
exactly `z` pairs with `≻₁`", i.e. `u(≻₃, ≻₁) = z`.

**Formalization Note** `x₁` is the candidate of index `0`; "last" is 0-based position `m - 1`. -/
def AppBIsR3 {m : ℕ} (r3 : Ranking m) : Prop :=
  (∀ x : Fin m, (x : ℕ) = 0 → (r3 x : ℕ) + 1 = m) ∧ util r3 (appB_r1 m) = appB_z m

/-- `≻₄` is admissible for `≻₃` (arXiv:2508.16177v2, Appendix B, p. 26): it "puts `x₁` last and
orders the remaining pairs exactly inversely to `≻₃`". -/
def AppBIsR4 {m : ℕ} (r3 r4 : Ranking m) : Prop :=
  (∀ x : Fin m, (x : ℕ) = 0 → (r4 x : ℕ) + 1 = m) ∧
    ∀ x y : Fin m, (x : ℕ) ≠ 0 → (y : ℕ) ≠ 0 → (r4.Prefers x y ↔ r3.Prefers y x)

/-- The weight `R(≻₁) = (m/5)/C(m,2)` (arXiv:2508.16177v2, Proposition 3.1 and Appendix B). -/
noncomputable def appB_w1 (m : ℕ) : ℝ := ((m : ℝ) / 5) / (m.choose 2 : ℝ)

/-- The weight `R(≻₂) = R(≻₃) = R(≻₄) = (1/3)(1 - (m/5)/C(m,2))` (arXiv:2508.16177v2, §3, p. 7). -/
noncomputable def appB_w (m : ℕ) : ℝ := (1 - appB_w1 m) / 3

/-- The **profile of Appendix B** (arXiv:2508.16177v2, proof sketch of Proposition 3.1, p. 7, PDF 8,
and Appendix B, p. 26, PDF 27): `R(≻₁) = (m/5)/C(m,2)`, `R(≻₂) = R(≻₃) = R(≻₄) = (1/3)(1 - (m/5)/C(m,2))`,
and `R = 0` on every other ranking.

**Formalization Note** Appendix B writes the weights multiplied by `C(m,2)` (summing to `C(m,2)`)
and notes that this does not change the outcome; we use the normalized weights of the proof sketch,
so that `R` is a profile. The four summands are added, so `R` is well defined even before one checks
that `≻₁, …, ≻₄` are distinct (they are, for `m ≥ 3`). -/
noncomputable def appBProfile {m : ℕ} (r3 r4 : Ranking m) : Ranking m → ℝ := fun p =>
  (if p = appB_r1 m then appB_w1 m else 0) + (if p = appB_r2 m then appB_w m else 0) +
    (if p = r3 then appB_w m else 0) + (if p = r4 then appB_w m else 0)

/-- `Δ(≻, ▷) = |{(x, y) ∈ (C \ {x₁})² : x ≻ y and y ▷ x}|` (arXiv:2508.16177v2, Appendix B, p. 26):
the swap distance after removing `x₁` (index `0`) from both rankings. -/
def appB_delta {m : ℕ} (p o : Ranking m) : ℕ :=
  (Finset.univ.filter (fun xy : Fin m × Fin m =>
    (xy.1 : ℕ) ≠ 0 ∧ (xy.2 : ℕ) ≠ 0 ∧ p.Prefers xy.1 xy.2 ∧ o.Prefers xy.2 xy.1)).card

/-- `d = 1 + |{x ∈ C \ {x₁} : x ▷ x₁}|`, the rank of `x₁` (index `0`) in `▷`
(arXiv:2508.16177v2, Appendix B, p. 26). -/
def appB_d {m : ℕ} (o : Ranking m) : ℕ :=
  1 + (Finset.univ.filter (fun x : Fin m =>
    (x : ℕ) ≠ 0 ∧ ∀ y : Fin m, (y : ℕ) = 0 → o.Prefers x y)).card

end PropRankAgg


