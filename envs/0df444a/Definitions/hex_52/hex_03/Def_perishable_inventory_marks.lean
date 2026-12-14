-- Prove2me | Definitions.hex_52.hex_03.Def_perishable_inventory_marks
-- name    : perishable_inventory_marks
-- status  : Definition
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:27.047633+00:00
-- url     : https://prove2.me/theorems/5203189e-2300-54ef-b563-2dab419051c3
-- title:
--   Computing a base stock from marks of a reversed store (Proposition 2)
-- statement:
--   This file defines the procedure of Proposition 2 of the source paper, which computes a base stock from simulated demands using marks of a reversed store, on top of `perishable_inventory_calibration`.
--
--   **Reversed store.** For demands $d_0,\dots,d_{n-1}$ and a constant target $s$, `reversedFirstExpiry m n d s` is the expiry on the first date of a store that starts empty, orders up to $s$ every period and serves $d_{n-1},\dots,d_0$ in this order. By the FIFO identity (Proposition 1) applied to the reversed sequence, it equals $P_{1:n}(s)-P_{2:n}(s)$, the drop in the largest total surplus of disjoint complete lifetime windows when the first date is removed. In the paper this is $R_1(s)$ in eq. (B.1).
--
--   **Mark.** `reversedFirstMark m n d s z` is the right derivative of this expiry at $s$ when $s<z$ and its left derivative when $s\ge z$. The first date is marked when this derivative equals one.
--
--   **Procedure on draws $\xi_0,\xi_1,\dots$.** `clearingLength` gives the length $N$ of the clearing cycle that starts at a position, through the first draw of at least $z^*$. `markStep` is the slope estimate $(p+h)\mathbf 1_{\{D_1\le s\}}-p+wM_1$, with $D_1<s$ in the indicator when $s\ge z^*$. `markIterations` is $\widehat n=\lceil[H_{\rm cal}(p+h+w)/(hp(\gamma-1))]^2\rceil$ with $H_{\rm cal}=\max\{p,h+w\}$ and $\gamma=1/(1-x)$. `markState` runs the projected iterations from $s_1=z_w^*$ with step size $\eta=(z^*-z_w^*)/(H_{\rm cal}\sqrt{\widehat n})$, one clearing cycle per iteration, and `markStock` returns $z^*$ if $z^*\le z_w^*$ and otherwise the average of $s_1,\dots,s_{\widehat n}$. `markDraws` is the number of draws used.
--
--   **Formalization Note** The procedure takes the root $x$ of Theorem 1 as a parameter, because $\widehat n$ depends on $\gamma_\star=1/(1-x_\star)$. The lower quantile $z_w^*=F^{-1}(p/(p+h+w))$ is `calibLow` from `perishable_inventory_calibration`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.1, the marks (p. 11) and Proposition 2 (Computing a Base Stock) with the procedure after it (p. 12); Online Appendix B.1, the reversed store's expiry recursion (B.3) and its marks, pp. ec6-ec7, and B.2, pp. ec13-ec14.

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

/-! # Computing a base stock from marks of a reversed store

Source: M. Hu (2026), "A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory
Systems", Section 4.1 (Proposition 2 and the procedure after it) and Online Appendix B.1
(eq. (B.1) and the marks) and B.2. -/

/-- Expiry `R₁(s)` on the first date of the demands `d 0, …, d (n - 1)` at a store that starts
empty, orders up to `s` every period and serves these demands in reverse order, `d (n - 1)`
first. By the FIFO identity applied to the reversed sequence, it is `P_{1:n}(s) - P_{2:n}(s)`,
the drop in the largest total surplus of disjoint complete lifetime windows when the first date
is removed. -/
noncomputable def reversedFirstExpiry (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) : ℝ :=
  packing m n d (fun _ => s) - packing m (n - 1) (fun i => d (i + 1)) (fun _ => s)

/-- The mark `M₁(s)` on the first date: the right derivative of `reversedFirstExpiry` at `s`
when `s < z`, and its left derivative when `z ≤ s`. -/
noncomputable def reversedFirstMark (m n : ℕ) (d : ℕ → ℝ) (s z : ℝ) : ℝ :=
  if s < z then derivWithin (reversedFirstExpiry m n d) (Set.Ici s) s
  else derivWithin (reversedFirstExpiry m n d) (Set.Iic s) s

/-- Length `N` of the clearing cycle that starts at position `pos` of the draws `ξ`: the least
`N ≥ 1` with `ξ (pos + N - 1) ≥ z`, so the cycle is `ξ pos, …, ξ (pos + N - 1)`, or `0` if
there is none. -/
noncomputable def clearingLength (ξ : ℕ → ℝ) (z : ℝ) (pos : ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ z ≤ ξ (pos + N - 1)}

/-- Slope estimate of one iteration at level `s` from the cycle that starts at `pos`, with
`D₁ = ξ pos`: `(p + h) 1{D₁ ≤ s} - p + w M₁(s)`, where the indicator uses `D₁ < s` when
`z ≤ s`. -/
noncomputable def markStep (m : ℕ) (h p w z : ℝ) (ξ : ℕ → ℝ) (pos : ℕ) (s : ℝ) : ℝ :=
  (p + h) * (if s < z then (if ξ pos ≤ s then 1 else 0) else (if ξ pos < s then 1 else 0)) - p +
    w * reversedFirstMark m (clearingLength ξ z pos) (fun i => ξ (pos + i)) s z

/-- `H_cal = max {p, h + w}`, a bound on the absolute value of the slope estimate. -/
noncomputable def markBound (h p w : ℝ) : ℝ :=
  max p (h + w)

/-- Number of iterations `n̂ = ⌈[H_cal (p + h + w) / (h p (γ - 1))]²⌉` with `γ = 1 / (1 - x)`. -/
noncomputable def markIterations (h p w x : ℝ) : ℕ :=
  ⌈(markBound h p w * (p + h + w) / (h * p * (1 / (1 - x) - 1))) ^ 2⌉₊

/-- State before iteration `j + 1`: the level `s_{j+1}` and the position of the next unused
draw. It starts at `(ℓ, 0)`; iteration `j + 1` uses the clearing cycle that starts at the
current position and moves to the projection of `s - η · step` onto `[ℓ, z]`. -/
noncomputable def markState (m : ℕ) (h p w ℓ z η : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ × ℕ
  | 0 => (ℓ, 0)
  | j + 1 =>
    let st := markState m h p w ℓ z η ξ j
    (max ℓ (min z (st.1 - η * markStep m h p w z ξ st.2 st.1)),
      st.2 + clearingLength ξ z st.2)

/-- The base stock `ŝ` returned on the draws `ξ`: `z` if `z ≤ ℓ`; otherwise the average
`n̂⁻¹ (s_1 + ⋯ + s_n̂)` of the first `n̂` levels, with step size `η = (z - ℓ) / (H_cal √n̂)`,
`ℓ = F⁻¹(p / (p + h + w))` and `z` the newsvendor target. -/
noncomputable def markStock (μ : Measure ℝ) (m : ℕ) (h p w x : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  if nvTarget μ h p ≤ calibLow μ h p w then nvTarget μ h p else
    (markIterations h p w x : ℝ)⁻¹ * ∑ j ∈ Finset.range (markIterations h p w x),
      (markState m h p w (calibLow μ h p w) (nvTarget μ h p)
        ((nvTarget μ h p - calibLow μ h p w) /
          (markBound h p w * Real.sqrt (markIterations h p w x)))
        ξ j).1

/-- Number of draws the procedure uses on `ξ`: `0` if `z ≤ ℓ`; otherwise the position of the
next unused draw after `n̂` iterations. -/
noncomputable def markDraws (μ : Measure ℝ) (m : ℕ) (h p w x : ℝ) (ξ : ℕ → ℝ) : ℕ :=
  if nvTarget μ h p ≤ calibLow μ h p w then 0 else
    (markState m h p w (calibLow μ h p w) (nvTarget μ h p)
      ((nvTarget μ h p - calibLow μ h p w) /
        (markBound h p w * Real.sqrt (markIterations h p w x)))
      ξ (markIterations h p w x)).2

end PerishableInventory


