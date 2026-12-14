-- Prove2me | Definitions.hex_72.hex_da.Def_perishable_inventory_calibration
-- name    : perishable_inventory_calibration
-- status  : Definition
-- author  : @Ming Hu
-- created : 2026-11-25T01:15:29.104544+00:00
-- url     : https://prove2.me/theorems/72daa66c-2aa2-470c-9405-c0e4541a99b3
-- title:
--   The simulation procedure of Proposition 2 and the block objective $J_L$
-- statement:
--   This file defines the procedure of Proposition 2 in an earlier version of the source paper, which computes a base stock from simulated demands, and the block objective of eq. (8) of the current version (eq. (5) earlier), on top of `perishable_inventory_costs`. Only a retired item uses the procedure; the current Proposition 2 uses marks of a reversed store, defined in `perishable_inventory_marks`.
--
--   **Parameters.** With $F^{-1}(u)=\inf\{y:\mathbb P(D\le y)\ge u\}$ the lower quantile of the demand law, $a=p/(p+h+w)$, $z_w^*=F^{-1}(a)$, the newsvendor target $z^*$, $\alpha_{\min}=h/(p+h)$, $\sigma_{\rm grad}=\sqrt{2/\alpha_{\min}}\,(\max\{h,p\}+w/m)$, $r=e/(e-1)$ and $n=\lceil[\sigma_{\rm grad}/(ha(r-1))]^2\rceil$.
--
--   **Procedure on a sequence of draws $\xi_0,\xi_1,\dots$.** If $z^*\le{z_w^*}$, it returns $z^*$ and uses no draws. Otherwise it starts at $s_1=z_w^*$ with the first unused draw at position $0$. In iteration $j=1,\dots,n$, with level $s_j$ and next unused position $\mathrm{pos}$:
--
--   1. the pilot draw is $\xi_{\mathrm{pos}}$; if it is below $z^*$, set $H_j=0$ and move to position $\mathrm{pos}+1$;
--   2. otherwise the clearing cycle is $D_i=\xi_{\mathrm{pos}+i}$ for $i=1,\dots,N$, where $N$ is the least $N\ge1$ with $\xi_{\mathrm{pos}+N}\ge z^*$ (and $N=0$ if there is none); set
--   $$H_j=\sum_{i=1}^{N}\bigl[(h+p)\mathbf 1_{\{D_i\le s_j\}}-p\bigr]+w\,\kappa,$$
--   where $\kappa$ is supplied by a given function as the number of windows of a maximizing collection for $P_{N-1}(s_j)$ on $D_1,\dots,D_{N-1}$, and move to position $\mathrm{pos}+1+N$;
--   3. set $s_{j+1}=\max\{z_w^*,\min\{z^*,\,s_j-\eta H_j\}\}$, the projection onto $[z_w^*,z^*]$, with $\eta=(z^*-z_w^*)/(\sigma_{\rm grad}\sqrt n)$.
--
--   It returns $\widehat s=n^{-1}(s_1+\cdots+s_n)$, and the number of draws used is the position after iteration $n$.
--
--   **Block objective.** For a block length $L\ge m$ and $k=L-m+1$, $C_L^{\rm blk}(s)=g(s)+\frac wk\,\mathbb E P_L(s)$, where $\mathbb E P_L(s)$ is computed from the first $L$ demands of a demand environment.
--
--   **Formalization Note** The Lean names are `lowerQuantile`, `calibLow` ($z_w^*$), `calibG` ($\sigma_{\rm grad}$), `calibIterations` ($n$), `cycleLength` ($N$, a least element via `sInf`, which is $0$ for an empty set), `calibStep` ($H_j$), `calibNext` (next position), `calibState` (level and position), `calibratedStock` ($\widehat s$), `calibDraws` (number of draws) and `blockObjective` ($C_L^{\rm blk}$). The window count is a parameter `count`, so the procedure is defined for every choice of maximizing collection.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.1, eq. (8) (block objective), p. 12; the simulation procedure is Proposition 2 of an earlier version of the paper.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

/-! # Computing a base stock: the simulation procedure of Proposition 2 and the block objective

Source: M. Hu (2026), "A 1.582 Guarantee for Base-Stock Policies in Perishable Inventory Systems
with Lost Sales", Section 4.1: Proposition 2 with the procedure in its proof, and the block
objective of eq. (5). -/

/-- Lower quantile `F⁻¹(u) = inf {y : P(D ≤ y) ≥ u}` of the demand law `μ`. -/
noncomputable def lowerQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  sInf {y : ℝ | u ≤ (μ (Set.Iic y)).toReal}

/-- The left end `ℓ = F⁻¹(a)` of the search interval, with `a = p / (p + h + w)`. -/
noncomputable def calibLow (μ : Measure ℝ) (h p w : ℝ) : ℝ :=
  lowerQuantile μ (p / (p + h + w))

/-- `G = √(2 / q₀) (max {h, p} + w / m)` with `q₀ = h / (p + h)`. -/
noncomputable def calibG (m : ℕ) (h p w : ℝ) : ℝ :=
  Real.sqrt (2 / (h / (p + h))) * (max h p + w / m)

/-- Number of iterations `n = ⌈(G / (h a (r - 1)))²⌉`, with `a = p / (p + h + w)` and
`r = e / (e - 1)`. -/
noncomputable def calibIterations (m : ℕ) (h p w : ℝ) : ℕ :=
  ⌈(calibG m h p w / (h * (p / (p + h + w)) * (Real.exp 1 / (Real.exp 1 - 1) - 1))) ^ 2⌉₊

/-- Length `N` of the clearing cycle that follows position `pos` of the draw sequence `ξ`: the
least `N ≥ 1` with `ξ (pos + N) ≥ z` (the cycle is `ξ (pos + 1), …, ξ (pos + N)`), or `0` if
there is none. -/
noncomputable def cycleLength (ξ : ℕ → ℝ) (z : ℝ) (pos : ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ z ≤ ξ (pos + N)}

/-- The step `H_j` at the current level `s` of an iteration whose pilot draw is `ξ pos`: `0` if
the pilot is below `z`; otherwise, on the clearing cycle `D_i = ξ (pos + i)`, `i = 1, …, N`,
`∑_{i ≤ N} ((h + p) 1{D_i ≤ s} - p) + w · count`, where `count` returns the number of windows of a
maximizing collection for `P_{N-1}(s)` on the first `N - 1` demands of the cycle. -/
noncomputable def calibStep (m : ℕ) (h p w z : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (ξ : ℕ → ℝ) (pos : ℕ) (s : ℝ) : ℝ :=
  if ξ pos < z then 0 else
    ∑ i ∈ Finset.range (cycleLength ξ z pos),
        ((h + p) * (if ξ (pos + 1 + i) ≤ s then 1 else 0) - p) +
      w * (count (fun i => ξ (pos + 1 + i)) (cycleLength ξ z pos - 1) s : ℝ)

/-- Position of the next unused draw after an iteration that starts at position `pos`: one
pilot draw, plus the cycle when the pilot is at least `z`. -/
noncomputable def calibNext (ξ : ℕ → ℝ) (z : ℝ) (pos : ℕ) : ℕ :=
  if ξ pos < z then pos + 1 else pos + 1 + cycleLength ξ z pos

/-- State of the procedure before iteration `j + 1`: the level `s_{j+1}` and the position of the
next unused draw. It starts at `(ℓ, 0)`, and each iteration moves to the projection of
`s - η H` onto `[ℓ, z]`. -/
noncomputable def calibState (m : ℕ) (h p w ℓ z η : ℝ) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (ξ : ℕ → ℝ) : ℕ → ℝ × ℕ
  | 0 => (ℓ, 0)
  | j + 1 =>
    let st := calibState m h p w ℓ z η count ξ j
    (max ℓ (min z (st.1 - η * calibStep m h p w z count ξ st.2 st.1)), calibNext ξ z st.2)

/-- The base stock `ŝ` returned by the procedure on the draws `ξ`: `z` if `z ≤ ℓ`; otherwise the
average `n⁻¹ (s_1 + ⋯ + s_n)` of the first `n` levels, with step size `η = (z - ℓ) / (G √n)`. -/
noncomputable def calibratedStock (μ : Measure ℝ) (m : ℕ) (h p w : ℝ)
    (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) : ℝ :=
  if nvTarget μ h p ≤ calibLow μ h p w then nvTarget μ h p else
    (calibIterations m h p w : ℝ)⁻¹ * ∑ j ∈ Finset.range (calibIterations m h p w),
      (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
        ((nvTarget μ h p - calibLow μ h p w) /
          (calibG m h p w * Real.sqrt (calibIterations m h p w)))
        count ξ j).1

/-- Number of draws the procedure uses on `ξ`: `0` if `z ≤ ℓ`; otherwise the position of the
next unused draw after `n` iterations. -/
noncomputable def calibDraws (μ : Measure ℝ) (m : ℕ) (h p w : ℝ)
    (count : (ℕ → ℝ) → ℕ → ℝ → ℕ) (ξ : ℕ → ℝ) : ℕ :=
  if nvTarget μ h p ≤ calibLow μ h p w then 0 else
    (calibState m h p w (calibLow μ h p w) (nvTarget μ h p)
      ((nvTarget μ h p - calibLow μ h p w) /
        (calibG m h p w * Real.sqrt (calibIterations m h p w)))
      count ξ (calibIterations m h p w)).2

/-- The block objective `J_L(s) = g(s) + (w / k) E P_L(s)` with `k = L - m + 1` (eq. (5)). -/
noncomputable def blockObjective {μ : Measure ℝ} (S : DemandEnv μ) (m L : ℕ) (h p w s : ℝ) : ℝ :=
  mismatch μ h p s + w / ((L - m + 1 : ℕ) : ℝ) *
    ∫ ω, packing m L (fun k => S.D k ω) (fun _ => s) ∂S.P

end PerishableInventory


