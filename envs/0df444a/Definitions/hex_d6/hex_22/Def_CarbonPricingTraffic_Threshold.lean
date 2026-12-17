-- Prove2me | Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold
-- name    : CarbonPricingTraffic_Threshold
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:08.843664+00:00
-- url     : https://prove2.me/theorems/d6227523-fa12-55e5-bdba-f734c4b01ec5
-- title:
--   The price threshold of Corollary 3.1
-- statement:
--   For a single class with constant factors $g_{i,p}$ and travel times $\tau$:
--   $\bar\tau_i=\sup_{x\in F,p\in P_i}\tau_{i,p}(x)$, $\underline\tau_i=\inf_{x\in F,p\in P_i}\tau_{i,p}(x)$, $g^*_i=\min_{p\in P_i}g_{i,p}$, $g^\circ_i=\min\{g_{i,p} : g_{i,p}>g^*_i\}$, and the threshold term $(\bar\tau_i-\underline\tau_i)/(g^\circ_i-g^*_i)$, which is $0$ when every path of $i$ has the same externality ($g^\circ_i=\infty$).
--
--   **Formalization Note** These are real `sSup`/`sInf`. For $\tau$ continuous on the compact nonempty $F$ (as Corollary 3.1 assumes) the sets are compact and nonempty, so they are the max and min; $g^*_i$, $g^\circ_i$ are minima of finite nonempty sets (the latter used only when nonempty).
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.1, p. 13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-!
# The price threshold of Corollary 3.1

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, Corollary 3.1 (p. 13, PDF 13): for a single externality class with constant
factors `g_{i,p}`,
`τ̄_i = sup_{x ∈ F, p ∈ P_i} τ_{i,p}(x)`, `τ_i = inf_{x ∈ F, p ∈ P_i} τ_{i,p}(x)`,
`g*_i = min_{p ∈ P_i} g_{i,p}`, `g°_i = inf {g_{i,p} | p ∈ P_i, g_{i,p} > g*_i}` (`∞` if every path of
`i` has the same externality), and the threshold term `(τ̄_i − τ_i)/(g°_i − g*_i)`.

**Formalization Note.**
* `tauSup`/`tauInf` are real `sSup`/`sInf` of `{τ_{i,p}(x) | x ∈ F, p ∈ P_i}`. For `τ` continuous on
  the compact nonempty `F` this set is a finite union of compact nonempty sets, so they are the
  max and min; Corollary 3.1 assumes continuity.
* `gStar`/`gCirc` are real `sInf` of finite sets; `gStar` is over the nonempty `P_i`, `gCirc` over the
  paths with externality above `g*_i`, used only when that set is nonempty.
* `cor31Term i` is `(τ̄_i − τ_i)/(g°_i − g*_i)` when some path of `i` has externality above
  `g*_i`, and `0` when `g°_i = ∞` (the fraction is defined to be `0` then, proof of Theorem 3.3,
  eq. (2), p. 13). Its denominator is then positive.
-/

namespace Inst

variable {N : Inst}

/-- `τ̄_i = sup_{x ∈ F, p ∈ P_i} τ_{i,p}(x)` (Corollary 3.1). -/
noncomputable def tauSup (τ : N.Flow → N.Flow) (i : N.I) : ℝ :=
  sSup {r | ∃ x ∈ N.feasible, ∃ p : N.P i, r = τ x ⟨i, p⟩}

/-- `τ_i = inf_{x ∈ F, p ∈ P_i} τ_{i,p}(x)` (Corollary 3.1). -/
noncomputable def tauInf (τ : N.Flow → N.Flow) (i : N.I) : ℝ :=
  sInf {r | ∃ x ∈ N.feasible, ∃ p : N.P i, r = τ x ⟨i, p⟩}

/-- `g*_i = min_{p ∈ P_i} g_{i,p}` (Corollary 3.1). -/
noncomputable def gStar (g0 : N.Path → ℝ) (i : N.I) : ℝ :=
  sInf {r | ∃ p : N.P i, r = g0 ⟨i, p⟩}

/-- `g°_i = min {g_{i,p} | g_{i,p} > g*_i}` (Corollary 3.1), used only when this set is nonempty. -/
noncomputable def gCirc (g0 : N.Path → ℝ) (i : N.I) : ℝ :=
  sInf {r | ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ ∧ r = g0 ⟨i, p⟩}

/-- The term `(τ̄_i − τ_i)/(g°_i − g*_i)` of Corollary 3.1, `0` if `g°_i = ∞`. -/
noncomputable def cor31Term (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (i : N.I) : ℝ :=
  open Classical in
  if ∃ p : N.P i, gStar g0 i < g0 ⟨i, p⟩ then
    (tauSup τ i - tauInf τ i) / (gCirc g0 i - gStar g0 i)
  else 0

end Inst

end CarbonPricingTraffic


