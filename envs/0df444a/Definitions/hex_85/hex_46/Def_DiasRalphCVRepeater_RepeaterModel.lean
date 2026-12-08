-- Prove2me | Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel
-- name    : DiasRalphCVRepeater_RepeaterModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:57.978101+00:00
-- url     : https://prove2.me/theorems/85463539-c1c0-58e8-b861-744ccbf883fd
-- title:
--   Repeater success model $P_M=P^{k+1}$ for $M=2^k$ links, and the ideal-box transmission model
-- statement:
--   - **Links.** The repeater with $k$ levels of concatenation above the base level has $M=2^k$ links (Fig. 2: $M=1,2,4$).
--   - **Success model (p. 3).** Let $P$ be the success probability of one iteration of the error-correction protocol (Fig. 2(a)). Ideal memories hold the states while each level heralds success before the next level proceeds, so there is one factor $P$ per level: $P_M=P^{k+1}$ ($M=1\mapsto P$, $M=2\mapsto P^2$, $M=4\mapsto P^3$).
--   - **Ideal box (eq. (2)).** An ideal error-correction box with entanglement strength $\chi$ and gain $g$ maps $|\alpha\rangle\mapsto|g\sqrt t\chi\alpha\rangle$ on a channel of transmission $t$. It therefore turns that channel into one of transmission $g^2\chi^2t$. Channels in series multiply transmissions.
--   - **Physical and effective transmission.** $\mathrm{phys}(0)=\eta$ and $\mathrm{phys}(k+1)=\mathrm{phys}(k)^2$. Level $0$ is one box over one segment, $\mathrm{eff}(0)=g^2\chi^2\eta$. Level $k+1$ is one box over two level-$k$ protocols in series, $\mathrm{eff}(k+1)=g^2\chi^2\,\mathrm{eff}(k)^2$.
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Sec. III, pp. 2-3 (eqs. (2)-(4), Fig. 2)

import Mathlib

/-!
# Repeater success model and ideal-box transmission model

Dias, Ralph, arXiv:1611.02794v1, Sec. III, pp. 2-3 (eqs. (2)-(4), Fig. 2).

* `links k = M = 2^k`: the repeater with `k` levels of concatenation above the base level.
* `repeaterSuccess P k = P_M = P^{k+1}`: with `P` the success probability of one iteration of the
  error-correction protocol (Fig. 2(a)), every level of concatenation heralds success before the
  next proceeds (ideal memories), one factor `P` per level: `M = 1 ↦ P`, `M = 2 ↦ P²`,
  `M = 4 ↦ P³` (p. 3).
* `idealBox g χ t = g²χ² t`: an ideal error-correction box (ideal NLA, transformation (2)
  `|α⟩ ↦ |g√t χ α⟩`) turns a channel of transmission `t` into one of transmission `g²χ²t`.
* `series t₁ t₂ = t₁ t₂`: channels in series multiply transmissions.
* `physTrans η k`: the physical channel of the level-`k` repeater, `M = 2^k` segments of
  transmission `η` in series.
* `effTrans g χ η k`: its effective transmission; level `0` is one box over one segment,
  level `k+1` is one box over two level-`k` protocols in series (Fig. 2).
-/

noncomputable section

namespace DiasRalphCVRepeater

/-- Number of links `M = 2^k` of the repeater with `k` levels of concatenation. -/
def links (k : ℕ) : ℕ := 2 ^ k

/-- Success probability `P_M = P^{k+1}` of the repeater with `M = 2^k` links (p. 3). -/
def repeaterSuccess (P : ℝ) (k : ℕ) : ℝ := P ^ (k + 1)

/-- An ideal error-correction box with entanglement strength `χ` and gain `g` maps a channel of
transmission `t` to one of transmission `g²χ²t` (eq. (2)). -/
def idealBox (g χ t : ℝ) : ℝ := g ^ 2 * χ ^ 2 * t

/-- Two channels in series: transmissions multiply. -/
def series (t₁ t₂ : ℝ) : ℝ := t₁ * t₂

/-- Physical transmission of the level-`k` repeater: `phys 0 = η`,
`phys (k+1) = phys k · phys k`. -/
def physTrans (η : ℝ) : ℕ → ℝ
  | 0 => η
  | k + 1 => series (physTrans η k) (physTrans η k)

/-- Effective transmission of the level-`k` repeater built from ideal boxes:
`eff 0 = g²χ² η`, `eff (k+1) = g²χ² (eff k · eff k)`. -/
def effTrans (g χ η : ℝ) : ℕ → ℝ
  | 0 => idealBox g χ η
  | k + 1 => idealBox g χ (series (effTrans g χ η k) (effTrans g χ η k))

end DiasRalphCVRepeater


