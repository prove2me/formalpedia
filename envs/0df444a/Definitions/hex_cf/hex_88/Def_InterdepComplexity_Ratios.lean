-- Prove2me | Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
-- name    : InterdepComplexity_Ratios
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:05:11.406513+00:00
-- url     : https://prove2.me/theorems/cf887e6c-09e1-58e6-85da-896dfead975e
-- title:
--   Approximation ratios $R_V$, $R_C$, $R$ and optimal ratios $R^*_V$, $R^*_C$, $R^*_D$
-- statement:
--   For ratios $\rho$ and an allocation rule $x$ (p. 7):
--   - $R_V(\rho,x)=\max_s 1/\langle x(s),\rho(s)\rangle$, $R_C(\rho,x)=\max_s\langle x(s),1/\rho(s)\rangle$, and $R(\rho,x)=R_V(\rho,x)$ for deterministic $x$ (Lemma 2.4).
--   - $R^*_V(\rho,\sigma)=\min_{x\in T(\sigma)}R_V(\rho,x)$, $R^*_C(\rho,\sigma)=\min_{x\in T(\sigma)}R_C(\rho,x)$, $R^*_D(\rho,\sigma)=\min_{x\in TD(\sigma)}R(\rho,x)$.
--
--   **Formalization Note** The printed displays write $\max_x$; the paper calls these the smallest (optimal) ratios (p. 2) and Table 2 defines the problems as minimizing them, so they are minima (correction). They are defined as infima; for $n\ge1$ the sets are nonempty ($TD(\sigma)$ contains the rule always selecting agent 0), ratios are nonnegative, $TD(\sigma)$ is finite and $T(\sigma)$ compact with continuous ratios, so the infimum is attained. The maximum over profiles is `⨆ s` (a maximum for $k\ge1$).
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 2.2, (R_V), (R_C), (R*_V), (R*_C), (R*_D), p. 7

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-!
# Approximation ratios and optimal approximation ratios

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 2.2 (p. 7, PDF 8): (R_V), (R_C), Lemma 2.4's `R(ρ, x)`, and (R*_V), (R*_C), (R*_D).

**Formalization Note.**
* `ratioV ρ x = max_s 1/⟨x(s), ρ(s)⟩` and `ratioC ρ x = max_s ⟨x(s), 1/ρ(s)⟩`; the maximum over
  the finite type of profiles is `⨆ s`, which is the maximum when `k ≥ 1` (there is at least one
  profile; for `k = 0` and `n ≥ 1` there is none and the value is `0`).
* `ratioD ρ x` is the paper's `R(ρ, x)` of a deterministic rule; by Lemma 2.4 it equals both
  `R_V` and `R_C` for deterministic `x`, and it is defined as `R_V`.
* **Correction (min, not max).** The displays (R*_V), (R*_C), (R*_D) on p. 7 print
  `max_{x ∈ T(σ)}`; the paper calls these the *smallest (i.e., optimal)* ratios (p. 2) and Table 2
  (p. 8) defines Val/Cst/Det as *minimizing* them, so the optimal ratios are minima. They are
  defined here as the infimum of the ratio over `T(σ)` (resp. `TD(σ)`). For `n ≥ 1` both sets are
  nonempty (a rule always selecting agent `0` is in `TD(σ)`), the ratios are `≥ 0`, `TD(σ)` is
  finite and `T(σ)` is a compact polytope on which `R_V`, `R_C` are continuous (`ρ > 0`), so the
  infimum is attained: it is the minimum the paper means.
-/

/-- (R_V), p. 7: `R_V(ρ, x) = max_{s ∈ [k]^n} 1/⟨x(s), ρ(s)⟩`. -/
noncomputable def ratioV {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (x : AllocRule n k) : ℝ :=
  ⨆ s, 1 / ∑ i, x i s * ρ i s

/-- (R_C), p. 7: `R_C(ρ, x) = max_{s ∈ [k]^n} ⟨x(s), 1/ρ(s)⟩`. -/
noncomputable def ratioC {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (x : AllocRule n k) : ℝ :=
  ⨆ s, ∑ i, x i s / ρ i s

/-- Lemma 2.4, p. 7: the ratio `R(ρ, x)` of a deterministic allocation rule (`= R_V = R_C`). -/
noncomputable def ratioD {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (x : AllocRule n k) : ℝ :=
  ratioV ρ x

/-- (R*_V), p. 7 (corrected to a minimum): `R*_V(ρ, σ) = min_{x ∈ T(σ)} R_V(ρ, x)`. -/
noncomputable def optV {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) : ℝ :=
  sInf (ratioV ρ '' truthfulPolytope σ)

/-- (R*_C), p. 7 (corrected to a minimum): `R*_C(ρ, σ) = min_{x ∈ T(σ)} R_C(ρ, x)`. -/
noncomputable def optC {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) : ℝ :=
  sInf (ratioC ρ '' truthfulPolytope σ)

/-- (R*_D), p. 7 (corrected to a minimum): `R*_D(ρ, σ) = min_{x ∈ TD(σ)} R(ρ, x)`. -/
noncomputable def optD {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) : ℝ :=
  sInf (ratioD ρ '' detTruthful σ)

end InterdepComplexity


