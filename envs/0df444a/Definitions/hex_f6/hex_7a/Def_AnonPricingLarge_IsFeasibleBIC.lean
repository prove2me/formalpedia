-- Prove2me | Definitions.hex_f6.hex_7a.Def_AnonPricingLarge_IsFeasibleBIC
-- name    : AnonPricingLarge_IsFeasibleBIC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:53:13.06071+00:00
-- url     : https://prove2.me/theorems/f67a49e2-0cd9-548b-9cd3-2259368e0768
-- title:
--   Feasible, interim IC and IR $k$-unit mechanism
-- statement:
--   A mechanism $M=(x,p)$ is a **feasible IC and IR $k$-unit mechanism** for the prior $F$ (Section 2) when
--   1. $x$ and $p$ are measurable;
--   2. $0\le x_i(v)\le 1$ and $\sum_i x_i(v)\le k$ for every profile $v$;
--   3. payments are integrable under the prior, also when agent $i$'s report is replaced by any value;
--   4. **(IC)** for every agent $i$ and all values $v_i,v_i'\ge0$: $\mathbb E_{v_{-i}}[v_ix_i(v_i,v_{-i})-p_i(v_i,v_{-i})]\ge\mathbb E_{v_{-i}}[v_ix_i(v_i',v_{-i})-p_i(v_i',v_{-i})]$;
--   5. **(IR)** for every agent $i$ and value $v_i\ge0$: $\mathbb E_{v_{-i}}[v_ix_i(v_i,v_{-i})-p_i(v_i,v_{-i})]\ge0$.
--
--   Values lie in $\mathbb R_+$ by the model, hence $v_i,v_i'\ge0$. Measurability and integrability are what make the paper's expectations exist.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2 (Mechanisms), p. 4

import Mathlib
import Definitions.hex_fc.hex_49.Def_AnonPricingLarge_Mechanism
import Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw
import Definitions.hex_9d.hex_6f.Def_AnonPricingLarge_interimUtility

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Feasible, incentive compatible and individually rational `k`-unit mechanism.** Jin and Li, *Anonymous
Pricing in Large Markets*, arXiv:2601.16488v1, Section 2 (Mechanisms), p. 4: "`x : ℝ^n → [0, 1]^n` such that
`Σ_i x_i(v) ≤ k` … A revelation mechanism `M` must satisfy the incentive compatibility (IC) and individual
rationality (IR) constraints: for any agent `i` and any value `v_i, v'_i`,
`E_{v_{-i}∼F_{-i}}[v_i·x_i(v_i, v_{-i}) − p_i(v_i, v_{-i})] ≥ E_{v_{-i}∼F_{-i}}[v_i·x_i(v'_i, v_{-i}) − p_i(v'_i, v_{-i})]` (IC),
`E_{v_{-i}∼F_{-i}}[v_i·x_i(v_i, v_{-i}) − p_i(v_i, v_{-i})] ≥ 0` (IR)."

`IsFeasibleBIC k F M` holds when
1. the allocation and payment rules are measurable;
2. every `x_i(v) ∈ [0, 1]` and `Σ_i x_i(v) ≤ k` for every profile `v`;
3. payments are integrable under the prior, also after agent `i`'s report is replaced by any `r`;
4. (IC) and (IR) hold in the interim sense for every agent `i` and all values `v_i, v'_i ≥ 0`.

**Formalization Note.** Fractional `x_i` is the winning probability (randomized allocation). Values range
over `ℝ_+` (Section 2), so IC and IR are imposed for `v_i, v'_i ≥ 0`. Measurability and integrability are
the conditions under which the paper's expectations exist; they exclude no mechanism whose revenue the paper
can write down. -/
def IsFeasibleBIC {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (M : Mechanism n) : Prop :=
  Measurable M.alloc ∧ Measurable M.pay ∧
  (∀ v i, 0 ≤ M.alloc v i ∧ M.alloc v i ≤ 1) ∧
  (∀ v, ∑ i, M.alloc v i ≤ (k : ℝ)) ∧
  (∀ i (r : ℝ), Integrable (fun v => M.pay (Function.update v i r) i) (profileLaw F)) ∧
  (∀ i, Integrable (fun v => M.pay v i) (profileLaw F)) ∧
  (∀ i (vi vi' : ℝ), 0 ≤ vi → 0 ≤ vi' →
      interimUtility F M i vi vi' ≤ interimUtility F M i vi vi) ∧
  (∀ i (vi : ℝ), 0 ≤ vi → 0 ≤ interimUtility F M i vi vi)

end AnonPricingLarge


