-- Prove2me | Definitions.hex_9d.hex_6f.Def_AnonPricingLarge_interimUtility
-- name    : AnonPricingLarge_interimUtility
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:39:25.081213+00:00
-- url     : https://prove2.me/theorems/9d6f3985-b46f-54f9-81c2-21c0b4c9bf24
-- title:
--   Interim utility $\mathbb E_{v_{-i}}[v_i x_i(v_i',v_{-i})-p_i(v_i',v_{-i})]$
-- statement:
--   The **interim utility** of agent $i$ with true value $v_i$ who reports $v_i'$ while the others report truthfully:
--   $$\mathbb E_{v_{-i}\sim F_{-i}}\big[v_i\cdot x_i(v_i',v_{-i})-p_i(v_i',v_{-i})\big],$$
--   the two sides of (IC) and (IR) in Section 2. It is computed as the integral over the whole product prior of the integrand evaluated at the profile with coordinate $i$ replaced by $v_i'$, which under a product measure is exactly the expectation over $v_{-i}$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 2 (Mechanisms), p. 4

import Mathlib
import Definitions.hex_fc.hex_49.Def_AnonPricingLarge_Mechanism
import Definitions.hex_15.hex_c3.Def_AnonPricingLarge_profileLaw

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Interim utility `E_{v_{-i}∼F_{-i}}[v_i·x_i(v'_i, v_{-i}) − p_i(v'_i, v_{-i})]`.** Jin and Li, *Anonymous
Pricing in Large Markets*, arXiv:2601.16488v1, Section 2, p. 4, the two sides of (IC) and (IR).

`interimUtility F M i vi vi'` is the expected utility of agent `i` with true value `vi` who reports `vi'`,
the other agents' values being drawn from the prior and reported truthfully.

**Formalization Note.** The expectation over `v_{-i} ∼ F_{-i}` is written as the integral over the whole
product prior of the integrand evaluated at `Function.update v i vi'`, which does not depend on `v_i`; under the
product measure this is exactly the expectation over the other coordinates. The Bochner integral is `0` for a
non-integrable integrand; `IsFeasibleBIC` requires the payments to be integrable, and the allocation is
measurable and bounded, so the integral is the genuine expectation wherever it is used. -/
noncomputable def interimUtility {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (M : Mechanism n)
    (i : Fin n) (vi vi' : ℝ) : ℝ :=
  ∫ v, (vi * M.alloc (Function.update v i vi') i - M.pay (Function.update v i vi') i) ∂(profileLaw F)

end AnonPricingLarge


