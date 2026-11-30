-- Prove2me | Definitions.hex_10.hex_d6.Def_actuarial_ruPathSurplus
-- name    : actuarial_ruPathSurplus
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T13:51:07.714663+00:00
-- url     : https://prove2.me/theorems/10d674ea-b4c4-4f72-8298-c8b5560cbfc0
-- title:
--   Premium and claim surplus cash-flow recursion: ruPathSurplus
-- statement:
--   Discrete-time insurer surplus following collection of fixed premium and settlement of each period claim. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   U_n=u+nc-Σ X_k
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 433. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Palmowski, Ramsden and Papaioannou (2018), Parisian ruin for the dual risk process in discrete-time, https://link.springer.com/article/10.1007/s13385-018-0172-8. Parent topic: Actuarial surplus and ruin: first-passage event, claim timing, nonnegative deficit, retained loss and reinsurance comparison for finite portfolios. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_22.hex_b4.Def_actuarial_ruClaimTotal
import Definitions.hex_e9.hex_bd.Def_actuarial_ruPremiumTotal

namespace ActuarialValuation

noncomputable def ruPathSurplus (initial premium : ℝ) (claim : ℕ → ℝ) (n : ℕ) : ℝ := initial+ruPremiumTotal premium n-ruClaimTotal claim n

end ActuarialValuation


