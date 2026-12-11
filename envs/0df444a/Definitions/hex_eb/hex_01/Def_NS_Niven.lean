-- Prove2me | Definitions.hex_eb.hex_01.Def_NS_Niven
-- name    : NS_Niven
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:03:30.559014+00:00
-- url     : https://prove2.me/theorems/eb010b2c-6de8-5f52-a4d4-daeaecb99604
-- title:
--   Nielsen–Semita: Niven
-- statement:
--   The no-periodic-modes predicate on a holonomy angle ($q\alpha$ is never a multiple of $2\pi$ for $q\ge1$), the statement of Niven's theorem (rational cosine outside $\{0,\pm1/2,\pm1\}$ implies no periodic modes), and the scaled integer Chebyshev polynomials $P_n$ with $P_n(2\cos\alpha)=2\cos(n\alpha)$ used to prove it.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L1019-L1054

import Mathlib

namespace NielsenSemitaLogic
def NoPeriodicModes (α : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (n : ℤ), (q : ℝ) * α ≠ 2 * Real.pi * (n : ℝ)

def NivenHypothesis : Prop :=
  ∀ (α : ℝ), (∃ r : ℚ, Real.cos α = (r : ℝ)) →
    Real.cos α ∉ ({0, 1/2, -1/2, 1, -1} : Set ℝ) →
    NoPeriodicModes α

noncomputable def chebyP : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | (n + 2) => Polynomial.X * chebyP (n + 1) - chebyP n

end NielsenSemitaLogic


