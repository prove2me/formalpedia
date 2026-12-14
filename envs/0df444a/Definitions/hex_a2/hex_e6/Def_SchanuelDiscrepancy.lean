-- Prove2me | Definitions.hex_a2.hex_e6.Def_SchanuelDiscrepancy
-- name    : SchanuelDiscrepancy
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T17:08:28.868889+00:00
-- url     : https://prove2.me/theorems/a2e665ca-e110-51f6-8111-34cc28c81228
-- title:
--   The exponential discrepancy $w(z) = dz - d(e^z)/e^z$ in the Kähler differentials of $\mathbb{C}$ over $\mathbb{Q}$ (OpenAI's Schanuel challenge)
-- statement:
--   The definition of OpenAI's comparator challenge `lean/ComparatorChallenges/SchanuelDiscrepancies.lean` (openai/math, result family 382), copied unchanged except that `import Mathlib` is narrowed to the two Mathlib modules it uses, the `module` and `public section` wrappers are dropped, and the `@[expose]` attribute of the module system is omitted (the definition elaborates to the same term). The paper defines the object on p. 4: “To test this chain rule, consider the field differential
--   $$w(z) = dz - \frac{d(e^z)}{e^z} \in \Omega^1_{\mathbb{C}/\mathbb{Q}}.$$
--   Here $d$ is the universal derivation into the space of Kähler differentials.”
--
--   **The discrepancy.** `discrepancy z` is the element $D z - (e^z)^{-1} \cdot D(e^z)$ of the module of Kähler differentials $\Omega_{\mathbb{C}/\mathbb{Q}}$ (`Ω[ℂ⁄ℚ]`), where $D$ is the universal derivation $\mathbb{C} \to \Omega_{\mathbb{C}/\mathbb{Q}}$ of Mathlib (`KaehlerDifferential.D ℚ ℂ`) and $(e^z)^{-1}$ acts by the complex scalar multiplication on $\Omega_{\mathbb{C}/\mathbb{Q}}$. It is defined for every complex $z$.
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 4, §1.1 (the field differential $w(z)$ on the exponential graph); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SchanuelDiscrepancies.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Kaehler.Basic

namespace OAI.NumberTheory.Transcendence.Schanuel

open KaehlerDifferential

/-- The difference between the differential of `z` and the logarithmic differential of
`Complex.exp z`. -/
noncomputable def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z)

end OAI.NumberTheory.Transcendence.Schanuel


