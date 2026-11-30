-- Prove2me | Definitions.hex_25.hex_f1.Def_KaplanskyZeroDivisorWitness
-- name    : KaplanskyZeroDivisorWitness
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T08:50:45.556167+00:00
-- url     : https://prove2.me/theorems/25f1b17b-2248-5c00-a51f-07336e31ad8a
-- title:
--   A torsion-free group G with zero divisors in F₂[G] (witnesses of OAIKaplansky.exists_torsionFree_zero_divisors)
-- statement:
--   Names for the objects whose existence the Proved statement `OAIKaplansky.exists_torsionFree_zero_divisors` asserts: a finitely presented group $G$ in which every element of finite order is the identity, and elements $\alpha, \beta$ of the group algebra $\mathbb{F}_2[G]$ (`MonoidAlgebra (ZMod 2) G`) with $\alpha \ne 0$, $\beta \ne 0$ and $\alpha\beta = 0$.
--
--   - `OAIKaplansky.Witness.G` is the group, with its group structure `instGroup`;
--   - `OAIKaplansky.Witness.α` and `OAIKaplansky.Witness.β` are the two factors.
--
--   Each is chosen with `Classical.choose` from that statement, so the bundle imports it, and the four properties above hold for these objects by `Classical.choose_spec`. The group is OpenAI's counterexample to Kaplansky's zero-divisor conjecture ("A Torsion-Free Group Algebra with Zero Divisors", September 23, 2026, openai/math result family 196). It is given by a finite presentation built from a randomly sampled graph, and the statement only asserts that a suitable sample exists, so the group is not described explicitly here.
-- source:
--   Witnesses of the prove2.me statement OAIKaplansky.exists_torsionFree_zero_divisors (a16f2c8c), proved from OpenAI, "A Torsion-Free Group Algebra with Zero Divisors" (2026-09-23), OpenAI Math Release, https://github.com/openai/math (result family 196)

import Theorems.hex_a1.hex_6f.Thm_OAIKaplansky_exists_torsionFree_zero_divisors

/-! A finitely presented torsion-free group `G` and nonzero `α β ∈ 𝔽₂[G]` with `α * β = 0`: the
witnesses of the proved statement `OAIKaplansky.exists_torsionFree_zero_divisors` (OpenAI's
counterexample to Kaplansky's zero-divisor conjecture), named by `Classical.choose`. -/

namespace OAIKaplansky.Witness

/-- The group of `OAIKaplansky.exists_torsionFree_zero_divisors`. -/
noncomputable def G : Type := Classical.choose exists_torsionFree_zero_divisors

/-- Its group structure. -/
noncomputable instance instGroup : Group G :=
  Classical.choose (Classical.choose_spec exists_torsionFree_zero_divisors)

/-- The first zero-divisor factor `α ∈ 𝔽₂[G]`. -/
noncomputable def α : MonoidAlgebra (ZMod 2) G :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_torsionFree_zero_divisors)).2.2

/-- The second zero-divisor factor `β ∈ 𝔽₂[G]`. -/
noncomputable def β : MonoidAlgebra (ZMod 2) G :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec exists_torsionFree_zero_divisors)).2.2)

end OAIKaplansky.Witness


