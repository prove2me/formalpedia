-- Prove2me | Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected
-- name    : CreativeOwnership_Groups_Protected
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:44.736275+00:00
-- url     : https://prove2.me/theorems/b65318bc-f966-5039-94ce-780761899b2c
-- title:
--   Group permissible and violation sets $p^{\mathcal A}_g$, $v^{\mathcal A}_g$ and richer collections (Definitions 8–9)
-- statement:
--   For a collection $\mathcal A$ of protected works, $p^{\mathcal A}_g(C)=g(C)\cap\bigcap_{A\in\mathcal A}g(C\setminus A)$ (printed without $g(C)\cap$, same for nonempty $\mathcal A$) and $v^{\mathcal A}_g(C)=g(C)\setminus p^{\mathcal A}_g(C)$ (Definition 8, p. 24); $\mathcal A$ is **richer** than $\mathcal B$ if each $B\in\mathcal B$ lies in some $A\in\mathcal A$ (Definition 9, p. 25).
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, pp. 24–25, Definitions 8–9

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

namespace CreativeOwnership

variable {E : Type*}

/-- Definition 8 (p. 24): for a collection `𝒜` of protected works (a family of corpora), the
permissible set. The paper prints `p^𝒜_g(C) := ⋂_{A ∈ 𝒜} g(C \ A)`; as for Definition 4 we use
`g(C) ∩ ⋂_{A ∈ 𝒜} g(C \ A)`, which agrees with the printed formula for every nonempty `𝒜` and gives
`g(C)` (not the whole space) when no work is protected. With `𝒜` the family of all singletons this
is `permissibleSet g C`. -/
def protectedPermissibleSet (g : Generator E) (𝒜 : Set (Set E)) (C : Set E) : Set E :=
  g C ∩ ⋂ A ∈ 𝒜, g (C \ A)

/-- Definition 8 (p. 24): the violation set `v^𝒜_g(C) := g(C) \ p^𝒜_g(C)`. -/
def protectedViolationSet (g : Generator E) (𝒜 : Set (Set E)) (C : Set E) : Set E :=
  g C \ protectedPermissibleSet g 𝒜 C

/-- Definition 9 (p. 25): `𝒜` is richer than `ℬ` if every `B ∈ ℬ` is contained in some `A ∈ 𝒜`. -/
def IsRicher (𝒜 ℬ : Set (Set E)) : Prop :=
  ∀ B ∈ ℬ, ∃ A ∈ 𝒜, B ⊆ A

end CreativeOwnership


