-- Prove2me | Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible
-- name    : CreativeOwnership_Core_Permissible
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:33.403144+00:00
-- url     : https://prove2.me/theorems/7662a430-667a-501f-aa07-07317e7659a1
-- title:
--   $c$-permissible and $c$-violation sets, permissible set $p_g(C)$ and violation set $v_g(C)$ (Definitions 3–4)
-- statement:
--   $p_g(c,C)=g(C\setminus\{c\})$, $v_g(c,C)=g(C)\setminus p_g(c,C)$ (Definition 3, pp. 11–12). The **permissible set** is $p_g(C)=g(C)\cap\bigcap_{c\in C}g(C\setminus\{c\})$; the paper prints $\bigcap_{c\in C}g(C\setminus\{c\})$, which agrees for nonempty $C$ (boundary convention $p_g(\emptyset)=g(\emptyset)$, from the prose on p. 12 and the proof on p. 32). The **violation set** is $v_g(C)=\bigcup_{c\in C}v_g(c,C)$ as printed (Definition 4, p. 12).
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, pp. 11–12, Definitions 3–4

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

namespace CreativeOwnership

variable {E : Type*}

/-- Definition 3 (1) (pp. 11–12): the `c`-permissible set `p_g(c, C) := g(C \ {c})`. -/
def cPermissibleSet (g : Generator E) (c : E) (C : Set E) : Set E :=
  g (C \ {c})

/-- Definition 3 (2) (p. 12): the `c`-violation set `v_g(c, C) := g(C) \ p_g(c, C)`. -/
def cViolationSet (g : Generator E) (c : E) (C : Set E) : Set E :=
  g C \ cPermissibleSet g c C

/-- Definition 4 (p. 12): the permissible set. The paper prints `p_g(C) := ⋂_{c ∈ C} p_g(c, C)`;
we use `p_g(C) := g(C) ∩ ⋂_{c ∈ C} p_g(c, C)`, the paper's prose reading ("all creations that can
be generated under g from C, and that would still be generable were any specific existing creation
to be removed", p. 12) and the form used in the proof of Proposition 3 (p. 32). Both agree for
every nonempty corpus (each `g(C \ {c}) ⊆ g(C)`); for `C = ∅` this gives `g(∅)` instead of the
whole space. -/
def permissibleSet (g : Generator E) (C : Set E) : Set E :=
  g C ∩ ⋂ c ∈ C, cPermissibleSet g c C

/-- Definition 4 (p. 12): the violation set `v_g(C) := ⋃_{c ∈ C} v_g(c, C)`, exactly as printed.
(It equals `g(C) \ p_g(C)` for every corpus.) -/
def violationSet (g : Generator E) (C : Set E) : Set E :=
  ⋃ c ∈ C, cViolationSet g c C

end CreativeOwnership


