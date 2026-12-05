-- Prove2me | Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs
-- name    : WeilConjectures_Etale_LevelSectionRestrictDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:09.388797+00:00
-- url     : https://prove2.me/theorems/e6239b1b-d21a-5937-a075-cb77207bb674
-- title:
--   The sections of a level $m$ trivialization
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. `levelSection U E r m e i` is the $i$-th section $U_m\to E$ of a level $m$ trivialization $e$: the $i$-th copy of $U_m$, followed by $e^{-1}$ and the projection $E\times_UU_m\to E$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The sections of a level $m$ trivialization -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- The `i`-th section `U_m → E` of a level-`m` trivialization. -/
def levelSection (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale) (r m : ℕ)
    (e : Trivialization U E r m) (i : Fin r) : level U m ⟶ E.left :=
  Sigma.ι (fun _ : Fin r ↦ level U m) i ≫ e.inv.left ≫
    pullback.fst E.hom (levelInclusion U m)

end WeilConjectures.Etale


