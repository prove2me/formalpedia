-- Prove2me | Definitions.hex_f7.hex_3a.Def_WeilConjectures_Etale_ExistsFormalSectionMapsDefs
-- name    : WeilConjectures_Etale_ExistsFormalSectionMapsDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:14.803893+00:00
-- url     : https://prove2.me/theorems/f73acf40-1c9b-5785-a7dc-9bba9bfdafb0
-- title:
--   Global sections of the level $m$ subscheme
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Given that $A[[t]]/(t^{m+1})\to\Gamma(U_m,\mathcal O)$ is bijective (hypothesis `hθ`), `levelSectionsEquiv U m hθ` is the resulting ring isomorphism $A[[t]]/(t^{m+1})\cong\Gamma(U_m,\mathcal O)$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the level $m$ subscheme -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- The ring isomorphism `A[[t]]/(t^(m+1)) ≃ Γ(U_m, ⊤)` given bijectivity of the restriction. -/
def levelSectionsEquiv (U : (Spec (.of (PowerSeries A))).Opens) (m : ℕ)
    (hθ : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop)) :
    powerQuotient A m ≃+* Γ(level U m, ⊤) :=
  RingEquiv.ofBijective _ hθ

end WeilConjectures.Etale


