-- Prove2me | Definitions.hex_0e.hex_e2.Def_WeilConjectures_Etale_SubsingletonTargetOfMilnorDefsHeavy
-- name    : WeilConjectures_Etale_SubsingletonTargetOfMilnorDefsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:29.909093+00:00
-- url     : https://prove2.me/theorems/0ee2674a-e0bd-5491-8295-ec5019e02ad3
-- title:
--   The Milnor fibre as a fibre product
-- statement:
--   For $t:\operatorname{Spec}K\to\operatorname{Spec}A$, $f:X\to\operatorname{Spec}A$ and a geometric point $a:\operatorname{Spec}\Omega\to X$, the Milnor fibre ring (Lean `milnorRing t f a`) is the colimit of $\Gamma(N,\mathcal O)\otimes_AK$ over the étale neighbourhoods $N$ of $a$, i.e. $\mathcal O^{sh}_{X,a}\otimes_AK$; `DiesLocally t f a Λ v` says that for every étale neighbourhood $N\to X$ of $a$, every class in $H^v(N\times_AK,\Lambda)$ vanishes on $N'\times_AK$ for some étale neighbourhood $N'\to N$ of $a$. `milnorPullbackIso t f a` is the isomorphism $\operatorname{Spec}\mathcal O^{sh}_{X,a}\times_{\operatorname{Spec}A}\operatorname{Spec}K\cong\operatorname{Spec}(\texttt{milnorRing}\,t\,f\,a)$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.Etale.specMap_baseA`, `WeilConjectures.Etale.specMap_baseK` and `WeilConjectures.PoincareDuality.AcycLocal.milnor_isPushout` (imported as statements).
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity (passage from I 7.7 to the main theorem), pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Theorems.hex_d0.hex_c7.Thm_WeilConjectures_Etale_specMap_baseA
import Theorems.hex_58.hex_ed.Thm_WeilConjectures_Etale_specMap_baseK
import Theorems.hex_25.hex_c0.Thm_WeilConjectures_PoincareDuality_AcycLocal_milnor_isPushout

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Milnor fibre as a fibre product -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

/-- The isomorphism from the fibre product `Spec O^sh_{X,a} ×_A Spec K` to `Spec (milnorRing t f a)`. -/
def milnorPullbackIso : pullback (ShStalk.tc a ≫ f) t ≅ Spec (milnorRing t f a) :=
  (pullback.congrHom (WeilConjectures.Etale.specMap_baseA f a).symm (WeilConjectures.Etale.specMap_baseK t).symm) ≪≫
    (isPullback_SpecMap_of_isPushout _ _ _ _ (WeilConjectures.PoincareDuality.AcycLocal.milnor_isPushout t f a)).isoPullback.symm

end WeilConjectures.Etale


