-- Prove2me | Definitions.hex_8c.hex_fd.Def_WeilConjectures_P1Proper_ElemFibTorsionHeavy
-- name    : WeilConjectures_P1Proper_ElemFibTorsionHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:43.867773+00:00
-- url     : https://prove2.me/theorems/8cfd18f1-5b28-5af9-886e-623f6774ae29
-- title:
--   Cohomology of a finite pushforward
-- statement:
--   `HFiniteExtEquiv`: for $f:Y\to X$ finite, $H^n(X,f_*G)\cong H^n(Y,G)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 54.2 (tag 03QC), Leray spectral sequence, p. 82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of a finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Ext

variable {X Y : Scheme.{u}}

/-- `Hⁿ(X, f_* G) ≃ Hⁿ(Y, G)` for `f` finite. -/
def HFiniteExtEquiv (f : Y ⟶ X) [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) ((smallEtalePushforward f).obj G) n ≃+
      Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) G n :=
  (extTopEquiv _ n).trans ((HFiniteEquiv f G n).trans (extTopEquiv G n).symm)

end Ext

end WeilConjectures.P1Proper.ElemFib


