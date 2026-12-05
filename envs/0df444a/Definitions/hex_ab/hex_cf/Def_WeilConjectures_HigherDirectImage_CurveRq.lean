-- Prove2me | Definitions.hex_ab.hex_cf.Def_WeilConjectures_HigherDirectImage_CurveRq
-- name    : WeilConjectures_HigherDirectImage_CurveRq
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:24:50.151155+00:00
-- url     : https://prove2.me/theorems/abcf9ad1-d072-5138-a10b-c71d71204e7e
-- title:
--   Bijectivity of the specialization pullbacks
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. `PhiSpBijective q G`: `PhiSp α f q G` is bijective for every specialization $\alpha$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
import Definitions.hex_ec.hex_89.Def_WeilConjectures_HigherDirectImage_CurveR0
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_eb.hex_26.Def_WeilConjectures_HigherDirectImage_SpStalk
import Definitions.hex_91.hex_12.Def_WeilConjectures_P1Proper_JShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity of the specialization pullbacks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- All specialization pullbacks `PhiSp α f q G` are bijective. -/
def PhiSpBijective (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : Prop :=
  ∀ (Ω Ω' : Type u) [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (s : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω') ⟶ S)
    (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s), Function.Bijective (PhiSp α f q G)

end WeilConjectures.HigherDirectImage.Sp


