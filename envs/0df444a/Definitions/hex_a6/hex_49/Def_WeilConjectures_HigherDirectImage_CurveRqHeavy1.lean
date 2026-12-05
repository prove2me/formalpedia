-- Prove2me | Definitions.hex_a6.hex_49.Def_WeilConjectures_HigherDirectImage_CurveRqHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveRqHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:39:00.381514+00:00
-- url     : https://prove2.me/theorems/a649b7e6-112c-5b27-85b3-e2f8c2d51d18
-- title:
--   Bijective specializations of $R^qf_*$
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. All specialization maps of $R^qf_*G$ are bijective if and only if `PhiSpBijective q G`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_91.hex_08.Thm_WeilConjectures_HigherDirectImage_Sp_bijective_sp_iff
import Definitions.hex_ab.hex_cf.Def_WeilConjectures_HigherDirectImage_CurveRq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijective specializations of $R^qf_*$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

theorem spBijective_higherDirectImage_iff (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    SpBijective ((higherDirectImage f q).obj G) ↔ PhiSpBijective f q G :=
  ⟨fun h Ω Ω' _ _ _ _ s t α ↦ (WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff α f q G).1 (h Ω Ω' s t α),
    fun h Ω Ω' _ _ _ _ s t α ↦ (WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff α f q G).2 (h Ω Ω' s t α)⟩

end WeilConjectures.HigherDirectImage.Sp


