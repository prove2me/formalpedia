-- Prove2me | Definitions.hex_e7.hex_4a.Def_WeilConjectures_HigherDirectImage_CurveRqHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveRqHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:44:26.880122+00:00
-- url     : https://prove2.me/theorems/e74ab7bb-ae35-5f0e-8d43-344cda7c273a
-- title:
--   Higher direct images with bijective specializations are finite locally constant
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. On a locally noetherian base, if the stalks of $R^qf_*G$ are finite and `PhiSpBijective q G` holds, then $R^qf_*G$ is finite locally constant; the corresponding statement for all $q$ and constant coefficients.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_49.Def_WeilConjectures_HigherDirectImage_CurveRqHeavy1
import Definitions.hex_c1.hex_23.Def_WeilConjectures_HigherDirectImage_SpLccHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images with bijective specializations are finite locally constant -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

theorem isFiniteLocallyConstant_higherDirectImage_of_phiSp [IsLocallyNoetherian S] (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) (hfin : FiniteStalks ((higherDirectImage f q).obj G))
    (hφ : PhiSpBijective f q G) : IsFiniteLocallyConstant ((higherDirectImage f q).obj G) :=
  isFiniteLocallyConstant_of_sp hfin ((spBijective_higherDirectImage_iff f q G).2 hφ)

theorem rqLcc_const_of_phiSp [IsLocallyNoetherian S] [GeometricallyConnected f]
    [UniversallyOpen f] (A : Ab.{u + 1}) [Finite (ToType A)]
    (hfin : ∀ q, 1 ≤ q → FiniteStalks ((higherDirectImage f q).obj (const Y A)))
    (hφ : ∀ q, 1 ≤ q → PhiSpBijective f q (const Y A)) :
    P1Proper.JShriek.RqLcc f (const Y A)
  | 0 => Curve.isFiniteLocallyConstant_higherDirectImage_zero f A
  | q + 1 => isFiniteLocallyConstant_higherDirectImage_of_phiSp f (q + 1) _
      (hfin (q + 1) (Nat.le_add_left 1 q)) (hφ (q + 1) (Nat.le_add_left 1 q))

end WeilConjectures.HigherDirectImage.Sp


