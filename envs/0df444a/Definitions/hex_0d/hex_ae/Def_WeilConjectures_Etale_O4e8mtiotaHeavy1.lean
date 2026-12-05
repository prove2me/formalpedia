-- Prove2me | Definitions.hex_0d.hex_ae.Def_WeilConjectures_Etale_O4e8mtiotaHeavy1
-- name    : WeilConjectures_Etale_O4e8mtiotaHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:16:41.12309+00:00
-- url     : https://prove2.me/theorems/0daebebd-535f-59e6-b002-635abe47b1ff
-- title:
--   The degree-zero trace of a finite $b$ and its image in $H^{2d}$
-- statement:
--   For a finite, flat, finitely presented $b:W'\to W$ and an abelian group $A$: `o4e8q b A` is the degree-zero trace $R^0(1,b)_!A_{W'}\to A_W$ of the finite model $(1_{W'},b)$; for an étale $\iota:W\to X$ and $d$, `o4e8Qι` is the induced map $H^{2d}(X,\iota_!R^0(1,b)_!A)\to H^{2d}(X,\iota_!A_W)$.\n\n**Formalization Note.** This bundle holds only these two maps; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_9e.hex_f2.Def_WeilConjectures_Etale_O4e8shEq
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree-zero trace of a finite $b$ and its image in $H^{2d}$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim


open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The degree-zero trace `R⁰(𝟙, b)_! A ⟶ A` of the finite model `(𝟙, b)`. -/
noncomputable def o4e8q {W W' : Scheme.{0}} (b : W' ⟶ W) [IsFinite b] [IsOpenImmersion (𝟙 W')]
    [Flat (𝟙 W' ≫ b)] [LocallyOfFinitePresentation (𝟙 W' ≫ b)] [IsFinite (openFiniteModel (𝟙 W') b).p]
    (A : Ab.{1}) : (RfShriek.higher (𝟙 W') b 0).obj (const W' A) ⟶ const W A :=
  (qfTraceConst (openFiniteModel (𝟙 W') b)).app A

set_option backward.isDefEq.respectTransparency.types false in

/-- The map `H^{2d}(X, ι_! R⁰(𝟙, b)_! A) ⟶ H^{2d}(X, ι_! A)` induced by `o4e8q`. -/
noncomputable def o4e8Qι (d : ℕ) {X W W' : Scheme.{0}} (ι : W ⟶ X) [Etale ι]
    (b : W' ⟶ W) [IsFinite b] [IsOpenImmersion (𝟙 W')] [Flat (𝟙 W' ≫ b)]
    [LocallyOfFinitePresentation (𝟙 W' ≫ b)] [IsFinite (openFiniteModel (𝟙 W') b).p] (A : Ab.{1}) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj (const W' A))) ⟶
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek ι).obj (const W A)) :=
  (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((shriek ι).map (o4e8q b A))

end WeilConjectures.Etale


