-- Prove2me | Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
-- name    : WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:31:14.434455+00:00
-- url     : https://prove2.me/theorems/99b20b71-5c0d-5852-81f3-58018be14bf6
-- title:
--   The trace on constant sheaves for a finite flat model
-- statement:
--   `qfTraceConst c`: the trace $f_*A\to A$ on constant sheaves for a finite flat model.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace on constant sheaves for a finite flat model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace on constant sheaves for a finite flat model. -/
def qfTraceConst {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] : Const X ⋙ higher c 0 ⟶ Const Y :=
  (Functor.isoWhiskerRight (smallEtalePullbackConstantIso f).symm (higher c 0)).hom ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (Const Y) (qfTrace c) ≫
    (Functor.rightUnitor _).hom

end WeilConjectures.PoincareDuality.TraceFK


