-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:21.115008+00:00
-- url     : https://prove2.me/submissions/5652d8fe-9ad4-40bc-bb56-b46280412165

import Mathlib
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The constant quasi-finite trace is the trace after the comparison of constant coefficients -/
theorem _root_.solution {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] (A : Ab.{1}) :
    (qfTraceConst c).app A =
      (higher c 0).map (constIso f A).inv ≫ (qfTrace c).app (const Y A) := by
  unfold qfTraceConst
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  exact congrArg ((higher c 0).map (constIso f A).inv ≫ ·)
    (Category.comp_id ((qfTrace c).app (const Y A)))

end WeilConjectures.PoincareDuality.TraceFK
end

end
