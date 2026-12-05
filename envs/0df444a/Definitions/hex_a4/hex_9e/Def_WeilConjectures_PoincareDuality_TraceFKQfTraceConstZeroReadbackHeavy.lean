-- Prove2me | Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:58.282546+00:00
-- url     : https://prove2.me/theorems/a49ef02f-87b8-5c75-b03d-260b42648401
-- title:
--   The trace of an open finite model on constants
-- statement:
--   `openFiniteConstTrace j p A`: $p_*j_!A\to A$ for $j$ open, $p$ finite and $j\circ p$ flat of finite presentation.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of an open finite model on constants -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The trace `p_* j_! A ⟶ A` on constant sheaves for an open finite model. -/
def openFiniteConstTrace {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (A : Ab.{1}) :
    (shriek j ⋙ smallEtalePushforward p).obj (const U A) ⟶ const Y A :=
  (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫ (supportedTrace j p).app (const Y A)

end WeilConjectures.PoincareDuality.TraceFK


