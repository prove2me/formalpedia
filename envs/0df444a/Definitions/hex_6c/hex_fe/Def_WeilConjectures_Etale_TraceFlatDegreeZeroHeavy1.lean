-- Prove2me | Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
-- name    : WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:33:54.013641+00:00
-- url     : https://prove2.me/theorems/6cfedbbd-bdc3-57ec-801f-f87bca4eaad6
-- title:
--   Transfer on cohomology of constant sheaves from trace data
-- statement:
--   For finite $f:X\to Y$ with trace data $T$, an abelian group $A$ and $m$, `transferH f T A m`: $H^m(X,\underline A)\to H^m(Y,\underline A)$ is the transfer induced by $T$ through $f_*f^{*}\underline A\to\underline A$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transfer on cohomology of constant sheaves from trace data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale.TraceFlat

/-- The transfer map on cohomology of constant sheaves induced by trace data. -/
def transferH {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (T : FiniteTrace f)
    (A : Ab.{1}) (m : ℕ) :
    SmallEtaleCohomology X (const X A) m →+ SmallEtaleCohomology Y (const Y A) m :=
  ((Ext.mk₀ (T.hom.app (const Y A))).postcomp _ (add_zero m)).comp
    ((HFiniteEquiv f ((smallEtalePullback f).obj (const Y A)) m).symm.toAddMonoidHom.comp
      (hIso (constIso f A).symm m).toAddMonoidHom)

end WeilConjectures.Etale.TraceFlat


