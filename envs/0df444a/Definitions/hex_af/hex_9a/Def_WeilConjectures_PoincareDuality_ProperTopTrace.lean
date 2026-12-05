-- Prove2me | Definitions.hex_af.hex_9a.Def_WeilConjectures_PoincareDuality_ProperTopTrace
-- name    : WeilConjectures_PoincareDuality_ProperTopTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T12:11:52.875245+00:00
-- url     : https://prove2.me/theorems/af9a7250-33f1-5782-8644-76ee11238520
-- title:
--   Constant systems on a proper scheme
-- statement:
--   `LamSeq ℓ X`: the system of constant sheaves $\Lambda_\nu$; `properLevelIso`: for a proper scheme, compactly supported cohomology is cohomology.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant systems on a proper scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality


open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.Etale.TraceFlat

/-- The system of constant sheaves `Λ_ν` on `X`. -/
abbrev LamSeq (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) :=
  CurveTr.Lseq ℓ ⋙ Const X

/-- Compactly supported cohomology along the identity is cohomology. -/
def properLevelIso (X : Scheme.{0}) (m : ℕ) :
    shriek (𝟙 X) ⋙ shriek (𝟙 X) ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) m ≅ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) m :=
  Functor.isoWhiskerRight (shriekIdIso X) (shriek (𝟙 X) ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) m) ≪≫
    Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerRight (shriekIdIso X) (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) m) ≪≫ Functor.leftUnitor _

end WeilConjectures.PoincareDuality.TraceFK


