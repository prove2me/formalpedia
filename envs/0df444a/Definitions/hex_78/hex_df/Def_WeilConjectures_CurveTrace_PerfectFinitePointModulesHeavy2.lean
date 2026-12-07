-- Prove2me | Definitions.hex_78.hex_df.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:00:37.604731+00:00
-- url     : https://prove2.me/theorems/78df53e4-1cce-5f8d-a552-b4caf56e89ff
-- title:
--   Sections on a finite scheme as a direct sum of stalks
-- statement:
--   `finitePointSectionsDirectSumEquiv`: $\Gamma(Z,T)\cong\bigoplus_tT_t$ over the finitely many $K$-points of $Z$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_62.hex_94.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy1
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections on a finite scheme as a direct sum of stalks -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped DirectSum
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] fibre_additive
variable (K : Type) [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (T : SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hT : n • 𝟙 T = 0)

/-- Global sections as the direct sum of the stalks at the points. -/
def finitePointSectionsDirectSumEquiv : finitePointSectionsModule T n hT ≃ₗ[ZMod n]
    (⨁ t : FibPt g (𝟙 (Spec (.of K))), finitePointFibreModule K g T n hT t) := by
  classical
  letI := fibPt_finite (f := g) (s := 𝟙 (Spec (.of K)))
  letI := Fintype.ofFinite (FibPt g (𝟙 (Spec (.of K))))
  exact (finitePointSectionsLinearEquiv K g T n hT).trans DFinsupp.linearEquivFunOnFintype.symm

end WeilConjectures.CurveTrace


