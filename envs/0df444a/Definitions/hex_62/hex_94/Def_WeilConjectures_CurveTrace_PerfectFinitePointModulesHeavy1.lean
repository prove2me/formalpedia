-- Prove2me | Definitions.hex_62.hex_94.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:45.51021+00:00
-- url     : https://prove2.me/theorems/6294e56e-2a07-5cb9-bf16-582427437c4a
-- title:
--   Sections on a finite scheme over an algebraically closed field are the product of stalks
-- statement:
--   `finitePointSectionsLinearEquiv`: $\Gamma(Z,T)\cong\prod_tT_t$ over the $K$-points $t$ of $Z$, as $\mathbb Z/n$-modules. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_3d.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections on a finite scheme over an algebraically closed field are the product of stalks -/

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

/-- Global sections as the product of the stalks at the points. -/
def finitePointSectionsLinearEquiv : finitePointSectionsModule T n hT ≃ₗ[ZMod n]
    ((t : FibPt g (𝟙 (Spec (.of K)))) → finitePointFibreModule K g T n hT t) := by
  let e : finitePointSectionsModule T n hT ≃+
      ((t : FibPt g (𝟙 (Spec (.of K)))) → finitePointFibreModule K g T n hT t) :=
    finitePointGlobalSectionsEquiv K g T
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

end WeilConjectures.CurveTrace


