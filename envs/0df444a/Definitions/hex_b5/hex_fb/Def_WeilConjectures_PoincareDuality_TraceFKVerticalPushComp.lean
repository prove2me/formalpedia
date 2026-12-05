-- Prove2me | Definitions.hex_b5.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKVerticalPushComp
-- name    : WeilConjectures_PoincareDuality_TraceFKVerticalPushComp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:41.193154+00:00
-- url     : https://prove2.me/theorems/b5fbf8a8-6dcd-59e1-b9d3-d05e8f22533a
-- title:
--   Pushforward along equal morphisms
-- statement:
--   `pushEq e H`: $a_*H\to b_*H$ for $a=b$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_da.hex_05.Def_WeilConjectures_CurveTrace_TraceCurveNestedBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along equal morphisms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PF" => smallEtalePushforward

/-- The identification `a_* H ⟶ b_* H` for `a = b`. -/
abbrev pushEq {A B : Scheme.{0}} {a b : A ⟶ B} (e : a = b)
    (H : SmallEtaleAbelianSheaf A) : (PF a).obj H ⟶ (PF b).obj H :=
  eqToHom (congrArg (fun q => (PF q).obj H) e)

end WeilConjectures.PoincareDuality.TraceFK


