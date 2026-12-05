-- Prove2me | Definitions.hex_a9.hex_d8.Def_WeilConjectures_Etale_DominatedExchange
-- name    : WeilConjectures_Etale_DominatedExchange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:50.760536+00:00
-- url     : https://prove2.me/theorems/a9d8e968-5719-54da-9032-4d4146e0ccba
-- title:
--   The exchange $k_!F\to a_*u_!F$ for a dominating model
-- statement:
--   For an open $u:X\to W$, $a:W\to Q$ and an open $k:X\to Q$ forming a cartesian square $(u,1_X,a,k)$, `dominatedExchange` is the sheaf map $k_!F\to a_*u_!F$: $k_!$ of $F\cong1_*1_!F$, followed by the open–finite exchange (`sq10Exchange`) and the transport along $1\circ u=u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The exchange $k_!F\to a_*u_!F$ for a dominating model -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Equal open immersions give equal extensions by zero. -/
theorem shriek_obj_congr {X Y : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (F : SmallEtaleAbelianSheaf X) : (shriek i).obj F = (shriek i').obj F := by
  subst h; rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- The map `k_! F ⟶ a_* u_! F` for a dominating model, built from the open–finite exchange. -/
def dominatedExchange {X W Q : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (F : SmallEtaleAbelianSheaf X) :
    (shriek k).obj F ⟶ (smallEtalePushforward a).obj ((shriek u).obj F) :=
  (shriek k).map ((shriekIdIso X).inv.app F ≫ (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj F) ≫
      (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj F)) ≫
    (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app F ≫
    (smallEtalePushforward a).map (eqToHom (shriek_obj_congr (Category.id_comp u) F))

end WeilConjectures.Etale


