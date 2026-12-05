-- Prove2me | Definitions.hex_2e.hex_f7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineStalkRestriction
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineStalkRestriction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:02:37.884391+00:00
-- url     : https://prove2.me/theorems/2ef787e8-5516-5227-a550-cac190228b9c
-- title:
--   Stalks of R² of the projective line: setup
-- statement:
--   Preliminaries for the restriction to stalks of $R^2$ of the projective line.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_9c.Def_WeilConjectures_Etale_ProperBaseChangeOSh
import Definitions.hex_1e.hex_60.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of R² of the projective line: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.P1Proper
open WeilConjectures.P1Proper.Torsor0A5G

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

private theorem constZN_torsion (Z : Scheme.{0}) (m : ℕ) [NeZero m] :
    HenselPair.IsTorsionSheaf (constZN Z m) := by
  let C := constantSheaf (smallEtaleSiteTopology Z) Ab.{1}
  have hz : m • 𝟙 (ZN.{0} m) = 0 := by
    ext ⟨z⟩
    change m • z = (0 : ZMod m)
    simp [nsmul_eq_mul]
  refine LambdaInj.isTorsionSheaf_of_nsmul_id (Nat.pos_of_ne_zero (NeZero.ne m)) ?_
  change m • 𝟙 (C.obj (ZN.{0} m)) = 0
  rw [← C.map_id, ← Functor.map_nsmul, hz, Functor.map_zero]

end WeilConjectures.PoincareDuality.TraceFK


