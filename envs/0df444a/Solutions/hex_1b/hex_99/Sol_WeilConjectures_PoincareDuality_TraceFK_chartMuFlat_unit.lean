-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:12.133535+00:00
-- url     : https://prove2.me/submissions/5d0c66d5-ad55-486d-bd16-9b1f1738e428

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The adjoint of the pullback of μ_n recovers it through the unit -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (adjG f).unit.app (mu Y n) ≫ (smallEtalePushforward f).map (flat f (betaMu f n)) =
      betaMu f n :=
  ((adjG f).homEquiv_unit _ _ (flat f (betaMu f n))).symm.trans
    (((adjG f).homEquiv _ _).apply_symm_apply _)

end WeilConjectures.PoincareDuality.TraceFK
end

end
