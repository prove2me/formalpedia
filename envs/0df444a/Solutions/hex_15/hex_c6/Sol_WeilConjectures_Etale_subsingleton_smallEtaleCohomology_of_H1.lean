-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_smallEtaleCohomology_of_H1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:21.166772+00:00
-- url     : https://prove2.me/submissions/316552d1-b13b-4634-8b31-8a30111a10c7

import Mathlib
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_smallEtaleCohomology_of_H1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

/-- Vanishing of $H^1$ as Ext gives vanishing of étale $H^1$ -/
theorem _root_.solution (X : Scheme.{0}) (M : Ab.{1})
    (h : Subsingleton (WeilConjectures.P1Proper.Torsor0A5G.H1 X M)) :
    Subsingleton (SmallEtaleCohomology X (WeilConjectures.Etale.const X M) 1) := by
  exact WeilConjectures.Etale.subsingleton_H_of_ext (smallEtaleSiteTopology X)
    (WeilConjectures.Etale.termIsTerminal X) _ 1 h

end WeilConjectures.Etale
end

end
