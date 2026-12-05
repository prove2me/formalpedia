-- Prove2me | Definitions.hex_cf.hex_af.Def_WeilConjectures_Etale_O4e8shEqHeavy1
-- name    : WeilConjectures_Etale_O4e8shEqHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:16:32.281161+00:00
-- url     : https://prove2.me/theorems/cfaf1db9-8020-5d43-9b1d-7e1f22118add
-- title:
--   The inverse finite pushforward map on $H^{2d}$
-- statement:
--   For a finite $f:X\to X$, a sheaf $G$ and $d$, `o4e8HF f G d` is the map $H^{2d}(X,G)\to H^{2d}(X,f_*G)$ inverse to the finite pushforward isomorphism (`HFiniteEquiv`).\n\n**Formalization Note.** This bundle holds only this map; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_9e.hex_f2.Def_WeilConjectures_Etale_O4e8shEq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The inverse finite pushforward map on $H^{2d}$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The map `H^{2d}(X, G) ⟶ H^{2d}(X, f_* G)`, inverse of the finite pushforward isomorphism. -/
noncomputable def o4e8HF {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] (G : SmallEtaleAbelianSheaf X)
    (d : ℕ) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj G ⟶
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((smallEtalePushforward f).obj G) :=
  AddCommGrpCat.ofHom (HFiniteEquiv f G (2 * d)).symm.toAddMonoidHom

end WeilConjectures.Etale


