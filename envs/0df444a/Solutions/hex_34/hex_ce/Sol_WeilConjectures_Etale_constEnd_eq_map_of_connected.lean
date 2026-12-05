-- Prove2me | solution 1 for WeilConjectures.Etale.constEnd_eq_map_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:25.065162+00:00
-- url     : https://prove2.me/submissions/2a82c3fa-8fdc-4e85-9b91-1812cad4df90

import Mathlib
import Theorems.hex_68.hex_17.Thm_WeilConjectures_PoincareDuality_TraceFK_connectedConstUnit_isIso
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.constEnd_eq_map_of_connected`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Endomorphisms of a constant sheaf on a connected scheme are constant -/
theorem _root_.solution (X : Scheme.{0}) [ConnectedSpace X] (A : Ab.{1})
    (α : const X A ⟶ const X A) :
    ∃ a : A ⟶ A, α = (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map a := by
  let adj := constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)
  have : IsIso (adj.unit.app A) :=
    WeilConjectures.PoincareDuality.TraceFK.connectedConstUnit_isIso X A
  refine ⟨adj.homEquiv A _ α ≫ inv (adj.unit.app A), ?_⟩
  apply (adj.homEquiv A _).injective
  have h : adj.homEquiv A (const X A) ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map
      (adj.homEquiv A _ α ≫ inv (adj.unit.app A))) =
      (adj.homEquiv A _ α ≫ inv (adj.unit.app A)) ≫ adj.unit.app A := by
    rw [Adjunction.homEquiv_unit]
    exact (adj.unit.naturality _).symm
  rw [h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end WeilConjectures.Etale
end

end
