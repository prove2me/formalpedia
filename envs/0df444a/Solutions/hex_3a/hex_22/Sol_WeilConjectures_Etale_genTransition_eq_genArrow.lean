-- Prove2me | solution 1 for WeilConjectures.Etale.genTransition_eq_genArrow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:03.750756+00:00
-- url     : https://prove2.me/submissions/182074e2-6172-4354-a057-b0f820eca639

import Mathlib
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
import Theorems.hex_77.hex_4d.Thm_WeilConjectures_Etale_genArrow_eSec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genTransition_eq_genArrow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

universe u

/-- The transitions are generator maps -/
theorem _root_.solution {W V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b]
    (N : ℕ) :
    genTransition a b (zmodAb N) = genArrow (genTransitionSiteArrow a b) N := by
  refine hom_ext_eSec (α := genTransition a b (zmodAb N)) (β := genArrow (genTransitionSiteArrow a b) N) ?_
  rw [genArrow_eSec]
  exact genTransition_eSec a b N

end WeilConjectures.Etale
end

end
