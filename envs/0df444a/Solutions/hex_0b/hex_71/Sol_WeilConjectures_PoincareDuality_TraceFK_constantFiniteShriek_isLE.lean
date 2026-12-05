-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:56.383888+00:00
-- url     : https://prove2.me/submissions/bb535924-fdcb-47bb-aa0c-44b979f4e1ef

import Mathlib
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekFiniteLerayTruncationZero WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isLE WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isGE WeilConjectures.PoincareDuality.TraceFK.finiteLerayInput_isLE WeilConjectures.PoincareDuality.TraceFK.finiteLerayInput_isGE

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Constant finite pushforwards are bounded above -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] :
    ∀ ν : ℕ, ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r).obj ν).IsLE 0 :=
  fun ν => finiteShriek_isLE i r ((CurveTr.Dsh ℓ U).obj ν)

end WeilConjectures.PoincareDuality.TraceFK
end

end
