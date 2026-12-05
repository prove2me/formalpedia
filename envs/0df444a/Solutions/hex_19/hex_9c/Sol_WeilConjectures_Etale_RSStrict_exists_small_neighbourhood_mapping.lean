-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.exists_small_neighbourhood_mapping
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:40.971046+00:00
-- url     : https://prove2.me/submissions/612b017c-4cad-414d-98b3-a2098522cee9

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.exists_small_neighbourhood_mapping`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.Etale.RSStrict

/-- The small cofinal system of affine neighbourhoods is cofinal -/
theorem _root_.solution {K : Type} [Field K] [IsSepClosed K]
    {X : Scheme.{0}} (a : Spec (.of K) ⟶ X) (N : Nbhd a) :
    ∃ i : I₀ a, Nonempty ((J₀ a).obj i ⟶ N) := by
  obtain ⟨g⟩ : Nonempty (CostructuredArrow (J₀ a) N) := IsConnected.is_nonempty
  exact ⟨g.left, ⟨g.hom⟩⟩

end WeilConjectures.Etale.RSStrict
end

end
