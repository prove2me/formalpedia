-- Prove2me | solution 1 for WeilConjectures.Homological.homology_injective_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:28:09.177942+00:00
-- url     : https://prove2.me/submissions/d5a9caba-a76a-48f4-9972-6d4c935d7568

import Mathlib
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
import Theorems.hex_95.hex_f7.Thm_WeilConjectures_Homological_isIso_homology_truncGEpi
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.homology_injective_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.homology_injective_concentrated from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "hIC" => WeilConjectures.PoincareDuality.TraceFK.homology_injective_concentrated

/-- Maps from a complex bounded by $e$ to an object in degree $e$ are determined by $H^e$ -/
theorem _root_.solution (e : ℤ) {K : DerivedCategory.Plus A} [K.IsLE e] {M : A}
    {f g : K ⟶ (DerivedCategory.Plus.singleFunctor A e).obj M}
    (h : (DerivedCategory.Plus.homologyFunctor A e).map f =
      (DerivedCategory.Plus.homologyFunctor A e).map g) : f = g := by
  let T := DerivedCategory.Plus.TStructure.t (C := A)
  let H := DerivedCategory.Plus.homologyFunctor A e
  have : ((DerivedCategory.Plus.singleFunctor A e).obj M).IsGE e :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor A e).obj M).IsGE e)
  have : ((DerivedCategory.Plus.singleFunctor A e).obj M).IsLE e :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor A e).obj M).IsLE e)
  have : ((T.truncGE e).obj K).IsLE e := inferInstanceAs (((T.truncGE e).obj K).IsLE e)
  have : ((T.truncGE e).obj K).IsGE e := inferInstanceAs (((T.truncGE e).obj K).IsGE e)
  have := WeilConjectures.Homological.isIso_homology_truncGEpi K e
  rw [← T.π_descTruncGE f e, ← T.π_descTruncGE g e]
  congr 1
  apply hIC e
  rw [← cancel_epi (H.map ((T.truncGEπ e).app K)), ← H.map_comp, ← H.map_comp, T.π_descTruncGE,
    T.π_descTruncGE]
  exact h

variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
