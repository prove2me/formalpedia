-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.component_generic_length_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:26.828499+00:00
-- url     : https://prove2.me/submissions/06446108-13fa-410c-b5f6-e10245ed4caa

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.component_generic_length_ne_top`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The local ring at the generic point of an irreducible component has finite length -/
theorem _root_.solution (X : Scheme.{0}) [IsLocallyNoetherian X]
    (i : irreducibleComponents X) :
    Module.length (X.presheaf.stalk i.property.1.genericPoint)
      (X.presheaf.stalk i.property.1.genericPoint) ≠ ⊤ := by
  let η : X := i.property.1.genericPoint
  have hη : IsGenericPoint η i.val := genericPoints.isGenericPoint_ofComponent i
  have hmax : IsMax η := by
    intro y hy
    have hηy : η ∈ closure ({y} : Set X) := specializes_iff_mem_closure.mp hy
    have hsub : i.val ⊆ closure ({y} : Set X) := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηy) isClosed_closure
    have heq : i.val = closure ({y} : Set X) :=
      i.property.eq_of_subset isIrreducible_singleton.closure hsub
    exact hη.specializes (heq ▸ subset_closure (Set.mem_singleton y))
  have hdim : ringKrullDim (X.presheaf.stalk η) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hmax]
    rfl
  have : Ring.KrullDimLE 0 (X.presheaf.stalk η) := Ring.krullDimLE_iff.mpr hdim.le
  have : IsArtinianRing (X.presheaf.stalk η) := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  exact Module.length_ne_top

end WeilConjectures.CurveTrace.Nonreduced
end

end
