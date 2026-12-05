-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_range_comp_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:55.088379+00:00
-- url     : https://prove2.me/submissions/d69b6480-8e2a-45e8-978c-2eb5ad537151

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_range_comp_reduction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace WeilConjectures.CurveTrace.Nonreduced

/-- The image of a normalized component is the closure of the component -/
theorem _root_.solution
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    (i : irreducibleComponents X) :
    Set.range (N.map i ≫ reductionInclusion P) = closure (j '' (i : Set X)) := by
  let a := N.map i ≫ reductionInclusion P
  have : IsFinite (N.map i) := N.finite i
  have : IsFinite a := inferInstanceAs (IsFinite (N.map i ≫ reductionInclusion P))
  have : IsIntegral (N.curve i) := N.integral i
  let x := genericPoint (N.curve i)
  have h : IsGenericPoint (a x) (closure (Set.range a)) := by
    simpa only [Set.image_univ] using (genericPoint_spec (N.curve i)).image a.continuous
  have hx : a x = j i.property.1.genericPoint := N.generic_image i
  have hj := (genericPoints.isGenericPoint_ofComponent i).image j.continuous
  rw [a.isClosedMap.isClosed_range.closure_eq, hx] at h
  exact h.def.symm.trans hj.def

end WeilConjectures.CurveTrace.Nonreduced
end

end
