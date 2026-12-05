-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reduction_iso_reducedOpen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:12.652213+00:00
-- url     : https://prove2.me/submissions/7fd75424-6cf9-4967-a4d4-9ae7b860ac7c

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
import Theorems.hex_31.hex_b7.Thm_WeilConjectures_TraceFormula_Finiteness_le_ker_of_isReduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reduction_iso_reducedOpen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace WeilConjectures.CurveTrace.Nonreduced

open WeilConjectures.TraceFormula.Finiteness (isReduced_nilradical_subscheme le_ker_of_isReduced)

private theorem nilradical_le_ker {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsReduced Y] :
    Z.nilradical ≤ f.ker := by
  apply le_ker_of_isReduced
  rw [Scheme.support_nilradical]
  exact fun _ _ => trivial

/-- The reduction of an open subscheme is the open subscheme of the reduction -/
theorem _root_.solution {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    ∃ e : reduction X ≅ reducedOpen j,
      e.hom ≫ reducedSourceMap j = reductionInclusion X := by
  have : IsReduced (reduction X) := isReduced_nilradical_subscheme X
  have : IsReduced (reduction P) := isReduced_nilradical_subscheme P
  have : IsReduced (reducedOpen j) := isReduced_of_isOpenImmersion (reducedOpenMap j)
  let liftToReduced {Y Z : Scheme.{0}} (v : Y ⟶ Z) [IsReduced Y] : Y ⟶ reduction Z :=
    IsClosedImmersion.lift (reductionInclusion Z) v
      ((Scheme.IdealSheafData.ker_subschemeι _).symm ▸ nilradical_le_ker v)
  have lift_fac {Y Z : Scheme.{0}} (v : Y ⟶ Z) [IsReduced Y] :
      liftToReduced v ≫ reductionInclusion Z = v := IsClosedImmersion.lift_fac _ _ _
  let f : reduction X ⟶ reducedOpen j :=
    pullback.lift (reductionInclusion X) (liftToReduced (reductionInclusion X ≫ j))
      (lift_fac (reductionInclusion X ≫ j)).symm
  let g := liftToReduced (reducedSourceMap j)
  have hf : f ≫ reducedSourceMap j = reductionInclusion X := pullback.lift_fst _ _ _
  have hg : g ≫ reductionInclusion X = reducedSourceMap j := lift_fac _
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (cancel_mono (reductionInclusion X)).mp
    rw [Category.assoc, hg, hf, Category.id_comp]
  · apply (cancel_mono (reducedSourceMap j)).mp
    rw [Category.assoc, hf, hg, Category.id_comp]

end WeilConjectures.CurveTrace.Nonreduced
end

end
