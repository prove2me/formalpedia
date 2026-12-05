-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.flat_comp_of_reduced_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:40.340442+00:00
-- url     : https://prove2.me/submissions/d44802d7-d703-4517-a596-0bea9f8496dc

import Mathlib
import Theorems.hex_59.hex_58.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDominantCurve_flat
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.flat_comp_of_reduced_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The reduction of a flat quasi-finite curve over a smooth curve is flat over it -/
theorem _root_.solution {k : Type} [Field k] {V U Y : Scheme.{0}} (i : V ⟶ U)
    [IsClosedImmersion i] [IsReduced V] (hi : Function.Surjective i) [IrreducibleSpace U]
    (u : U ⟶ Y) [Flat u] (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] [IrreducibleSpace Y] :
    Flat (i ≫ u) := by
  have : IsReduced Y := AlgebraicGeometry.isReduced_of_smooth_of_field cY
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have hH : IsHomeomorph i :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, hi⟩
  have : Nonempty V := ⟨(hi (Classical.arbitrary U)).choose⟩
  have : IrreducibleSpace V := hH.isOpenEmbedding.irreducibleSpace
  have : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced V
  have : IsDominant (i ≫ u) := by
    obtain ⟨x1, -, hx1⟩ := Flat.generalizingMap u (genericPoint_specializes (u (genericPoint U)))
    obtain ⟨v1, hv1⟩ := hi x1
    have hmem : genericPoint Y ∈ Set.range (i ≫ u) := ⟨v1, by rw [Scheme.Hom.comp_apply, hv1, hx1]⟩
    refine ⟨fun y ↦ ?_⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp (genericPoint_specializes y))
  exact WeilConjectures.PoincareDuality.TraceFK.chartDominantCurve_flat (i ≫ u) cY

end WeilConjectures.CurveTrace.Nonreduced
end

end
