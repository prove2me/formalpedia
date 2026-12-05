-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.component_opens_finite_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:43.645281+00:00
-- url     : https://prove2.me/submissions/9883ccfe-02cd-4640-aad4-66d071b65de0

import Mathlib
import Theorems.hex_cb.hex_81.Thm_WeilConjectures_Etale_CurveCd_isFinite_of_proper_dimZero
import Theorems.hex_7c.hex_5b.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_le_zero_of_range
import Theorems.hex_5b.hex_81.Thm_WeilConjectures_CurveTrace_Nonreduced_component_opens_disjoint_dense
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
# Solution of `WeilConjectures.CurveTrace.Nonreduced.component_opens_finite_boundary`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The complement of component opens in a proper curve is finite -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hDim : topologicalKrullDim P ≤ 1)
    (hDense : DenseRange j)
    (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ P), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
      Set.range i = (j '' (⋃ r, (U r : Set X)))ᶜ := by
  let V : X.Opens := ⟨⋃ r, (U r : Set X), isOpen_iUnion (fun r => (U r).isOpen)⟩
  let v := V.ι ≫ j
  have hvRange : Set.range v = j '' (⋃ r, (U r : Set X)) := by
    change Set.range (j ∘ V.ι) = _
    rw [Set.range_comp, Scheme.Opens.range_ι]
    rfl
  have hV : DenseRange V.ι := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (component_opens_disjoint_dense U hU hSub).2
  have hv : DenseRange v := hDense.comp hV j.continuous
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P := {}
  let C : TopologicalSpace.Closeds P :=
    ⟨(Set.range v)ᶜ, v.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range I.subschemeι.base = (Set.range v.base)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hC : topologicalKrullDim I.subscheme ≤ 0 :=
    WeilConjectures.Etale.CurveCd.topologicalKrullDim_le_zero_of_range
      I.subschemeι hDim v.isOpenEmbedding.isOpen_range hv hr
  refine ⟨I.subscheme, I.subschemeι, inferInstance,
    WeilConjectures.Etale.CurveCd.isFinite_of_proper_dimZero _ hC, ?_⟩
  rw [← hvRange]
  exact hr

end WeilConjectures.CurveTrace.Nonreduced
end

end
