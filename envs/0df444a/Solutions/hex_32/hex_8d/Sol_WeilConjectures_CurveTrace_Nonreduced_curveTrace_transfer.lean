-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.curveTrace_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:27.678702+00:00
-- url     : https://prove2.me/submissions/aed759a1-7308-49e3-b543-c7eb795f005f

import Mathlib
import Theorems.hex_90.hex_92.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_chartCurve_finiteModelRefinement
import Theorems.hex_7e.hex_a4.Thm_WeilConjectures_PoincareDuality_exists_smooth_compactification
import Theorems.hex_9a.hex_76.Thm_WeilConjectures_CurveTrace_Nonreduced_compactTransfer_open_extension
import Theorems.hex_ae.hex_dd.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_smooth_component_opens
import Theorems.hex_13.hex_b9.Thm_WeilConjectures_CurveTrace_Nonreduced_flat_comp_of_reduced_closed
import Theorems.hex_ea.hex_35.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_multiplicity
import Theorems.hex_6b.hex_ef.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_scalar_component_sum_bijective
import Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph
import Theorems.hex_8c.hex_d1.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_open_extension_refinement
import Theorems.hex_6a.hex_dd.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_transfer_component_refinement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.curveTrace_transfer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem q7_kappa_iso {X Y Q P : Scheme.{0}} (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY]
    (j : X ⟶ Q) (p : Q ⟶ P) (h : j ≫ p = u ≫ jY) (n : ℕ) [IsIso (muRestriction u n)] :
    IsIso (transferCoeff u jY j p h n) := by
  unfold transferCoeff
  infer_instance

private theorem q7_isReduced_reduction (X : Scheme.{0}) :
    AlgebraicGeometry.IsReduced (reduction X) := by
  have : ∀ U : X.affineOpens,
      AlgebraicGeometry.IsReduced (X.nilradical.subschemeCover.openCover.X U) := fun U => by
    have : _root_.IsReduced (Γ(X, U) ⧸ X.nilradical.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        change (Ideal.radical _).IsRadical
        exact Ideal.radical_isRadical _)
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U) ⧸ X.nilradical.ideal U))))
  exact IsReduced.of_openCover _ X.nilradical.subschemeCover.openCover

private theorem q7_component {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (DX : Construction j (p ≫ pY) n hn) (DY : Construction jY pY n hn)
    (i : irreducibleComponents X) (U : X.Opens) (hU : (U : Set X).Nonempty) (hSub : (U : Set X) ⊆ (i : Set X))
    [IrreducibleSpace U.toScheme] [IrreducibleSpace (reducedOpen (U.ι ≫ j))]
    [SmoothOfRelativeDimension 1 (reducedOpenMap (U.ι ≫ j) ≫ reductionInclusion Q ≫ p ≫ pY)]
    [IsIso (muRestriction U.ι n)] [IsIso (transferCoeff u jY j p h n)] (w : HcTwo (U.ι ≫ j) n) :
    trace DY (compactTransfer j p ((shriek jY).obj (mu Y n))
        ((compactH j 2).map (inv (transferCoeff u jY j p h n)) (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w))) =
      trace DX (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) := by
  let jU := U.ι ≫ j

  have : IsReduced P := AlgebraicGeometry.isReduced_of_smooth_of_field pY
  have : IrreducibleSpace P := by
    rw [irreducibleSpace_def]
    have h1 := (IrreducibleSpace.isIrreducible_univ Y).image jY jY.continuous.continuousOn
    rw [Set.image_univ] at h1
    simpa [hYdense.closure_range] using h1.closure
  have : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian pY

  have hU' : (U.ι ≫ j) ≫ p = (U.ι ≫ u) ≫ jY := by simp only [Category.assoc, h]
  have : IsIso (muRestriction (U.ι ≫ u) n) := muRestriction_isIso (U.ι ≫ u) (jY ≫ pY) n hn
  have : IsIso (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU' n) := q7_kappa_iso (U.ι ≫ u) jY (U.ι ≫ j) p hU' n
  have : IsIso (muRestriction (U.ι ≫ j) n) := muRestriction_isIso (U.ι ≫ j) (p ≫ pY) n hn
  have : Flat ((U.ι ≫ j) ≫ p) := by rw [Category.assoc]; infer_instance
  have : LocallyOfFinitePresentation ((U.ι ≫ j) ≫ p) := by rw [Category.assoc]; infer_instance

  refine (congrArg (trace DY) (compactTransfer_open_extension u jY j p h U hU' pY n hn w)).trans ?_

  have : IsReduced (reduction Q) := q7_isReduced_reduction Q
  have : IsReduced (reducedOpen jU) := isReduced_of_isOpenImmersion (reducedOpenMap jU)
  have : IsIntegral (reducedOpen jU) := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian (reduction Q) :=
    LocallyOfFiniteType.isLocallyNoetherian (reductionInclusion Q ≫ p ≫ pY)
  have : CompactSpace (reduction Q) := QuasiCompact.compactSpace_of_compactSpace (reductionInclusion Q ≫ p ≫ pY)
  have : IsNoetherian (reduction Q) := ⟨⟩
  have hRc : CompactSpace (reducedOpen jU) := by
    have hc := TopologicalSpace.NoetherianSpace.isCompact (Set.range (reducedOpenMap jU))
    rw [← Set.image_univ, ← (reducedOpenMap jU).isOpenEmbedding.isEmbedding.isCompact_iff] at hc
    exact isCompact_univ_iff.mp hc
  have : QuasiCompact (reducedOpenMap jU ≫ reductionInclusion Q ≫ p ≫ pY) :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr hRc

  have hsurj : Function.Surjective (reducedSourceMap jU) := by
    rw [← Set.range_eq_univ]
    change Set.range (pullback.fst jU (reductionInclusion Q)) = Set.univ
    rw [Scheme.Pullback.range_fst, (reductionInclusion_isHomeomorph Q).surjective.range_eq,
      Set.preimage_univ]
  have : IsClosedImmersion (reducedSourceMap jU) := by
    change IsClosedImmersion (pullback.fst jU (reductionInclusion Q))
    infer_instance
  have hRsq : reducedOpenMap jU ≫ reductionInclusion Q ≫ p = (reducedSourceMap jU ≫ U.ι ≫ u) ≫ jY := by
    rw [← Category.assoc, ← pullback.condition]
    simp only [jU, Category.assoc, h]
  have hfl : Flat (reducedSourceMap jU ≫ U.ι ≫ u) :=
    flat_comp_of_reduced_closed (reducedSourceMap jU) hsurj (U.ι ≫ u) (jY ≫ pY)
  have : Flat (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) := by rw [hRsq]; infer_instance
  have : LocallyOfFinitePresentation (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsDominant (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) := by
    obtain ⟨x1, -, hx1⟩ := Flat.generalizingMap (reducedOpenMap jU ≫ reductionInclusion Q ≫ p)
      (genericPoint_specializes ((reducedOpenMap jU ≫ reductionInclusion Q ≫ p) (genericPoint (reducedOpen jU))))
    have hmem : genericPoint P ∈ Set.range (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) := ⟨x1, hx1⟩
    refine ⟨fun y ↦ ?_⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp (genericPoint_specializes y))

  obtain ⟨Ub, cX, hcP, hcS, hcI, jUb, hjUb, hfac, -⟩ :=
    WeilConjectures.PoincareDuality.exists_smooth_compactification
      (reducedOpenMap jU ≫ reductionInclusion Q ≫ p ≫ pY)
  have hfac' : reducedOpenMap jU ≫ (reductionInclusion Q ≫ p) ≫ pY = jUb ≫ cX := by
    rw [hfac]
    simp only [Category.assoc]
  obtain ⟨r, hr, hrc, hrF, hrpF, hrpFl, hrpL, hrpD⟩ :=
    WeilConjectures.PoincareDuality.TraceFK.exists_chartCurve_finiteModelRefinement cX pY jUb (reducedOpenMap jU)
      (reductionInclusion Q ≫ p) hfac'
  have hrc' : r ≫ reductionInclusion Q ≫ p ≫ pY = cX := by
    rw [← hrc]
    simp only [Category.assoc]

  obtain ⟨-, -, hmult⟩ := q2_component_open_multiplicity i U hU hSub

  have htU := trace_transfer_component_refinement (U.ι ≫ u) jY pY hYdense (U.ι ≫ j) p hU'
    (genericMultiplicity X i) hmult jUb hr cX hrc n hn DY
    ((compactH (U.ι ≫ j) 2).map (inv (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU' n)) w)
  have hdU := trace_open_extension_refinement j (p ≫ pY) n hn DX i U hU hSub jUb hr cX hrc' w
  have hκw : (compactH (U.ι ≫ j) 2).map (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU' n)
      ((compactH (U.ι ≫ j) 2).map (inv (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU' n)) w) = w := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply]
  refine htU.trans ?_
  rw [hκw, hdU, nsmul_eq_mul]

/-- Lemma 1.1.5 for a smooth irreducible target: $\mathrm{Tr}_Y\circ\mathrm{Tr}_u=\mathrm{Tr}_X$ -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY)
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (hXdense : DenseRange j)
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j ≫ p ≫ pY)] [LocallyOfFinitePresentation (j ≫ p ≫ pY)] [QuasiCompact (j ≫ p ≫ pY)]
    [IsSeparated (j ≫ p ≫ pY)] (hCurve : (j ≫ p ≫ pY).HasRelativeDimension 1)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (DX : Construction j (p ≫ pY) n hn) (DY : Construction jY pY n hn)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    trace DY (compactTransfer j p ((shriek jY).obj (mu Y n)) z) =
      trace DX ((compactH j 2).map (transferCoeff u jY j p h n) z) := by
  let : Fintype (irreducibleComponents X) := DX.componentsFinite
  obtain ⟨hDim, U, hUne, hUsub, hUirr, hRirr, hRsm⟩ :=
    exists_smooth_component_opens j (p ≫ pY) hXdense hCurve
  have hMu : ∀ i, IsIso (muRestriction (U i).ι n) := fun i => muRestriction_isIso (U i).ι (j ≫ p ≫ pY) n hn
  have hbij := q2_scalar_component_sum_bijective j (p ≫ pY) hDim hXdense U hUne hUsub n hn
  have : IsIso (muRestriction u n) := muRestriction_isIso u (jY ≫ pY) n hn
  have : IsIso (transferCoeff u jY j p h n) := q7_kappa_iso u jY j p h n
  obtain ⟨w, hw⟩ := hbij.2 ((compactH j 2).map (transferCoeff u jY j p h n) z)
  have hw' : ∑ i, Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (w i) =
      (compactH j 2).map (transferCoeff u jY j p h n) z := hw
  have hz : (compactH j 2).map (inv (transferCoeff u jY j p h n))
      ((compactH j 2).map (transferCoeff u jY j p h n) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply]
  have hL : trace DY (compactTransfer j p ((shriek jY).obj (mu Y n)) z) =
      ∑ i, trace DY (compactTransfer j p ((shriek jY).obj (mu Y n))
        ((compactH j 2).map (inv (transferCoeff u jY j p h n))
          (Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (w i)))) := by
    have e1 : z = (compactH j 2).map (inv (transferCoeff u jY j p h n))
        (∑ i, Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (w i)) :=
      hz.symm.trans (congrArg (fun x => (compactH j 2).map (inv (transferCoeff u jY j p h n)) x) hw'.symm)
    refine (congrArg (fun x => trace DY (compactTransfer j p ((shriek jY).obj (mu Y n)) x)) e1).trans ?_
    let M : (compactH j 2).obj (mu X n) ⟶
        (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n))) :=
      (compactH j 2).map (inv (transferCoeff u jY j p h n))
    let Φ : (compactH j 2).obj (mu X n) →+ ZMod n :=
      ((trace DY).comp (compactTransfer j p ((shriek jY).obj (mu Y n)))).comp M.hom
    exact map_sum Φ (fun i => Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (w i)) Finset.univ
  have hR : trace DX ((compactH j 2).map (transferCoeff u jY j p h n) z) =
      ∑ i, trace DX (Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (w i)) := by
    refine (congrArg (trace DX) hw'.symm).trans ?_
    exact map_sum (trace DX) (fun i => Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (w i)) Finset.univ
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hUirr i
  have := hRirr i
  have := hRsm i
  exact q7_component u jY pY hYdense j p h n hn DX DY i (U i) (hUne i) (hUsub i) (w i)

end WeilConjectures.CurveTrace.Nonreduced
end

end
