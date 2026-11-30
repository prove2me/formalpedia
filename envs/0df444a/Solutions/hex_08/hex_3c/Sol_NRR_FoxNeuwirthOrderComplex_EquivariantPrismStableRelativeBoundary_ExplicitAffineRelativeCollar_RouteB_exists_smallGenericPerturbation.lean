-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_smallGenericPerturbation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:24.665592+00:00
-- url     : https://prove2.me/submissions/e287f648-3f68-416c-88af-415adb9755d5

import Definitions.hex_93.hex_e2.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFullBadSetNullity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
import Theorems.hex_06.hex_50.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_assignmentClose_mono
import Theorems.hex_f2.hex_88.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_perturbationControlRadius_le_eps
import Theorems.hex_ba.hex_03.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_perturbationControlRadius_le_half_margin
import Theorems.hex_e6.hex_44.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_frozenPositiveSupportRaySafe_assignmentOfMovableParameters
import Theorems.hex_b2.hex_82.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_avoidsPositiveRayCodimTwo_of_avoids_all_mixedFaceBadSets
import Theorems.hex_d8.hex_c3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_retain_localAffineCoordinateNormMargin
import Theorems.hex_9a.hex_da.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_avoidsOrigin_of_localAffineCoordinateNormMargin
import Theorems.hex_ee.hex_a6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_retain_localAffineCoordinateNormMargin
import Theorems.hex_a7.hex_82.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_assignmentOfMovableParameters_frozen
import Theorems.hex_a2.hex_e9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_mem_ball_avoiding_all_mixedFaceBadSets_unconditional
import Theorems.hex_e7.hex_eb.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_vectorValue_assignmentOfMovableParameters_smul
attribute [local simp] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.assignmentOfMovableParameters_frozen



set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open RelativeGenericity
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
theorem _root_.solution
    (base : Assignment hp C)
    {eps margin : Real}
    (heps : 0 < eps) (hmargin : 0 < margin)
    (hbaseMargin : LocalAffineCoordinateNormMargin hp C base margin)
    (hfrozenBase : FrozenPositiveSupportRaySafe hp C base)
    (B : SafePerturbationBall hp C base eps margin) :
    Nonempty (SmallGenericPerturbationResult hp C base eps margin) := by
  have hball : volume (Metric.ball B.center B.radius) ≠ 0 :=
    ne_of_gt (Metric.measure_ball_pos volume B.center B.radius_pos)
  obtain ⟨x, hxball, havoid⟩ :=
    exists_mem_ball_avoiding_all_mixedFaceBadSets_unconditional
      hp C base B.center B.radius hball
  have hcloseControl : AssignmentClose
      (assignmentOfMovableParameters hp C base x) base
        (perturbationControlRadius eps margin) :=
    B.closeToBase x hxball
  have hcloseEps : AssignmentClose
      (assignmentOfMovableParameters hp C base x) base eps :=
    assignmentClose_mono hcloseControl
      (perturbationControlRadius_le_eps eps margin)
  have hcloseHalf : AssignmentClose
      (assignmentOfMovableParameters hp C base x) base (margin / 2) :=
    assignmentClose_mono hcloseControl
      (perturbationControlRadius_le_half_margin eps margin)
  have hretainedRaw := retain_localAffineCoordinateNormMargin hp C
    (assignmentOfMovableParameters hp C base x) base hbaseMargin hcloseHalf
  have hretained : LocalAffineCoordinateNormMargin hp C
      (assignmentOfMovableParameters hp C base x) (margin / 2) := by
    convert hretainedRaw using 1 ; ring
  have horigin : ∀ q : C.Cell,
      AvoidsOrigin
        (localVertexMap hp C
          (assignmentOfMovableParameters hp C base x) q) := by
    intro q
    exact avoidsOrigin_of_localAffineCoordinateNormMargin hp C
      (assignmentOfMovableParameters hp C base x) (half_pos hmargin)
      hretained q
  have hfrozen : FrozenPositiveSupportRaySafe hp C
      (assignmentOfMovableParameters hp C base x) :=
    frozenPositiveSupportRaySafe_assignmentOfMovableParameters
      hp C base x hfrozenBase
  have hfacet : AllCellsFacetRegular hp C base x := B.facetRegular x hxball
  have hcodim : ∀ q : C.Cell,
      AvoidsPositiveRayCodimTwo hp
        (localVertexMap hp C
          (assignmentOfMovableParameters hp C base x) q) := by
    intro q
    exact avoidsPositiveRayCodimTwo_of_avoids_all_mixedFaceBadSets
      hp C base x hfrozen havoid q
  refine ⟨{
    move := x
    closeToBase := hcloseEps
    fixesFrozen := ?_
    equivariant := ?_
    retainedMargin := hretained
    facetRegular := hfacet
    avoidsPositiveRayCodimTwo := hcodim
    avoidsOrigin := horigin
    positiveRayGeneralPosition := ?_ }⟩
  · intro s hs
    exact assignmentOfMovableParameters_frozen hp C base x hs
  · intro g v
    exact vectorValue_assignmentOfMovableParameters_smul hp C base x g v
  · intro q
    exact {
      facetRegular := hfacet q
      avoidsPositiveRayCodimTwo := hcodim q
      avoidsOrigin := horigin q }
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
