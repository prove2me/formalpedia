-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.isClosed_mixedFaceThresholdRelation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:51.92515+00:00
-- url     : https://prove2.me/submissions/42a66192-d2cf-4823-b728-67199e68f658

import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_3c.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceBadSetMeasurable
import Theorems.hex_91.hex_40.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_continuous_jointDeviation
import Theorems.hex_75.hex_bd.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_continuous_jointMean
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
theorem _root_.solution
    (base : Assignment hp C) (κ : MixedFaceCase hp C)
    (n m : Nat) :
    IsClosed (mixedFaceThresholdRelation hp C base κ n m) := by
  have h0 : IsClosed {z : MovableParameterSpace hp C × StandardSimplex p |
      z.2 κ.omitted₀ = 0} :=
    isClosed_eq
      ((continuous_apply κ.omitted₀).comp
        (continuous_induced_dom.comp continuous_snd)) continuous_const
  have h1 : IsClosed {z : MovableParameterSpace hp C × StandardSimplex p |
      z.2 κ.omitted₁ = 0} :=
    isClosed_eq
      ((continuous_apply κ.omitted₁).comp
        (continuous_induced_dom.comp continuous_snd)) continuous_const
  have hret : IsClosed {z : MovableParameterSpace hp C × StandardSimplex p |
      1 / ((n : Real) + 1) ≤ z.2 κ.retained} :=
    isClosed_le continuous_const
      ((continuous_apply κ.retained).comp
        (continuous_induced_dom.comp continuous_snd))
  have hdev : IsClosed (⋂ r : Fin (p - 1),
      {z : MovableParameterSpace hp C × StandardSimplex p |
        jointDeviation hp C base κ z r = 0}) :=
    isClosed_iInter fun r =>
      isClosed_eq (continuous_jointDeviation hp C base κ r) continuous_const
  have hmean : IsClosed {z : MovableParameterSpace hp C × StandardSimplex p |
      1 / ((m : Real) + 1) ≤ jointMean hp C base κ z} :=
    isClosed_le continuous_const (continuous_jointMean hp C base κ)
  exact (((h0.inter h1).inter hret).inter hdev).inter hmean
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
