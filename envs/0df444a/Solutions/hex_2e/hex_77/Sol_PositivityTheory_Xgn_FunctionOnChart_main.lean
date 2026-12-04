-- Prove2me | solution 1 for PositivityTheory.Xgn.FunctionOnChart.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:11.947864+00:00
-- url     : https://prove2.me/submissions/c9111fb2-5d62-4796-a21e-45beab54793f

import Mathlib
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_15.hex_f4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionOnChart
import Theorems.hex_bb.hex_b2.Thm_PositivityTheory_Xgn_FunctionOnChart_overring
import Theorems.hex_5b.hex_40.Thm_PositivityTheory_Xgn_FunctionOnChart_inv_mem_range
import Theorems.hex_13.hex_e0.Thm_PositivityTheory_Xgn_FunctionOnChart_le_adjoin
import Theorems.hex_ab.hex_83.Thm_PositivityTheory_Xgn_FunctionOnChart_exists_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionOnChart
variable {Ω : Type} [Field Ω] {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  (O : Type) [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
include m
namespace PositivityTheory.Xgn.FunctionOnChart
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] (T : Set Ω)
    (ho : ∀ z : o, ∃ u : O, algebraMap O Ω u = algebraMap o Ω z)
    (hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin o T)
    (h1 : IsIntegrallyClosed (Algebra.adjoin o T)) (h2 : IsFractionRing (Algebra.adjoin o T) Ω) :
    IsIntegrallyClosed (Algebra.adjoin O T) ∧ IsFractionRing (Algebra.adjoin O T) Ω := by
  refine overring (R₀ := Algebra.adjoin o T) (R := Algebra.adjoin O T) Subtype.val_injective
    (fun x => ⟨⟨x.1, le_adjoin O T ho x.1 x.2⟩, rfl⟩) fun r => ?_
  obtain ⟨s, hs, hz⟩ := exists_den m O T hA r.1 r.2
  obtain ⟨h0, u, hu⟩ := inv_mem_range (Ω := Ω) m O hs
  refine ⟨⟨_, hA s⟩, ⟨_, hz⟩, ⟨algebraMap O Ω u, Subalgebra.algebraMap_mem _ u⟩, ?_, rfl⟩
  change algebraMap A Ω s * algebraMap O Ω u = 1
  rw [hu, mul_inv_cancel₀ h0]
end PositivityTheory.Xgn.FunctionOnChart
