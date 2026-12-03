-- Prove2me | Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:45.738761+00:00
-- url     : https://prove2.me/theorems/43157b48-72d3-563f-bac2-236d1174c821
-- title:
--   Is Block Map Initial Vertex
-- statement:
--   Definitions and structural lemmas for Is Block Map Initial Vertex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsBlockMapInitialVertex.lean

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.Xgp.W
local instance (priority := 2000) intAlg2 {Φ : Type} [Field Φ] : Algebra ℤ (RatFunc Φ) := Ring.toIntAlgebra _
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
abbrev iW (ι : K → Type) (k₀ : K) : Option K → Type := fun o => ι (o.getD k₀)
def ext2 {R : Type} (y : (Σ k, ι k) → R) (k₀ : K) (A : ι k₀ → R) : (Σ o : Option K, ι (o.getD k₀)) → R
  | ⟨some k, m⟩ => y ⟨k, m⟩
  | ⟨none, m⟩ => A m
def polyPen {R : Type} [CommRing R] (y : (Σ k, ι k) → R) (k₀ : K) (A B : ι k₀ → R) :
    (Σ o : Option K, ι (o.getD k₀)) → Polynomial R :=
  ext2 (fun q => Polynomial.C (y q)) k₀ fun m => Polynomial.C (A m) + Polynomial.X * Polynomial.C (B m)
variable (y : (Σ k, ι k) → Φ) (k₀ : K) (A B : ι k₀ → Φ)
def planeMap : MRing (iW ι k₀) →+* MvPolynomial (Fin 2) (MvPolynomial K Φ) :=
  eval₂Hom (Int.castRingHom _)
    (ext2 (fun q => C (C (y q) * X q.1)) k₀ fun m => C (C (A m)) * X 0 + C (C (B m)) * X 1)
variable {y k₀ B}
open CoordinateConeArithVar
end PositivityTheory.Xgp.W


