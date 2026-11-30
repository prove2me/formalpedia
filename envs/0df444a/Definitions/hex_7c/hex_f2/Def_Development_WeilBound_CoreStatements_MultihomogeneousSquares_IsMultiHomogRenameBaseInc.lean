-- Prove2me | Definitions.hex_7c.hex_f2.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsMultiHomogRenameBaseInc
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsMultiHomogRenameBaseInc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:43:02.675496+00:00
-- url     : https://prove2.me/theorems/7cf22107-a9e7-45a1-b0c9-8380c5c5780d
-- title:
--   Is Multi Homog Rename Base Inc
-- statement:
--   Definitions and structural lemmas for Is Multi Homog Rename Base Inc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/IsMultiHomogRenameBaseInc.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
section SlopeTestRemainingChoices
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {σ : Type} (blk : σ → Option K)
def baseInc : (Σ k, baseIdx ι blk k) → Σ k, ι k := fun q => ⟨q.1.1, q.2⟩
open Classical in

def extDeg (b : NonPluckerBlocks blk → ℕ) : K → ℕ := fun k => if h : ∀ p, blk p ≠ some k then b ⟨k, h⟩ else 0
end SlopeTestRemainingChoices
end SquareStatements


