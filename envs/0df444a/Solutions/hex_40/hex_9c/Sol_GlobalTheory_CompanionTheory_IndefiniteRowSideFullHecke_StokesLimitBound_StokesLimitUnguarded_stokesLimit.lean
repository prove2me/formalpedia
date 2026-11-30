-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound.StokesLimitUnguarded.stokesLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:57:10.006236+00:00
-- url     : https://prove2.me/submissions/8043a721-42eb-4bb5-ada8-778456c943d7

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_StokesLimitBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
namespace StokesLimitUnguarded
theorem _root_.solution (h : StokesLimitUnguarded) : StokesLimit :=
  fun II hII Ψ _ K _ ι _ Ω _ _ E _ _ D H O abelian₂ _ _ _ Cd M S S' hT _ _ B a hB _ hL hR =>
    h II hII Ψ K ι Ω E D H O abelian₂ Cd M S S' hT.1 hT.2.1 B a hB hL hR
end StokesLimitUnguarded
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
