-- Prove2me | Definitions.hex_84.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodSetCompactLinearlyIndependent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodSetCompactLinearlyIndependent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:53:03.534402+00:00
-- url     : https://prove2.me/theorems/84087403-9500-505a-8b8e-33e21f388e36
-- title:
--   Good Set Compact Linearly Independent
-- statement:
--   Definitions and structural lemmas for Good Set Compact Linearly Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GoodSetCompactLinearlyIndependent.lean

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo
open GlobalTheory.CompanionTheory.WhitFree.AvgInf
variable {K W : Type} [CommRing K] [TopologicalSpace K] [Fintype W]
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo
open GlobalTheory.CompanionTheory.WhitFree.AvgInf
variable {K W : Type} [CommRing K] [TopologicalSpace K] [Fintype W]
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo


