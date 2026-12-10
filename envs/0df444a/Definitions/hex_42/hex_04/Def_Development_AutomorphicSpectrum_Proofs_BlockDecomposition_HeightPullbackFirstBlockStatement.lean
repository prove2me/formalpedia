-- Prove2me | Definitions.hex_42.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPullbackFirstBlockStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPullbackFirstBlockStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:54:42.241909+00:00
-- url     : https://prove2.me/theorems/4204336f-68e3-55cc-9785-a7e0d2ae6537
-- title:
--   Height Pullback First Block Statement
-- statement:
--   Definitions and structural lemmas for Height Pullback First Block Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightPullbackFirstBlockStatement.lean

import Mathlib
import Definitions.hex_7f.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPullbackFirstBlock
import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar


