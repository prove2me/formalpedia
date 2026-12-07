-- Prove2me | Definitions.hex_10.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:26.259404+00:00
-- url     : https://prove2.me/theorems/1046bc12-9e0b-5613-9e74-c3af113ec180
-- title:
--   Eisenstein Family Height Bound Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Family Height Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinFamilyHeightBoundStatement.lean

import Mathlib
import Definitions.hex_95.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBound
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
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


