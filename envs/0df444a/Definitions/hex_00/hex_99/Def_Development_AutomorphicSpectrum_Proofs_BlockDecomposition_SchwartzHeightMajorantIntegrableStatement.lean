-- Prove2me | Definitions.hex_00.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrableStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrableStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T17:24:04.615587+00:00
-- url     : https://prove2.me/theorems/00998097-59c9-550d-b5f0-5d4b961848f1
-- title:
--   Schwartz Height Majorant Integrable Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Height Majorant Integrable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzHeightMajorantIntegrableStatement.lean

import Mathlib
import Definitions.hex_aa.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrable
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


