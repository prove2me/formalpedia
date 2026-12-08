-- Prove2me | Definitions.hex_16.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFirstBlockGroupEmbeddingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFirstBlockGroupEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T05:47:42.938735+00:00
-- url     : https://prove2.me/theorems/16f0f566-1cdc-5732-b7c6-dbf84226afc8
-- title:
--   Exists First Block Group Embedding Statement
-- statement:
--   Definitions and structural lemmas for Exists First Block Group Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFirstBlockGroupEmbeddingStatement.lean

import Mathlib
import Definitions.hex_91.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFirstBlockGroupEmbedding
import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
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


