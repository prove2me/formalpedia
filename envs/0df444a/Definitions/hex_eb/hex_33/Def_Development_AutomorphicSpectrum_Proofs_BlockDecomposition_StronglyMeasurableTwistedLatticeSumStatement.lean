-- Prove2me | Definitions.hex_eb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StronglyMeasurableTwistedLatticeSumStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StronglyMeasurableTwistedLatticeSumStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:57:58.325145+00:00
-- url     : https://prove2.me/theorems/eb33c8e0-a121-58da-b5c6-dfe2bdc6a7dc
-- title:
--   Strongly Measurable Twisted Lattice Sum Statement
-- statement:
--   Definitions and structural lemmas for Strongly Measurable Twisted Lattice Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StronglyMeasurableTwistedLatticeSumStatement.lean

import Mathlib
import Definitions.hex_05.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StronglyMeasurableTwistedLatticeSum
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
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


