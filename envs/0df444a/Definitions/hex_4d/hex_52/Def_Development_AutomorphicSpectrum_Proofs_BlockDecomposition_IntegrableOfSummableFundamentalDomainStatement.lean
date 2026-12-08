-- Prove2me | Definitions.hex_4d.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfSummableFundamentalDomainStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfSummableFundamentalDomainStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:10:21.478713+00:00
-- url     : https://prove2.me/theorems/4d529475-be0e-5c89-a252-7a6d428d17f3
-- title:
--   Integrable Of Summable Fundamental Domain Statement
-- statement:
--   Definitions and structural lemmas for Integrable Of Summable Fundamental Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOfSummableFundamentalDomainStatement.lean

import Mathlib
import Definitions.hex_da.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfSummableFundamentalDomain
import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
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


