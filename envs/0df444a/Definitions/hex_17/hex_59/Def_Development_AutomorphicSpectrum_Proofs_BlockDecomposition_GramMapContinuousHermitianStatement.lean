-- Prove2me | Definitions.hex_17.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMapContinuousHermitianStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMapContinuousHermitianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T00:15:03.143227+00:00
-- url     : https://prove2.me/theorems/1759c963-f2cd-53fa-8b18-ce0c3362f7ee
-- title:
--   Gram Map Continuous Hermitian Statement
-- statement:
--   Definitions and structural lemmas for Gram Map Continuous Hermitian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GramMapContinuousHermitianStatement.lean

import Mathlib
import Definitions.hex_98.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMapContinuousHermitian
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_42.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfMulUnimodular
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


