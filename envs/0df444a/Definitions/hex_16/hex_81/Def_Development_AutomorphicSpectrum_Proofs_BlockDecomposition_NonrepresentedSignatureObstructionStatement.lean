-- Prove2me | Definitions.hex_16.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstructionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstructionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:36:19.488981+00:00
-- url     : https://prove2.me/theorems/168158db-a533-5bac-a7df-c0e2098f4b1c
-- title:
--   Nonrepresented Signature Obstruction Statement
-- statement:
--   Definitions and structural lemmas for Nonrepresented Signature Obstruction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonrepresentedSignatureObstructionStatement.lean

import Mathlib
import Definitions.hex_47.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstruction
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


