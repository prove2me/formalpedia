-- Prove2me | Definitions.hex_b1.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnits
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:56:03.058884+00:00
-- url     : https://prove2.me/theorems/b103a765-0f93-5cd3-b1a5-61e3a17a593c
-- title:
--   Archimedean Measure Scaling By Units
-- statement:
--   Definitions and structural lemmas for Archimedean Measure Scaling By Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMeasureScalingByUnits.lean

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_b6.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianMeasureScalingTransform
import Definitions.hex_81.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoordinateMeasureScalingTensor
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
namespace GlobalTheory.CompanionTheory.SW.Dil
end GlobalTheory.CompanionTheory.SW.Dil


