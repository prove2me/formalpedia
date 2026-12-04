-- Prove2me | Definitions.hex_ed.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsThetaIntLtTopOfEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsThetaIntLtTopOfEqZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:07:33.257682+00:00
-- url     : https://prove2.me/theorems/ed28a06c-0e62-520f-9056-89f963b65a2a
-- title:
--   Abs Theta Int Lt Top Of Eq Zero
-- statement:
--   Definitions and structural lemmas for Abs Theta Int Lt Top Of Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsThetaIntLtTopOfEqZero.lean

import Mathlib
import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.SiegelAssembly
end GlobalTheory.CompanionTheory.SiegelAssembly
namespace GlobalTheory.CompanionTheory.SiegelAssembly
end GlobalTheory.CompanionTheory.SiegelAssembly


