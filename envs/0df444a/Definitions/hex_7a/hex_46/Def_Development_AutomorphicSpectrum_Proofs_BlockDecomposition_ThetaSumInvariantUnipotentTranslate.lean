-- Prove2me | Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:15:41.510647+00:00
-- url     : https://prove2.me/theorems/7a46715c-7b27-53f8-b058-ae3c8a8829fe
-- title:
--   Theta Sum Invariant Unipotent Translate
-- statement:
--   Definitions and structural lemmas for Theta Sum Invariant Unipotent Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSumInvariantUnipotentTranslate.lean

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ThetaInv
variable {D : D7}
end GlobalTheory.CompanionTheory.ThetaInv


