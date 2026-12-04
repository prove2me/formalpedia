-- Prove2me | Definitions.hex_3a.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAnyHaar
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAnyHaar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:49:35.038995+00:00
-- url     : https://prove2.me/theorems/3ac7370b-dd91-50d9-b3ac-bb302792b825
-- title:
--   Schwartz Bruhat Integrable Any Haar
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Integrable Any Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatIntegrableAnyHaar.lean

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSchwartzFunctionIntegrable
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
namespace GlobalTheory.CompanionTheory.SiegelND.Coef.SBInt
end GlobalTheory.CompanionTheory.SiegelND.Coef.SBInt


