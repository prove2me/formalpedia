-- Prove2me | Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FubiniFourierHermitianIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FubiniFourierHermitianIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:44:31.858963+00:00
-- url     : https://prove2.me/theorems/8795293a-dec1-50e5-91e7-754ed5480109
-- title:
--   Fubini Fourier Hermitian Integral
-- statement:
--   Definitions and structural lemmas for Fubini Fourier Hermitian Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FubiniFourierHermitianIntegral.lean

import Mathlib
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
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
namespace GlobalTheory.CompanionTheory.SiegelND.Coef
section Abstract
variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
end Abstract
section Pair
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Pair
section Cm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Cm
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Adelic
end GlobalTheory.CompanionTheory.SiegelND.Coef
namespace GlobalTheory.CompanionTheory.SiegelND.Coef
end GlobalTheory.CompanionTheory.SiegelND.Coef


