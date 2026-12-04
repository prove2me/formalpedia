-- Prove2me | Definitions.hex_bb.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilIntegralNormalised
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilIntegralNormalised
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:35:33.976501+00:00
-- url     : https://prove2.me/theorems/bb4ee177-9aac-5c3f-8b5c-80b6b50a6b5a
-- title:
--   Siegel Weil Integral Normalised
-- statement:
--   Definitions and structural lemmas for Siegel Weil Integral Normalised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilIntegralNormalised.lean

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
namespace GlobalTheory.CompanionTheory.SiegelND.Coef
end GlobalTheory.CompanionTheory.SiegelND.Coef


