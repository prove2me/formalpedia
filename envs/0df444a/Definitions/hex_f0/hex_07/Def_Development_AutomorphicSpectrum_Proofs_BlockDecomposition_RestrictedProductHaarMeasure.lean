-- Prove2me | Definitions.hex_f0.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHaarMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHaarMeasure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:39:12.674606+00:00
-- url     : https://prove2.me/theorems/f007141c-9bcb-557a-b66d-cb7328ed1ac2
-- title:
--   Restricted Product Haar Measure
-- statement:
--   Definitions and structural lemmas for Restricted Product Haar Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHaarMeasure.lean

import Mathlib
import Definitions.hex_f3.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilOrbitalMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal NNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.FactS.OpenFactor
section Generic
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
end Generic
end GlobalTheory.CompanionTheory.SW.FactS.OpenFactor


