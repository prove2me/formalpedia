-- Prove2me | Definitions.hex_6d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableZFOfBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableZFOfBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:58.436457+00:00
-- url     : https://prove2.me/theorems/6d4f7002-ab7d-574f-ae83-e5b14d076287
-- title:
--   Integrable ZFOf Bound
-- statement:
--   Definitions and structural lemmas for Integrable ZFOf Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableZFOfBound.lean

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_57.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedShellFormula
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.LFGInt
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.LFGInt


