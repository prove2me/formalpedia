-- Prove2me | Definitions.hex_c3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCompactCoverByUnitScalings
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCompactCoverByUnitScalings
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:24:53.528481+00:00
-- url     : https://prove2.me/theorems/c383f820-b57f-5d96-b33e-372dd9aa84dc
-- title:
--   Local Compact Cover By Unit Scalings
-- statement:
--   Definitions and structural lemmas for Local Compact Cover By Unit Scalings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCompactCoverByUnitScalings.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
namespace GlobalTheory.CompanionTheory.WeilSiegel.SphereCover
section Abstract
variable {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K]
end Abstract
section Cover
variable {K R : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] [CommRing R]
  [Algebra K R] [Module.Finite K R] [TopologicalSpace R] [IsModuleTopology K R]
end Cover
end GlobalTheory.CompanionTheory.WeilSiegel.SphereCover


