-- Prove2me | Definitions.hex_61.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandTensor
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:35:11.381352+00:00
-- url     : https://prove2.me/theorems/614d0150-c0a5-5757-bcde-51c1739a8af6
-- title:
--   Zeta Integrand Tensor
-- statement:
--   Definitions and structural lemmas for Zeta Integrand Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandTensor.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.RgEisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
end GlobalTheory.CompanionTheory.RgEisTF


