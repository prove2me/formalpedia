-- Prove2me | Definitions.hex_22.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteModuleOfFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteModuleOfFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:33:09.955175+00:00
-- url     : https://prove2.me/theorems/223f8269-724f-578d-b2d9-1026d1609f98
-- title:
--   Infinite Module Of Finite
-- statement:
--   Definitions and structural lemmas for Infinite Module Of Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteModuleOfFinite.lean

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
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
namespace GlobalTheory.CompanionTheory.EisTestFun
variable {k : Type} [Field k] [NumberField k]
end GlobalTheory.CompanionTheory.EisTestFun


