-- Prove2me | Definitions.hex_92.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProj
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:23:51.127373+00:00
-- url     : https://prove2.me/theorems/9265de28-be0f-5fb1-bd67-693b425a3330
-- title:
--   Continuous Parabolic Proj
-- statement:
--   Definitions and structural lemmas for Continuous Parabolic Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousParabolicProj.lean

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.LeibPhi
end GlobalTheory.CompanionTheory.LeibPhi


