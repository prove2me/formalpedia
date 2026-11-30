-- Prove2me | Definitions.hex_f7.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternal
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:25:05.892529+00:00
-- url     : https://prove2.me/theorems/f7805bcd-b782-516b-b768-16dd73dfee64
-- title:
--   Eigenspace Decomposition Internal
-- statement:
--   Definitions and structural lemmas for Eigenspace Decomposition Internal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceDecompositionInternal.lean

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
open Polynomial NumberField
end GlobalTheory.CompanionTheory.Ar


