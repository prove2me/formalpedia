-- Prove2me | Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:09:17.969111+00:00
-- url     : https://prove2.me/theorems/c9604cc9-f4e2-473c-95eb-5d018aa58d55
-- title:
--   Cover Roots Alg
-- statement:
--   Definitions and structural lemmas for Cover Roots Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition.CovAlg
open Polynomial
def mon {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : R[X] := X ^ d + ∑ j, C (a j) * X ^ (j : ℕ)
def low {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : R[X] := ∑ j, C (a j) * X ^ (j : ℕ)
end SheetDecomposition.CovAlg


