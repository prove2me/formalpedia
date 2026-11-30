-- Prove2me | Definitions.hex_9d.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspace
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:28.868127+00:00
-- url     : https://prove2.me/theorems/9d7e4cde-8229-55fd-881e-bcf6b7bb0c67
-- title:
--   Lattice Basis Adapted To Subspace
-- statement:
--   Definitions and structural lemmas for Lattice Basis Adapted To Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeBasisAdaptedToSubspace.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted
open GlobalTheory.CompanionTheory.Ar.Crv Module
variable {K : Type} [Field K] (C : ACurve K) (i : C.I)
end GlobalTheory.CompanionTheory.Ar.Crv.LatAdapted


