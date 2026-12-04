-- Prove2me | Definitions.hex_f3.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T14:05:47.2165+00:00
-- url     : https://prove2.me/theorems/f368c215-c842-5263-8f99-f86e885863d9
-- title:
--   Bound Of Nat Degree
-- statement:
--   Definitions and structural lemmas for Bound Of Nat Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.CompanionTheory.LinRec
noncomputable def shift : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun u := fun i => u (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.CompanionTheory.LinRec


