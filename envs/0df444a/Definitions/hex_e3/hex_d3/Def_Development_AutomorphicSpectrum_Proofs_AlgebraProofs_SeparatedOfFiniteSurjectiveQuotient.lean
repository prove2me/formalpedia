-- Prove2me | Definitions.hex_e3.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SeparatedOfFiniteSurjectiveQuotient
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SeparatedOfFiniteSurjectiveQuotient
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T16:35:46.967173+00:00
-- url     : https://prove2.me/theorems/e3d3030d-356f-46cf-8ece-59590bb7bf72
-- title:
--   Separated Of Finite Surjective Quotient
-- statement:
--   Definitions and structural lemmas for Separated Of Finite Surjective Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SeparatedOfFiniteSurjectiveQuotient.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.QuotientSide
end GlobalTheory.CompanionTheory.QuotientSide


