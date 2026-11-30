-- Prove2me | Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:23.288222+00:00
-- url     : https://prove2.me/theorems/be408438-af12-4d7f-83fe-abc36af101b4
-- title:
--   Exists Good Poly
-- statement:
--   Definitions and structural lemmas for Exists Good Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsGoodPoly.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.TraceJac
section core
variable {R S L Γ : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S] [WfDvdMonoid S]
  [Field L] [Algebra R S] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
  [Algebra.IsIntegral R S] [LinearOrderedCommGroupWithZero Γ]
end core
end GlobalTheory.CompanionTheory.TraceJac


