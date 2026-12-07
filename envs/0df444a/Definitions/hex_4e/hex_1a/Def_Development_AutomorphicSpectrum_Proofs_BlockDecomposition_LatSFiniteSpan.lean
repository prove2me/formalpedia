-- Prove2me | Definitions.hex_4e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:45.905057+00:00
-- url     : https://prove2.me/theorems/4e1aa9e4-5e8f-5261-b812-d10ab0b7c721
-- title:
--   Lat SFinite Span
-- statement:
--   Definitions and structural lemmas for Lat SFinite Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatSFiniteSpan.lean

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTPer
end GlobalTheory.CompanionTheory.LTPer


