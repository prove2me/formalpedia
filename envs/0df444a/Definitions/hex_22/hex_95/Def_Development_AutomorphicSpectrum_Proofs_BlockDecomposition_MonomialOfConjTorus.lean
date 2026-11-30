-- Prove2me | Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:53:46.202534+00:00
-- url     : https://prove2.me/theorems/22954e6d-2ee2-54f4-b2e5-418941b55075
-- title:
--   Monomial Of Conj Torus
-- statement:
--   Definitions and structural lemmas for Monomial Of Conj Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialOfConjTorus.lean

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
namespace GlobalTheory.CompanionTheory.LbElem.ConjMonomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.LbElem.ConjMonomial
end


