-- Prove2me | Definitions.hex_a8.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutative
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:54:56.278537+00:00
-- url     : https://prove2.me/theorems/a8290096-8835-5863-893c-8a9ed313efdc
-- title:
--   Diagonal Torus Commutative
-- statement:
--   Definitions and structural lemmas for Diagonal Torus Commutative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalTorusCommutative.lean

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
namespace GlobalTheory.CompanionTheory.LbElem.TorComm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.LbElem.TorComm
end


