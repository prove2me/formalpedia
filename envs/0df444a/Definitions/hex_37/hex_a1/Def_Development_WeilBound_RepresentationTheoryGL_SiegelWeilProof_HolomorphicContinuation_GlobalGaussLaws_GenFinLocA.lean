-- Prove2me | Definitions.hex_37.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocA
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:55:38.04262+00:00
-- url     : https://prove2.me/theorems/37a1ce38-3904-5846-af9e-192cc235befb
-- title:
--   Gen Fin Loc A
-- statement:
--   Definitions and structural lemmas for Gen Fin Loc A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocA.lean

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
namespace PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
def bf (M : Matrix (Fin (n + n)) (Fin (n + n)) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  M.submatrix finSumFinEquiv finSumFinEquiv
end PositivityTheory.Rg.Sw.Glob.GenFinLocAH


