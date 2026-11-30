-- Prove2me | Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:54:06.260514+00:00
-- url     : https://prove2.me/theorems/ce3f9ca0-0deb-4f79-9e08-654c9c423e8b
-- title:
--   Box Of Fibres
-- statement:
--   Definitions and structural lemmas for Box Of Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
section Comb
variable {s t : ℕ} (u : Fin t → Fin s)
open Classical in

def ovr (a : Fin s → ℕ) (n : Fin t → ℕ) : Fin s → ℕ :=
  fun l => if h : ∃ i, u i = l then n (Classical.choose h) else a l
end Comb
end Formalism.MainNotions.G.SymmetricFormBlocks
end


