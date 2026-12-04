-- Prove2me | Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
-- name    : Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:44:12.258152+00:00
-- url     : https://prove2.me/theorems/03a1c867-906c-554c-b0e8-27136410ad73
-- title:
--   Mem Iff Of Loc Basis G
-- statement:
--   Definitions and structural lemmas for Mem Iff Of Loc Basis G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
section Change
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) (w : Pl.Pl) {n : ℕ}
  (Q : HLat LL) (e : Q.ι ≃ Fin n)
end Change
end Formalism.L2.GlobalTheoryTheory.ColValS


