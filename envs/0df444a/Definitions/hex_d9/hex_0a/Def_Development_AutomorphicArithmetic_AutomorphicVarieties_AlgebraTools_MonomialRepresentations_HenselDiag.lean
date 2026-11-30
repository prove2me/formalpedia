-- Prove2me | Definitions.hex_d9.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_HenselDiag
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_HenselDiag
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:14:44.358683+00:00
-- url     : https://prove2.me/theorems/d90adbb5-6d46-4a30-9175-acc34c0c8553
-- title:
--   Hensel Diag
-- statement:
--   Definitions and structural lemmas for Hensel Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/HenselDiag.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
section
variable {C ι : Type} [CommRing C] [Fintype ι] [DecidableEq ι]
end


