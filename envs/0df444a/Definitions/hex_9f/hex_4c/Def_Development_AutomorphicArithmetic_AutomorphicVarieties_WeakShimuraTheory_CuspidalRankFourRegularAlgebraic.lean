-- Prove2me | Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CuspidalRankFourRegularAlgebraic
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CuspidalRankFourRegularAlgebraic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:35:23.749565+00:00
-- url     : https://prove2.me/theorems/9f4c9f76-f420-5de9-ac4e-7a2621b3e69f
-- title:
--   Cuspidal Rank Four Regular Algebraic
-- statement:
--   Definitions and structural lemmas for Cuspidal Rank Four Regular Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CuspidalRankFourRegularAlgebraic.lean

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Formalism.BasicNotions Formalism.MainNotions.N
def UpperTheory.V.Ws.CuspidalRankFourRegularAlgebraic {L : Type} [Field L] [NumberField L] [IsTotallyComplex L] (π : CuspSub L 4) : Prop := (CG.mk π).IsRegAlg


