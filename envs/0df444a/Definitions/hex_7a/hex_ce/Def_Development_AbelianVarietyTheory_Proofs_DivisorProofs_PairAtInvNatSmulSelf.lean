-- Prove2me | Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:25.665384+00:00
-- url     : https://prove2.me/theorems/7ace48ae-c098-5c48-8bb2-ede13f56905e
-- title:
--   Pair At Inv Nat Smul Self
-- statement:
--   Definitions and structural lemmas for Pair At Inv Nat Smul Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAtInvNatSmulSelf.lean

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColNorms.SumBound
open NumberField IsDedekindDomain
open Formalism.L2.DIV Formalism.L2.Col GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (v : InfinitePlace K)
end GlobalTheory.ColNorms.SumBound


