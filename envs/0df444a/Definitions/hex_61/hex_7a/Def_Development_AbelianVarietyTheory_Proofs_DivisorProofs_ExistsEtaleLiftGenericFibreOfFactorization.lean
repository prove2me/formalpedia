-- Prove2me | Definitions.hex_61.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLiftGenericFibreOfFactorization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLiftGenericFibreOfFactorization
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:45:19.950131+00:00
-- url     : https://prove2.me/theorems/617a8295-aaaf-55a8-be64-817bcb89d594
-- title:
--   Exists Etale Lift Generic Fibre Of Factorization
-- statement:
--   Definitions and structural lemmas for Exists Etale Lift Generic Fibre Of Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
namespace GlobalTheory.GenFibLift
open GlobalTheory.LocAcyc
def den {T O : Type} [CommRing T] [CommRing O] [Algebra T O] (t : nonZeroDivisors T) :
    Algebra.algebraMapSubmonoid O (nonZeroDivisors T) :=
  ⟨algebraMap T O t, Submonoid.mem_map_of_mem _ t.2⟩
end GlobalTheory.GenFibLift


