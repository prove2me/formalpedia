-- Prove2me | Definitions.hex_8e.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeRel
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeRel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:25:24.173194+00:00
-- url     : https://prove2.me/theorems/8eb003e4-24c3-5f15-9de8-485b89acb50b
-- title:
--   PEdge Rel
-- statement:
--   Definitions and structural lemmas for PEdge Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PEdgeRel.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
section
variable {ι E : Type} [LinearOrder ι] [AddCommGroup E]
def tS (S : Finset ι) (k : ι) : ℤ := ∏ x ∈ S, if x < k then -1 else 1
def uS (S : Finset ι) (k : ι) : ℤ := ∏ x ∈ S, if k < x then -1 else 1
def shS (I J : Finset ι) : ℤ := ∏ i ∈ I, tS J i
def ah (α : Finset ι → E) (I J : Finset ι) : E :=
  if Disjoint I J then shS I J • α (I ∪ J) else 0
end


