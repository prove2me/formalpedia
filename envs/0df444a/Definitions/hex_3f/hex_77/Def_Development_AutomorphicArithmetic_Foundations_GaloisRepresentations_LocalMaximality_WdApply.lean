-- Prove2me | Definitions.hex_3f.hex_77.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdApply
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:23:37.024344+00:00
-- url     : https://prove2.me/theorems/3f776582-cd92-5f29-a6cd-1566a8cd219e
-- title:
--   Wd Apply
-- statement:
--   Definitions and structural lemmas for Wd Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/WdApply.lean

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
namespace UpperTheory.Gal.productCup_of_system
def ctrH {κ E : Type} [LinearOrder κ] [AddCommGroup E] (l : κ) (c : Finset κ → E) : Finset κ → E := fun L =>
  if l ∈ L then 0 else GlobalTheory.cubeSign (insert l L) l • c (insert l L)
end UpperTheory.Gal.productCup_of_system


