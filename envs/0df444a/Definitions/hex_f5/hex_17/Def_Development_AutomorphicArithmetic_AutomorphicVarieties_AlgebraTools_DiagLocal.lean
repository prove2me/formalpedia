-- Prove2me | Definitions.hex_f5.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DiagLocal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DiagLocal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:51.29626+00:00
-- url     : https://prove2.me/theorems/f517664c-21f8-432d-85c6-9ca37236d6ef
-- title:
--   Diag Local
-- statement:
--   Definitions and structural lemmas for Diag Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DiagLocal.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct
namespace UpperTheory.V.AlgebraTools
def DGood {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι R) : Prop :=
  ∃ P : Matrix ι ι R, IsUnit P.det ∧ (Pᵀ * H * P).IsDiag
end UpperTheory.V.AlgebraTools


