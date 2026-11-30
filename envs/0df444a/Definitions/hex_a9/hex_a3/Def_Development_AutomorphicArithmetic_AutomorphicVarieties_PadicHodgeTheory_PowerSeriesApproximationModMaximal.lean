-- Prove2me | Definitions.hex_a9.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PowerSeriesApproximationModMaximal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PowerSeriesApproximationModMaximal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:47.624435+00:00
-- url     : https://prove2.me/theorems/a9a34abc-b558-5930-9954-fcf3251ccc1d
-- title:
--   Power Series Approximation Mod Maximal
-- statement:
--   Definitions and structural lemmas for Power Series Approximation Mod Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PowerSeriesApproximationModMaximal.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_cd.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemSpanVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
section Abstract
variable {O R A : Type} [CommRing O] [IsDomain O] [CommRing R] [Algebra O R] [CommRing A] [Algebra O A]
def Appr (φ : R →ₐ[O] A) (J : Ideal A) (f : A) : Prop :=
  ∃ (a : R) (e : O), e ≠ 0 ∧ e • f - φ a ∈ J
end Abstract


