-- Prove2me | Definitions.hex_fa.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ThickOfDer
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ThickOfDer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:26.723684+00:00
-- url     : https://prove2.me/theorems/faa26a10-ead8-56dc-b23b-8c08e0fe5e94
-- title:
--   Thick Of Der
-- statement:
--   Definitions and structural lemmas for Thick Of Der, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ThickOfDer.lean

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_34.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanOfVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
section Th
variable {R Q : Type} [CommRing R] [CommRing Q] (π : R →+* Q) (D : R →+ Q)
def th (a : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) Q :=
  !![π (a 0 0), D (a 0 1), π (a 0 2); 0, π (a 1 1), 0; π (a 2 0), D (a 2 1), π (a 2 2)]
def Ev (a : Matrix (Fin 3) (Fin 3) R) : Prop :=
  (π (a 0 1) = 0 ∧ π (a 1 0) = 0 ∧ π (a 1 2) = 0 ∧ π (a 2 1) = 0) ∧
    D (a 0 0) = 0 ∧ D (a 0 2) = 0 ∧ D (a 1 1) = 0 ∧ D (a 2 0) = 0 ∧ D (a 2 2) = 0
variable {π D} (hD : ∀ x y, D (x * y) = π x * D y + π y * D x)
include hD
end Th


