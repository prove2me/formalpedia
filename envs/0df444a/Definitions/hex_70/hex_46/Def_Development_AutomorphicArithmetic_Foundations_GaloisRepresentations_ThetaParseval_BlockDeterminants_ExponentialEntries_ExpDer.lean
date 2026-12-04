-- Prove2me | Definitions.hex_70.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpDer
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpDer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:59:53.859578+00:00
-- url     : https://prove2.me/theorems/7046e124-d5bc-5e87-9dd9-2c7f904f588a
-- title:
--   Exp Der
-- statement:
--   Definitions and structural lemmas for Exp Der, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RealLift
noncomputable section
namespace UpperTheory.TP.RP.Der
variable {R : Type} [CommRing R] [Algebra ℂ R]
def Good (D : Derivation ℂ R R) (P u : R) : Prop :=
  (∃ N : Submodule ℂ R, FiniteDimensional ℂ N ∧ P ∈ N ∧ ∀ y ∈ N, D y ∈ N) ∧
    ∀ l : R →ₗ[ℂ] ℂ, HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * l ((D.toLinearMap ^ n) P)) (l u)
section Mat
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end Mat
end UpperTheory.TP.RP.Der


