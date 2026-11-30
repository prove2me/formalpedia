-- Prove2me | solution 1 for GlobalTheory.T.morita_nonempty_equiv_of_local_quotient_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:07.768609+00:00
-- url     : https://prove2.me/submissions/82de9219-5cfc-45e4-a178-8cb4c2c3614f

import Mathlib
import Definitions.hex_43.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoritaNonemptyEquivOfLocalQuotientMatrix
import Mathlib
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoritaNonemptyEquivOfLocalQuotientMatrixStatement
import Theorems.hex_a3.hex_d0.Thm_GlobalTheory_MoritaLocal_morita_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R), IsLocalRing (R ⧸ I) → ∀ (m k : ℕ), 0 < m →
    ∀ (O : Type) [Ring O] [Algebra R O] (φ : O →ₐ[R] Matrix (Fin m) (Fin m) (R ⧸ I)), Function.Surjective φ →
    (∀ b, φ b = 0 → b ∈ I • (⊤ : Submodule R O)) →
    ∀ (M N : Type) [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower R O M]
      [AddCommGroup N] [Module O N] [Module R N] [IsScalarTower R O N],
    (M ≃ₗ[R] (Fin (m * k) → R ⧸ I)) → (N ≃ₗ[R] (Fin (m * k) → R ⧸ I)) → Nonempty (M ≃ₗ[O] N) := by
  first | (exact @GlobalTheory.MoritaLocal.morita_local) | (exact GlobalTheory.MoritaLocal.morita_local) | (intros; apply GlobalTheory.MoritaLocal.morita_local  <;> assumption)
end _root_.GlobalTheory.T
