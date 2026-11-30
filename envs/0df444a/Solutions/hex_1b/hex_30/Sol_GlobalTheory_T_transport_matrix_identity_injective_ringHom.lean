-- Prove2me | solution 1 for GlobalTheory.T.transport_matrix_identity_injective_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:03.9564+00:00
-- url     : https://prove2.me/submissions/a3cf7d74-52a8-4e10-b810-87288aab633a

import Mathlib
import Definitions.hex_7f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportMatrixIdentityInjectiveRingHom
import Mathlib
import Definitions.hex_b2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportMatrixIdentityInjectiveRingHomStatement
import Theorems.hex_00.hex_50.Thm_GlobalTheory_transport_matrix_identity_star_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L), Function.Injective ι → ∀ (d N q : ℕ) (p : Fin d → ℕ) (ξ s : R) (Qm Q₁ : Matrix (Fin d) (Fin d) L) (X B c V : Matrix (Fin d) (Fin d) R), ι s ^ N • Qm = (X * B).map ι → (∀ i j, ι ξ ^ q * Q₁ i j = ι (ξ ^ p j * V i j)) → Q₁ = Qm * c.map ι → ξ ^ q • (X * B * c) = s ^ N • (V * Matrix.diagonal (fun j => ξ ^ p j)) := by
  first | (exact @GlobalTheory.transport_matrix_identity_star_alg) | (exact GlobalTheory.transport_matrix_identity_star_alg) | (intros; apply GlobalTheory.transport_matrix_identity_star_alg  <;> assumption)
end _root_.GlobalTheory.T
