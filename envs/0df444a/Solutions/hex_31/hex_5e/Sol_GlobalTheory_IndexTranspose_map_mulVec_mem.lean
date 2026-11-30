-- Prove2me | solution 1 for GlobalTheory.IndexTranspose.map_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:58.402446+00:00
-- url     : https://prove2.me/submissions/3c7b40c6-696b-4de2-ba23-1e81e3bd6a25

import Mathlib
import Definitions.hex_98.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqMulDiagonal
import Definitions.hex_fb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexStandardLatticeTransposeInvDvr
import Theorems.hex_61.hex_12.Thm_GlobalTheory_IndexTranspose_mem_stdLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.IndexTranspose
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
namespace GlobalTheory.IndexTranspose
theorem _root_.solution (N : Matrix (Fin r) (Fin r) O) {v : Fin r → K} (hv : v ∈ stdLat O K r) :
    (N.map (algebraMap O K)) *ᵥ v ∈ stdLat O K r := by
  obtain ⟨w, rfl⟩ := mem_stdLat.1 hv
  refine mem_stdLat.2 ⟨N *ᵥ w, funext fun i => ?_⟩
  exact (RingHom.map_mulVec (algebraMap O K) N w i).symm
end GlobalTheory.IndexTranspose
