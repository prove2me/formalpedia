-- Prove2me | solution 1 for GlobalTheory.IndexTranspose.latOf_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:17:08.079071+00:00
-- url     : https://prove2.me/submissions/2a63f8ac-facb-499b-84d6-90ed39a78f63

import Mathlib
import Definitions.hex_98.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqMulDiagonal
import Definitions.hex_fb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexStandardLatticeTransposeInvDvr
import Theorems.hex_fb.hex_bd.Thm_GlobalTheory_IndexTranspose_mem_latOf
import Theorems.hex_31.hex_5e.Thm_GlobalTheory_IndexTranspose_map_mulVec_mem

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
theorem _root_.solution (N : Matrix (Fin r) (Fin r) O) (hN : IsUnit N.det) :
    latOf O (N.map (algebraMap O K)) = stdLat O K r := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_latOf.1 hv
    exact map_mulVec_mem N hw
  · intro v hv
    refine mem_latOf.2 ⟨(N⁻¹).map (algebraMap O K) *ᵥ v, map_mulVec_mem _ hv, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hN,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
end GlobalTheory.IndexTranspose
