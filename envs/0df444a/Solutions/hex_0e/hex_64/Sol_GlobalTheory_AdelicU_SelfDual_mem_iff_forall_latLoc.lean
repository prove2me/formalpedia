-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.mem_iff_forall_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:00:30.9189+00:00
-- url     : https://prove2.me/submissions/526c16dc-de09-40a4-a788-d28bdfca45a6

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_9a.hex_ec.Thm_GlobalTheory_AdelicU_SelfDual_mem_range_of_forall_intLoc
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_AdelicU_SelfDual_mem_iff_of_frame
import Theorems.hex_4b.hex_c4.Thm_GlobalTheory_AdelicU_SelfDual_mem_latLoc_iff_of_frame
import Theorems.hex_06.hex_00.Thm_GlobalTheory_AdelicU_SelfDual_map_mulVec_inclR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution (hL : Submodule.IsLattice E L) (y : Fin n → E) :
    y ∈ L ↔ ∀ v : HeightOneSpectrum (𝓞 F), (fun i => inclR (Fv F v) (y i)) ∈ latLoc F L v := by
  refine ⟨fun hy v => tmul_mem_latLoc (one_mem _) hy, fun h => ?_⟩
  obtain ⟨k, S, Φ, h1, hS, hΦ⟩ := exists_frame L hL
  refine (mem_iff_of_frame h1 hS hΦ y).2 fun j => mem_range_of_forall_intLoc (F := F) fun v => ?_
  rw [← map_mulVec_inclR]
  exact (mem_latLoc_iff_of_frame h1 hS hΦ v _).1 (h v) j
end GlobalTheory.AdelicU.SelfDual
