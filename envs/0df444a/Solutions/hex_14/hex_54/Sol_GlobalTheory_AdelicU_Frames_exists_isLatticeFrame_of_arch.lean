-- Prove2me | solution 1 for GlobalTheory.AdelicU.Frames.exists_isLatticeFrame_of_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:50:52.974022+00:00
-- url     : https://prove2.me/submissions/23ee2084-61c3-451e-a360-bd1f4d1be64e

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Theorems.hex_5c.hex_c4.Thm_GlobalTheory_AdelicU_Frames_exists_GL_of_components
import Theorems.hex_60.hex_88.Thm_GlobalTheory_AdelicU_Frames_frame_of_rational
import Theorems.hex_7d.hex_95.Thm_GlobalTheory_AdelicU_Frames_exists_rational_frame
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_AdelicU_Frames_exists_finset_latLoc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.AdelicU.Frames
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L]
    (c : ∀ w : InfinitePlace F, GL (Fin n) (w.Completion ⊗[F] E)) :
    ∃ a : GL (Fin n) (AF F ⊗[F] E), IsLatticeFrame L a ∧ ∀ w, bc (compInf F E w) a = c w := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_latLoc_eq (F := F) L
  choose P h1 h2 using exists_rational_frame (F := F) L
  obtain ⟨a, ha, hc⟩ := exists_GL_of_components S (fun v => if v ∈ S then bc (inclR (Fv F v)) (P v) else 1)
    (fun v hv => if_neg hv) c
  refine ⟨a, fun v y => ?_, hc⟩
  rw [ha v]
  by_cases hv : v ∈ S
  · rw [if_pos hv]; exact frame_of_rational _ (h1 v) (h2 v) y
  · rw [if_neg hv, Units.val_one, Matrix.one_mulVec]; exact hS v hv y
end GlobalTheory.AdelicU.Frames
