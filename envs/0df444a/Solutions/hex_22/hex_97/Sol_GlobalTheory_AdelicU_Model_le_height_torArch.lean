-- Prove2me | solution 1 for GlobalTheory.AdelicU.Model.le_height_torArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:12.409958+00:00
-- url     : https://prove2.me/submissions/7c299162-563c-40ad-9644-1af98002d414

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
import Theorems.hex_dd.hex_cf.Thm_GlobalTheory_AdelicU_Model_entry_le_opNorm
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_AdelicU_height_embArch
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Model
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
namespace GlobalTheory.AdelicU.Model
theorem _root_.solution {w : InfinitePlace F} (a : w.Completionˣ) :
    ‖(a : w.Completion)‖₊ ≤ height σ (hyp E) (embArch σ (hyp E) w (torArch σ a)) := by
  rw [height_embArch]
  obtain ⟨τ⟩ : Nonempty (EmbOver E w) := inferInstance
  refine le_trans ?_ (le_htOf _ _)
  refine le_trans ?_ ((normInf_le_iff F w).1 le_rfl τ)
  refine le_trans (le_of_eq ?_) (entry_le_opNorm _ 0 0)
  change _ = ‖infEmb τ ((a : w.Completion) ⊗ₜ[F] (1 : E))‖₊
  rw [infEmb_tmul, map_one, mul_one]
  exact NNReal.eq ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _).symm
end GlobalTheory.AdelicU.Model
