-- Prove2me | solution 1 for GlobalTheory.LoopC.FrEqv.symm_mem_NLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:12:43.056003+00:00
-- url     : https://prove2.me/submissions/cd7563ec-ac66-44d4-9545-d8e6950a7251

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Theorems.hex_55.hex_32.Thm_GlobalTheory_LoopC_FrEqv_mem_gmap
import Theorems.hex_92.hex_2a.Thm_GlobalTheory_LoopC_FrEqv_aut_mem_iff
import Theorems.hex_19.hex_19.Thm_GlobalTheory_LoopC_FrEqv_Xflag_mono
import Theorems.hex_f7.hex_25.Thm_GlobalTheory_LoopC_FrEqv_X_le_orth
import Theorems.hex_e8.hex_e8.Thm_GlobalTheory_LoopC_FrEqv_symm_sub_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
  {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
namespace GlobalTheory.LoopC.FrEqv
theorem _root_.solution {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) : n.symm ∈ NLam Λ F := by
  refine ⟨⟨(Formalism.HermitianLatticesTheory.isom S.hT).inv_mem hn.1.1, ?_⟩,
    fun j => symm_sub_mem n (Xflag_mono j) (hn.2.1 j), symm_sub_mem n X_le_orth hn.2.2⟩
  ext x
  rw [mem_gmap, LinearEquiv.symm_symm]
  exact aut_mem_iff hn.1 x
end GlobalTheory.LoopC.FrEqv
