-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.Sig.ker_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:43:27.335273+00:00
-- url     : https://prove2.me/submissions/fa142ffd-5a32-4f40-9795-8abbf7c4a3d8

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2a.hex_3f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PosMkIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I : Type} (ι : I → I) (T : I → Module.End ℂ W)
variable {ι T}
namespace CompanionTheory.RgGu.NR.Sig
theorem _root_.solution (hsim : ∀ U : Submodule ℂ W, (∀ i, ∀ w ∈ U, T i w ∈ U) → U = ⊥ ∨ U = ⊤) (B : Sq W) (hB : B ≠ 0)
    (hinv : Inv ι T B) : LinearMap.ker B = ⊥ := by
  have hst : ∀ i, ∀ w ∈ LinearMap.ker B, T i w ∈ LinearMap.ker B := by
    intro i w hw
    rw [LinearMap.mem_ker] at hw ⊢
    ext u
    rw [hinv, hw]
    rfl
  rcases hsim (LinearMap.ker B) hst with h | h
  · exact h
  · exact absurd (LinearMap.ker_eq_top.1 h) hB
end CompanionTheory.RgGu.NR.Sig
