-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.rowIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:46:35.049978+00:00
-- url     : https://prove2.me/submissions/04306ede-94d8-48f8-8d7d-95591ca81f5b

import Definitions.hex_5e.hex_64.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Cocycles1MapOfEquivariant
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_93.hex_cc.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_RowCol
import Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatRowIm := by
  intro O Dw T₁ T₂ _ _ _ _ _ _ ρ₁ ρ₂ π hπ C₁ Hf₁ Fs hFun hC
  refine ⟨?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hC y hy
    refine ⟨(a : Dw → T₁), a.2, ha, ?_⟩
    have hm : (fun g => π ((a : Dw → T₁) g)) ∈ coZ1s ρ₂ := (cocycles1MapOfEquivariant ρ₁ ρ₂ π hπ a).2
    unfold clsOf
    rw [dif_pos hm]
    rfl
  · rintro x ⟨y, hy, rfl⟩
    exact hFun y hy
end Formalism.RepresentationBoundsCohomology.JL
