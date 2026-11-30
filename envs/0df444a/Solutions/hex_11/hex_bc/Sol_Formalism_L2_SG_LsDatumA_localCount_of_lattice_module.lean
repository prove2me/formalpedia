-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.localCount_of_lattice_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:02.508756+00:00
-- url     : https://prove2.me/submissions/313d7796-bc05-424f-b5f0-331125ef1c58

import Mathlib
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_81.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAT
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (M : Model F E) (r n : ℕ) (hL : LatSide M r n) (h0 : ModSide0 M r n M.split.isSome)
    (hU : ModSideU M r n M.split.isSome) : Formalism.MainNotions.ThinScalesBound.FamilyLocalModel M r n := by
  intro V _ _ H hn t₁ hg f₂ f₂' φ φ' hF hF' hI hs hs' S P₁ P₂
  have hT : LocalCountHypotheses H t₁ f₂ f₂' φ φ' := ⟨hg, hF, hF', hI, hs, hs'⟩
  have hLat := hL V H hn t₁ f₂ f₂' φ φ' hT
  refine ⟨fun hD Z₁ Z₂ h₁ h₂ => ?_, fun hD Y₁ Y₂ be₁ be₂ al₁ al₂ hY hba => ?_⟩
  · exact hLat.trans (h0 rfl V H hn t₁ f₂ f₂' φ φ' hT hD Z₁ Z₂ h₁ h₂)
  · exact hLat.trans (hU rfl V H hn t₁ f₂ f₂' φ φ' hT hD Y₁ Y₂ be₁ be₂ al₁ al₂ hY hba)
end Formalism.L2.SG.LsDatumA
