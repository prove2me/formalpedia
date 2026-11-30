-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_nonW_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:12.771813+00:00
-- url     : https://prove2.me/submissions/8e3d98f3-22db-420f-a0df-e64aebeb95ff

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_06.hex_8d.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_surj
import Theorems.hex_4a.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_nonW_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j : ℤ) :
    nonW F j = (univ.filter fun i : Fin (Mj F j) => ¬ F.IsW j (eL F j i)).image (eL F j) := by
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    have hx' := hx
    unfold nonW at hx'
    rw [Finset.mem_filter] at hx'
    obtain ⟨a, ha⟩ := dv_eL_surj F j x hx'.1
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ha]; exact hx'.2⟩, ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact dv_nonW_of j a (Finset.mem_filter.1 ha).2
end Formalism.MainNotions.G.symbolGeneratorData
