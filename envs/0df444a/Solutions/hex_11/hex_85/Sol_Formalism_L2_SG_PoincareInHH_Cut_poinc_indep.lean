-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.poinc_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:54.627794+00:00
-- url     : https://prove2.me/submissions/47dd35fe-10dc-469a-b40e-795178ca7b59

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Theorems.hex_b8.hex_e1.Thm_Formalism_L2_SG_PoincareInHH_Cut_transversal_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {G : Type*} [Group G]
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (Γ S : Subgroup G) (D D' : Set G)
    (hD : FoldBound.IsRightTransversal Γ S D) (hD' : FoldBound.IsRightTransversal Γ S D')
    (Ph : G → ℂ) (hinv : ∀ s ∈ S, ∀ y, Ph (s * y) = Ph y) :
    PoincareSeriesSquareIntegrable.poinc D Ph = PoincareSeriesSquareIntegrable.poinc D' Ph := by
  funext x
  obtain ⟨e, he⟩ := transversal_bij Γ S D D' hD hD'
  unfold PoincareSeriesSquareIntegrable.poinc
  rw [← e.tsum_eq]
  congr 1
  funext δ
  obtain ⟨s, hs, hδ⟩ := he δ
  rw [hδ, mul_assoc, hinv s hs]
end Formalism.L2.SG.PoincareInHH.Cut
