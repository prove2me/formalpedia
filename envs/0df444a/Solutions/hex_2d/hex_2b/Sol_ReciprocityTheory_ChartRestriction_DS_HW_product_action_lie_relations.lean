-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.product_action_lie_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:57:06.581925+00:00
-- url     : https://prove2.me/submissions/c9d57489-ded9-4ff9-a91b-f94c69bb217d

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
import Theorems.hex_62.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_HW_product_action_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {E : Fin n → Fin n → Module.End ℂ P} {F : Fin n → Fin n → Module.End ℂ M}
    (hE : KRel ε E) (hF : KRel ε F) : KRel ε (prodEndomorphismFamily E F) := by
  intro a b c d h1 h2
  apply LinearMap.ext
  intro y
  have hE' := LinearMap.congr_fun (hE a b c d h1 h2) y.1
  have hF' := LinearMap.congr_fun (hF a b c d h1 h2) y.2
  refine Prod.ext ?_ ?_
  · split_ifs at hE' ⊢ <;> simpa [product_action_apply] using hE'
  · split_ifs at hF' ⊢ <;> simpa [product_action_apply] using hF'
end ReciprocityTheory.ChartRestriction.DS.HW
