-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.psiK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:28:54.912382+00:00
-- url     : https://prove2.me/submissions/9923e918-520b-47be-ac67-4eaada8ad52f

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_33.hex_6b.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_mem_Pol_map
import Theorems.hex_04.hex_05.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_psiO_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e4.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_Psi_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution (h3a : Formalism.MainNotions.PlaneGramData.PathColumnBasisAtRing O) {N r : ℕ} [NeZero r] {LL : Letters (Fin N)} {d : Fin N → ℕ}
    (x : Idx N r LL d) : Psi (KK O) x.1.1.mu x.1.2 ∈ Pol (KK O) r d ∧
      ∀ m, ∃ o : O, (Psi (KK O) x.1.1.mu x.1.2).coeff m = algebraMap O (KK O) o := by
  rw [← StandardMonomialSpace.Psi_map (algebraMap O (KK O))]
  exact ⟨(mem_Pol_map d _).2 (psiO_mem h3a x), fun m => ⟨_, coeff_map _ _ _⟩⟩
end Formalism.MainNotions.G.Joints.PlaneGramSpan
