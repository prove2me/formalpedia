-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.dualFunctional_lowestWeight_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:23.142013+00:00
-- url     : https://prove2.me/submissions/535b077b-c777-460d-bfc1-d82969afb14a

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
import Theorems.hex_3c.hex_0b.Thm_Formalism_MainNotions_G_ColumnFamilies_highestWeightSpace_eq_span_highestWeightVector
import Theorems.hex_9c.hex_7a.Thm_Formalism_MainNotions_G_ColumnFamilies_contragredientIrreducible_generated
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_94.hex_15.Thm_Formalism_MainNotions_G_ColumnFamilies_dual_weightVector_apply_eq_zero_of_ne_neg
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : DualFunctionalInjectiveOnLowestWeightSpace := by
  intro p _ O _ _ _ _ S n V _ _ _ _ E mu v v' hI hv'
  have hcz : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  have hI' := contragredientIrreducible_generated D p O S n V E mu v v' hI hv'
  have hdw : dualWt mu = -lowWt mu := rfl
  constructor
  · intro x hx hvx
    rw [← Module.forall_dual_apply_eq_zero_iff (KK O) x]
    intro φ
    have hφ : φ ∈ ⨆ nu : Fin n → ℤ, weightSp (dualOps E) nu := hI'.1.2.2 ▸ Submodule.mem_top
    induction hφ using Submodule.iSup_induction' with
    | mem nu ψ hψ =>
      by_cases hnu : nu = dualWt mu
      · subst hnu
        obtain ⟨c, rfl⟩ := highestWeightSpace_eq_span_highestWeightVector hI' hψ
        rw [LinearMap.smul_apply, hvx, smul_zero]
      · exact dual_weightVector_apply_eq_zero_of_ne_neg E hψ hx (fun h => hnu (h.trans hdw.symm))
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
  · intro nu hnu x hx
    refine dual_weightVector_apply_eq_zero_of_ne_neg E hv'.2.1 hx (fun h => hnu ?_)
    have : -lowWt mu = -nu := hdw.symm.trans h
    exact (neg_injective this).symm
end Formalism.MainNotions.G.ColumnFamilies
