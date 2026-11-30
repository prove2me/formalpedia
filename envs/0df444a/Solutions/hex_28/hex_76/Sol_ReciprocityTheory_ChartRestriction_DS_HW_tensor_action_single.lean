-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:58.486974+00:00
-- url     : https://prove2.me/submissions/bbb3db40-97c4-4ad8-a84d-272967100c16

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
section Shift
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end Shift
section Dual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Dual
section Tens
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
private lemma tensAct_apply_eq_add_sum_smul (A : Fin n → Fin n → Module.End ℂ V) (D : Fin n → Fin n → Matrix ι ι ℂ)
    (a b : Fin n) (x : PiLp 2 (fun _ : ι => V)) (i : ι) :
    tensAct A D a b x i = A a b (x i) + ∑ j, D a b i j • x j := by
  simp [tensAct, LinearMap.pi_apply]
end Tens
end ReciprocityTheory.ChartRestriction.DS.HW
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution [DecidableEq ι] (A : Fin n → Fin n → Module.End ℂ V) (G : Fin n → Fin n → Matrix ι ι ℂ)
    (a b : Fin n) {p : V} {c : ℂ} (hc : A a b p = c • p) (i : ι) :
    tensAct A (matrixFamilyDual G) a b (WithLp.toLp 2 (Pi.single i p) : PiLp 2 (fun _ : ι => V)) =
      c • (WithLp.toLp 2 (Pi.single i p) : PiLp 2 (fun _ : ι => V)) -
        ∑ j, G a b i j • (WithLp.toLp 2 (Pi.single j p) : PiLp 2 (fun _ : ι => V)) := by
  refine PiLp.ext fun k => ?_
  rw [tensAct_apply_eq_add_sum_smul]
  by_cases hk : k = i
  · subst hk
    simp [matrixFamilyDual, Pi.single_apply, hc, sub_eq_add_neg, Finset.sum_ite_eq', Finset.smul_sum]
  · simp [matrixFamilyDual, Pi.single_apply, hk, sub_eq_add_neg, Finset.sum_ite_eq', Finset.smul_sum]
end ReciprocityTheory.ChartRestriction.DS.HW
