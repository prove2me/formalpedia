-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfLift_diagE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:17:26.990006+00:00
-- url     : https://prove2.me/submissions/b8276eb0-acbe-49c3-85e9-fd12dc098e40

import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_a8.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockE
import Theorems.hex_a7.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_lf_diagE_tensor
import Theorems.hex_17.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_basis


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ N) (a b : Fin n)
    (x : LfIdx ε → N) :
    diagE ε (eT E) cpT cmT a b (lfLift ε x) =
      lfLift ε (fun T => E a b (x T) + ∑ S, lfMat ε a b T S • x S) := by
  rw [lf_diagE_tensor, LinearMap.add_apply]
  unfold lfLift
  rw [map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  simp only [lfMat_basis, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  simp only [TensorProduct.add_tmul, Finset.sum_add_distrib, TensorProduct.sum_tmul,
    ← TensorProduct.smul_tmul']
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun S T => lfMat ε a b T S • (x S ⊗ₜ[ℂ] fockBasis n T.1))]
end ReciprocityTheory.ChartRestriction.DS
