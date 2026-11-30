-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMat_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:07:46.095413+00:00
-- url     : https://prove2.me/submissions/18ca70ff-e3cd-4683-96b1-431bc57cf75e

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_68.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_lfMatFull_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (a b : Fin n) (S : LfIdx ε) :
    sgE ε cpFock cmFock a b (fockBasis n S.1) = ∑ T : LfIdx ε, lfMat ε a b T S • fockBasis n T.1 := by
  have key : sgE ε cpFock cmFock a b (fockBasis n S.1) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n * n)) => T ⊆ lfPhysModes ε),
        (fockBasis n).repr (sgE ε cpFock cmFock a b (fockBasis n S.1)) T • fockBasis n T := by
    conv_lhs => rw [← (fockBasis n).sum_repr (sgE ε cpFock cmFock a b (fockBasis n S.1))]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro T _ hT
    have hT' : ¬ T ⊆ lfPhysModes ε := by simpa using hT
    have h0 := lfMatFull_eq_zero ε a b S.2 hT'
    rw [lfMatFull, LinearMap.toMatrix_apply] at h0
    rw [h0, zero_smul]
  rw [key, Finset.sum_subtype (p := fun T : Finset (Fin (n * n)) => T ⊆ lfPhysModes ε) _ (fun T => by simp)]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [lfMat, lfMatFull, Matrix.submatrix_apply, LinearMap.toMatrix_apply]
end ReciprocityTheory.ChartRestriction.DS
