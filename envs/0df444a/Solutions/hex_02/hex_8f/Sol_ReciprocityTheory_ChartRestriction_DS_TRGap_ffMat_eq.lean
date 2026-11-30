-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ffMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:56.996631+00:00
-- url     : https://prove2.me/submissions/78273632-d816-4dcc-9bcd-6628b49c6f6c

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Theorems.hex_e7.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_fockBasis_eq
import Theorems.hex_c8.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_single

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (S T : Finset (Fin (n * n))) :
    ffMat ε k S T = ∑ h : Fin T.card → Fin n × Fin n,
      (∏ i, adMat ε k (h i) (finProdFinEquiv.symm (T.orderEmbOfFin rfl i))) *
        (fockBasis n).repr (ExteriorAlgebra.ιMulti ℂ T.card (fun i => Pi.single (h i) (1 : ℂ))) S := by
  rw [ffMat, LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, fockBasis_eq, ff,
    ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, adPhys_single]
  have h := (ExteriorAlgebra.ιMulti ℂ T.card).toMultilinearMap.map_sum
    (fun i x => adMat ε k x (finProdFinEquiv.symm (T.orderEmbOfFin rfl i)) • Pi.single x (1 : ℂ))
  simp only [AlternatingMap.coe_multilinearMap] at h
  rw [h, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [AlternatingMap.map_smul_univ, map_smul, Finsupp.smul_apply, smul_eq_mul]
end ReciprocityTheory.ChartRestriction.DS.TRGap
