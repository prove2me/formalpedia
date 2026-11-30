-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:43.543317+00:00
-- url     : https://prove2.me/submissions/fedbd401-9dfb-4269-84c1-fbeff04c2fe0

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Theorems.hex_e7.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_fockBasis_eq
import Theorems.hex_1d.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_diag_single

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
theorem _root_.solution (s : Fin n → ℂ) (S : Finset (Fin (n * n))) :
    ff ε (Matrix.diagonal s) (fockBasis n S) =
      (∏ m ∈ S, modeChar ε s (finProdFinEquiv.symm m)) • fockBasis n S := by
  rw [fockBasis_eq, ff, ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, adPhys_diag_single]
  rw [AlternatingMap.map_smul_univ]
  congr 1
  conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl]
  rw [Finset.prod_map]
  rfl
end ReciprocityTheory.ChartRestriction.DS.TRGap
