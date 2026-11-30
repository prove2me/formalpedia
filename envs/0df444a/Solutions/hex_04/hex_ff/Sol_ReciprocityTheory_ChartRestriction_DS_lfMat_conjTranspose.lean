-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMat_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:47:36.84098+00:00
-- url     : https://prove2.me/submissions/846fc42a-f5ac-4106-aa28-1d62ea1af617

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_bc.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_lfMatFull_conjTranspose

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
theorem _root_.solution (ε : Fin n → Bool) {a b : Fin n} (h : ε a = ε b) :
    lfMat ε b a = (lfMat ε a b)ᴴ := by
  ext T S
  simp only [lfMat, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  rw [lfMatFull_conjTranspose ε h, Matrix.conjTranspose_apply]
end ReciprocityTheory.ChartRestriction.DS
