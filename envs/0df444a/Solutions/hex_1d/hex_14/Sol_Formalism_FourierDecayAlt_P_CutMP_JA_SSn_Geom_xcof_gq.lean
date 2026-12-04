-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.xcof_gq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:56:49.097281+00:00
-- url     : https://prove2.me/submissions/a757a8ed-4a5f-4b52-ad64-22c16b910c55

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_14.hex_49.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prod_erase_dq
import Theorems.hex_c6.hex_56.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_adj_zhat
import Theorems.hex_6b.hex_75.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hz' : inWb k r z') (c : Fin r → ℂ)
    (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    xcof k r z z' (bigCell k r c μ) = (∏ i, c i) • (bigCell k r c μ *ᵥ z') := by
  unfold xcof
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [adj_zhat z z' hz hz' c μ, if_pos rfl, prod_erase_dq, fv_last]
  · intro b _ hb
    rw [adj_zhat z z' hz hz' c μ, if_neg hb, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
