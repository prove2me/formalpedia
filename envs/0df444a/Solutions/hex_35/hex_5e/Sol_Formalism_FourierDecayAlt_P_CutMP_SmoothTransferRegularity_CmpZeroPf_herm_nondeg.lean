-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf.herm_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:28:27.088944+00:00
-- url     : https://prove2.me/submissions/3d835deb-9c22-4b61-bc2f-c9277f9c4e6d

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
import Theorems.hex_8d.hex_18.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_bvec
import Theorems.hex_2c.hex_e0.Thm_Formalism_FourierDecayAlt_P_B2x9_S1_herm_bvec
import Theorems.hex_f7.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_bvec
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_be.hex_87.Thm_Formalism_QuantumDeterminants_GBasic_herm_bvec
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_56.hex_58.Thm_PI_IsotropicReflections_herm_bvec
import Theorems.hex_38.hex_7f.Thm_PI_StabPairsW_herm_bvec
import Theorems.hex_81.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_herm_bvec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
theorem _root_.solution (x : Fin (2 * r + k + 1) → ℂ) (h : ∀ u, herm (Hpk k r) x u = 0) : x = 0 := by
  have hH : Hpk k r *ᵥ x = 0 := by
    funext i
    rw [← JfS.Sym.herm_bvec]
    exact h _
  have h2 := (hpkFacts k r).2.1
  calc x = (Hpk k r * Hpk k r) *ᵥ x := by rw [h2, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hH, mulVec_zero]
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
