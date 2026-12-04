-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.levA_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:05.99785+00:00
-- url     : https://prove2.me/submissions/97875e32-b4e4-4af6-81d6-32612d133407

import Definitions.hex_a3.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
import Definitions.hex_06.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevAInv
import Theorems.hex_30.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_inv
import Theorems.hex_92.hex_9b.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_inv
import Theorems.hex_db.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_castM_inv__e128008b87d6
import Theorems.hex_d6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ThFin_lev_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (ρ : ℕ) {h : B.Mat k ρ} (hh : IsUnit h.det) :
    (D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ h))⁻¹ = D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ h⁻¹) := by
  rw [← castM_inv', LongWeylElement.lev_inv _ hh]
end Formalism.FourierDecayAlt.P.PBH
