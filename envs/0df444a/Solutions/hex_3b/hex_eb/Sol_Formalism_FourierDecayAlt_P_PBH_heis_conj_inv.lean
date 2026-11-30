-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.heis_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:24.72616+00:00
-- url     : https://prove2.me/submissions/ef274bf7-ac34-4d5c-9325-6e72524194fd

import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_9d.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisMeasConjInv
import Theorems.hex_30.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_inv
import Theorems.hex_3f.hex_78.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_inv
import Theorems.hex_cd.hex_c7.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_unit
import Theorems.hex_92.hex_9b.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_inv
import Theorems.hex_f7.hex_09.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_unit
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_49.hex_da.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_det
import Theorems.hex_96.hex_f7.Thm_Formalism_FourierDecayAlt_P_heisenberg_conjugation_by_levi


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
theorem _root_.solution (ρ : ℕ) {g : B.Mat k ρ} (hg : g ∈ B.GV k ρ) (x : B2.HPar k ρ) :
    (ιLev k 1 ρ g)⁻¹ * B2.heis0 k ρ x * ιLev k 1 ρ g = B2.heis0 k ρ (g⁻¹ *ᵥ x.1, x.2) := by
  have hu : IsUnit g.det := HermitianFormFactor.UH_unit (Ux3.hpk_det k ρ) hg
  have hgi : g⁻¹ ∈ B.GV k ρ := HermitianFormFactor.UH_inv (Ux3.hpk_det k ρ) hg
  have h := Formalism.FourierDecayAlt.P.heisenberg_conjugation_by_levi k ρ g⁻¹ hgi x
  rwa [LongWeylElement.lev_inv _ hu, Matrix.nonsing_inv_nonsing_inv _ (LongWeylElement.lev_unit _ hu)] at h
end Formalism.FourierDecayAlt.P.PBH
