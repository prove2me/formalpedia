-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG__e1331cbdbd56
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:30.228876+00:00
-- url     : https://prove2.me/submissions/7252b88e-82e7-4cfd-8b1f-1081e61262ef

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_51.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_omS_pd
import Theorems.hex_66.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_omS_sq
import Theorems.hex_a7.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_geG_sub
import Theorems.hex_0e.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_unitH
import Theorems.hex_25.hex_c2.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_congr
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_ca.hex_44.Thm_Formalism_QuantumDeterminants_hermitian_pos_facts_hold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace S7
variable {k r : ℕ}
private theorem inv_eq_Hpk_mul_conjTranspose_mul_Hpk_of_mem_GV {g : Mat k r} (hg : g ∈ GV k r) : g⁻¹ = Hpk k r * gᴴ * Hpk k r := by
  have hH : Hpk k r * Hpk k r = 1 := (Formalism.QuantumDeterminants.hermitian_pos_facts_hold k r).2.1
  have hg' : gᴴ * Hpk k r * g = Hpk k r := hg
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ (Hpk k r) g, hg', hH]
end S7
namespace S7
end S7
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
end

set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution (h6 : UBLInvSqrt) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) : UBL (nuG' z z') (geG k r z z' ε) n (r + 1) (2 * (r + 1)) := by
  have hT : 0 < Tz k r z' := hz'.2
  have key : UBL (fun g => unitH k r (PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g)) (geG k r z z' ε) n (r + 1) (2 * (r + 1)) := by
    refine ubl_unitH h6 (geG_sub z z' ε) (fun g => PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g) (fun i => omS_pd z z' i)
      (c := ε / Tz k r z') (div_pos hε hT) (fun g hg => ?_) n
    show ε / Tz k r z' ≤ (herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g) (PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g)).re
    rw [omS_sq hz hz' hg.1, Complex.ofReal_re]
    have hT0 : 0 ≤ Tz k r z' := hT.le
    have hG : ε ≤ Gf k r z z' g := hg.2
    gcongr
  refine ubl_congr isOpen_univ (Set.subset_univ _) (geG_sub z z' ε) (fun g hg _ => ?_) key
  show unitH k r (PI.UnitaryGroupMassFormula.GsFr.omW' k r z z' g) = unitH k r (PI.UnitaryGroupMassFormula.GsFr.omS k r z z' g)
  congr 1
  show PI.UnitaryGroupMassFormula.GsFr.prW k r z' (g⁻¹ *ᵥ PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g) =
    PI.UnitaryGroupMassFormula.GsFr.prW k r z' ((Hpk k r * gᴴ * Hpk k r) *ᵥ PI.UnitaryGroupMassFormula.GsFr.xcofL k r z z' g)
  rw [inv_eq_Hpk_mul_conjTranspose_mul_Hpk_of_mem_GV hg]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
