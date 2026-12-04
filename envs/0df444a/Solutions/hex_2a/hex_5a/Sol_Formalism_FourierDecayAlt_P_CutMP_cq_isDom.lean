-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.cq_isDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:42.184802+00:00
-- url     : https://prove2.me/submissions/8b8ad13c-5408-46ee-98fa-0f3c6c4a695c

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_20.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPConseq
import Theorems.hex_90.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mono
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_eb.hex_c5.Thm_Formalism_FourierDecayAlt_P_Qx3_uw_glev
import Theorems.hex_74.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_comm
import Theorems.hex_cc.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_glev
import Theorems.hex_6c.hex_8a.Thm_Formalism_FourierDecayAlt_P_Qx4_glev_mul
import Theorems.hex_b0.hex_de.Thm_Formalism_FourierDecayAlt_P_Qx4_uw_glev
import Theorems.hex_e8.hex_7e.Thm_Formalism_FourierDecayAlt_Q_EabLie_glev_mul
import Theorems.hex_2e.hex_b8.Thm_Formalism_FourierDecayAlt_Q_TPresLie_glev_mul
import Theorems.hex_52.hex_4e.Thm_QmCapCommW_glev_mul
import Theorems.hex_d4.hex_d7.Thm_QnRdSkewW_glev_mul
import Theorems.hex_30.hex_7f.Thm_QnYLeibnizW_glev_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {D : Set (Q.Mx k r)}
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hD : Q.IsDom k r z z' 0 D) {c : Fin r → ℂ} (hc : c ∈ OmX r) :
    Q.IsDom k r z z' (Fin.last r) {g | Q.wCell k r (Fin.last r) c * g ∈ D} := by
  refine ⟨hD.1.preimage (continuous_const.matrix_mul continuous_id), ?_⟩
  rintro g ⟨hgG, hgD⟩ s ⟨h, hh, m, hm, rfl⟩ s' ⟨h', hh', m', hm', rfl⟩
  have hhm : h * m ∈ Q.Glev k r (Fin.last r) :=
    Formalism.FourierDecayAlt.P.Qx3.glev_mul (Formalism.FourierDecayAlt.P.Qx3.uw_glev _ hh) hm.2
  have hcomm : Q.wCell k r (Fin.last r) c * (h * m) = (h * m) * Q.wCell k r (Fin.last r) c :=
    Formalism.FourierDecayAlt.P.Qx3.wlist_comm (Fin.last r) c _ (fun a _ => a.isLt) hhm
  have hwg : Q.wCell k r (Fin.last r) c * g ∈ Q.Glev k r 0 :=
    Formalism.FourierDecayAlt.P.Qx3.glev_mul (Formalism.FourierDecayAlt.P.Qx3.wlist_glev hc _)
      (Formalism.FourierDecayAlt.P.Qx3.glev_mono (Fin.zero_le _) hgG)
  have e : Q.wCell k r (Fin.last r) c * (h * m * g * (h' * m')) =
      h * m * (Q.wCell k r (Fin.last r) c * g) * (h' * m') := by
    rw [← Matrix.mul_assoc (Q.wCell k r (Fin.last r) c), ← Matrix.mul_assoc (Q.wCell k r (Fin.last r) c),
      hcomm, Matrix.mul_assoc (h * m)]
  show Q.wCell k r (Fin.last r) c * (h * m * g * (h' * m')) ∈ D
  rw [e]
  exact hD.2 _ ⟨hwg, hgD⟩ _ ⟨h, hh, m, ⟨hm.1, Formalism.FourierDecayAlt.P.Qx3.glev_mono (Fin.zero_le _) hm.2⟩, rfl⟩ _
    ⟨h', hh', m', ⟨hm'.1, Formalism.FourierDecayAlt.P.Qx3.glev_mono (Fin.zero_le _) hm'.2⟩, rfl⟩
end Formalism.FourierDecayAlt.P.CutMP
