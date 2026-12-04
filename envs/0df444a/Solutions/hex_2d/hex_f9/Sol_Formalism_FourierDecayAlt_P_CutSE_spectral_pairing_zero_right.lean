-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:40:06.590016+00:00
-- url     : https://prove2.me/submissions/e663c695-fa86-469e-9d19-78ae6543c2c9

import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Definitions.hex_d1.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLQOf
import Definitions.hex_a3.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDGqRes
import Definitions.hex_52.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPZeroR
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_70.hex_ea.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_gqDom
import Theorems.hex_97.hex_06.Thm_Formalism_FourierDecayAlt_P_CapelliUnderIntegral_glev0
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_e2.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_agree_sgs
import Theorems.hex_6a.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_QO_om_eq_sgs
import Theorems.hex_4f.hex_48.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_group_residue
import Theorems.hex_41.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsp_resG_congr
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSPZeroR := by
  intro k r Wp Wq _ _ _ _ _ _ D X Y hX hY hxy g hg
  obtain ⟨p, hp, hq, hge⟩ := Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO.om_eq_sgs D hg
  set q := Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO.qOf D.z D.z' g with hqdef
  have hgq := Formalism.FourierDecayAlt.P.BigCellHermitian.gqDom D hq
  obtain ⟨x, hxD, w, hw, hres⟩ := radial_group_residue k r Wp Wq D q hq
  have hxe : X (B.gq D q) = Y (B.gq D q) := by
    have e := rdsp_resG_congr X Y x (hxy x hxD)
    rw [hres X hX, hres Y hY] at e
    exact smul_right_injective _ hw e
  have hD : ∀ y ∈ JF.Om k r D.z D.z', y ∈ Q.Glev k r 0 ∩ JF.Om k r D.z D.z' := fun y hy =>
    ⟨Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hy.1, hy⟩
  have hNl : ∀ n ∈ Formalism.QuantumDeterminants.Nset k r, n ∈ Q.Nlev k r 0 := fun n hn => ⟨hn, Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hn.1⟩
  rw [hge]
  exact Formalism.FourierDecayAlt.P.CutMP.JA.LT.agree_sgs D X Y
    (fun y hy n hn => hX.2.1 y (hD y hy) n (hNl n hn))
    (fun y hy n hn => hX.2.2.1 y (hD y hy) n (hNl n hn))
    (fun y hy h hh h' hh' => hX.2.2.2 y (hD y hy) h hh h' hh')
    (fun y hy n hn => hY.2.1 y (hD y hy) n (hNl n hn))
    (fun y hy n hn => hY.2.2.1 y (hD y hy) n (hNl n hn))
    (fun y hy h hh h' hh' => hY.2.2.2 y (hD y hy) h hh h' hh')
    hp hgq hxe
end Formalism.FourierDecayAlt.P.CutSE
