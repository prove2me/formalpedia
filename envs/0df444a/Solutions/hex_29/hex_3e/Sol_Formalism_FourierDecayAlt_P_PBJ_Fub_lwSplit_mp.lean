-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.lwSplit_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:10.893004+00:00
-- url     : https://prove2.me/submissions/584ae704-94db-426c-9793-a81dec0001a3

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_a3.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_curry_mp
import Theorems.hex_52.hex_19.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_reindex_mp
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution : MeasurePreserving (lwSplit σh σb) volume ((volume.prod volume).prod volume) := by
  have h1 := Dx2.SL.reindex_mp (X := ℂ) (lwEquiv σh σb).symm
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (U.LW σh ⊕ (Fin s × Fin p)) ⊕ U.LW σb => (volume : Measure ℂ))
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : U.LW σh ⊕ (Fin s × Fin p) => (volume : Measure ℂ))
  have h4 : MeasurePreserving (MeasurableEquiv.prodCongr ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.curry (Fin s) (Fin p) ℂ)))
      (MeasurableEquiv.refl (U.LW σb → ℂ)))
      ((Measure.pi fun _ : U.LW σh ⊕ (Fin s × Fin p) => (volume : Measure ℂ)).prod
        (Measure.pi fun _ : U.LW σb => (volume : Measure ℂ)))
      ((volume.prod volume).prod volume) :=
    (((MeasurePreserving.id _).prod (Dx2.SL.curry_mp (Fin s) (Fin p))).comp h3).prod (MeasurePreserving.id _)
  exact h4.comp (h2.comp h1)
end Formalism.FourierDecayAlt.P.PBJ.Fub
