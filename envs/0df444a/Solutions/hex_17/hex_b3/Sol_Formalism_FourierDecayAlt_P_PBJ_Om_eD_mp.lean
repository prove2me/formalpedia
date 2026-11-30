-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.eD_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:00.963784+00:00
-- url     : https://prove2.me/submissions/024904f3-7f74-4363-a283-02a33cf05992

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_4b.hex_9a.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_shearU_mp
import Theorems.hex_ae.hex_2f.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_assoc_mp
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution (n : ℕ) : MeasurePreserving (eD n) volume (volume.prod (volume.prod volume)) := by
  have s1 : SigmaFinite (volume : Measure (Fin 1 → Fin n → ℂ)) := inferInstance
  have s2 : SigmaFinite (volume : Measure (Fin n → Fin 1 → ℂ)) := inferInstance
  have s3 : SigmaFinite (volume : Measure (G.UT n → ℂ)) := inferInstance
  have h1 := Dx2.SL.assoc_mp (volume : Measure (Fin 1 → Fin n → ℂ)) (volume : Measure (Fin n → Fin 1 → ℂ))
    (volume : Measure (G.UT n → ℂ))
  have h2 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin 1 → Fin n → ℂ))
      (MeasurableEquiv.prodComm : (Fin n → Fin 1 → ℂ) × (G.UT n → ℂ) ≃ᵐ _))
      ((volume : Measure (Fin 1 → Fin n → ℂ)).prod ((volume : Measure (Fin n → Fin 1 → ℂ)).prod volume))
      ((volume : Measure (Fin 1 → Fin n → ℂ)).prod ((volume : Measure (G.UT n → ℂ)).prod volume)) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap)
  have h3a : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Fin n → ℂ)) volume volume := by
    rw [volume_pi]; exact measurePreserving_funUnique volume (Fin 1)
  have h3b : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.funUnique (Fin 1) ℂ)
      volume volume := by
    have := measurePreserving_pi (fun _ : Fin n => (volume : Measure (Fin 1 → ℂ))) (fun _ => (volume : Measure ℂ))
      (f := fun _ x => MeasurableEquiv.funUnique (Fin 1) ℂ x)
      (fun _ => by rw [volume_pi]; exact measurePreserving_funUnique volume (Fin 1))
    rw [volume_pi, volume_pi]
    exact this
  have h3 := h3a.prod ((MeasurePreserving.id (volume : Measure (G.UT n → ℂ))).prod h3b)
  have h4 := (MeasurePreserving.id (volume : Measure (Fin n → ℂ))).prod (shearU_mp n)
  exact (h4.comp h3).comp (h2.comp h1)
end Formalism.FourierDecayAlt.P.PBJ.Om
