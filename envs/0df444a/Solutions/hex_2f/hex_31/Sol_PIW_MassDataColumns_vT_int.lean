-- Prove2me | solution 1 for PIW.MassDataColumns.vT_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:04:19.524738+00:00
-- url     : https://prove2.me/submissions/24375f3e-d1c1-4db6-8a1c-caadeae1f76a

import Definitions.hex_a5.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
import Definitions.hex_a5.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptInDet
import Theorems.hex_56.hex_dc.Thm_PIW_MassDataColumns_vT_cong1
import Theorems.hex_b9.hex_10.Thm_MassDataIdxSteps_adq_inG_int
import Theorems.hex_20.hex_ab.Thm_MassDataIdxSteps_adq_ref_lat
import Theorems.hex_db.hex_ab.Thm_MassDataIdxSteps_latCrd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl
  MassDataIdxFrA MassDataIdxAdA MassDataIdxSteps Formalism.FourierDecayAlt.S3
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (P : GL (IdxD D) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (hL : LatBasis X p θ (reindex₂ X p P)) (t j : IdxD D) :
    crd1 X p θ P (vT X hb u p t) j ∈ OvA X p := by
  have h := (OvA X p).add_mem _ _ (adq_inG_int X p (vT_cong1 X hb u p θ P hL t j))
    (((latCrd_of X p θ P hL _).1 (adq_ref_lat X hb u p t)).1 j)
  rwa [sub_add_cancel] at h
end PIW.MassDataColumns
