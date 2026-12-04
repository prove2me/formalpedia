-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OOCore3.remainingFactsSecond_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:59.651069+00:00
-- url     : https://prove2.me/submissions/addff3eb-d8af-4495-bbe4-f02bab1b0faa

import Mathlib
import Definitions.hex_08.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HsNormSqEqHilbertSchmidtSq
import Definitions.hex_2f.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TheoremBFixedOfExpansionLemmaJ
import Theorems.hex_0b.hex_c1.Thm_Formalism_L2_SG_Pf_OOCore3_jFactPK_of_core
import Theorems.hex_80.hex_c5.Thm_Formalism_L2_SG_Pf_OOCore3_localAmplitudesPositive_of_kernel
import Theorems.hex_bf.hex_47.Thm_Formalism_L2_SG_Pf_OOCore3_thetaWinP_of_K
import Theorems.hex_c3.hex_60.Thm_Formalism_L2_SG_Pf_OOCore3_ooCorePK_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.BDat Formalism.L2.SG.Pf.JointAmplitudePoints Formalism.L2.SG.Pf.ThmBChain Formalism.L2.SG.RealObj
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OOCore3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.OOCore3
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
    {ν : X.B.I.Ginf → Measure X.B.I.Ginf} {C1 Cn Ire : ℝ} (h : LocalAmplitudeBounds large₂ Y u u' ν C1 Cn Ire) :
    AmplitudeMeasureBounds large₂ Y u u' ν C1 Cn Ire := by
  obtain ⟨hIre, θ, C, hB, h0, hw, hl, ⟨νl, hQ, hN⟩, hM⟩ := h
  have hJ := jFactPK_of_core Y u u' ν C hB large₂ C1 (ooCorePK_of Y u u' ν C hB large₂ C1 νl hQ hN)
  exact ⟨hIre, θ, C, hB, h0, hw, hl, localAmplitudesPositive_of_kernel Y u u' ν C hB large₂ C1 hJ, thetaWinP_of_K Y u u' ν C hB large₂ C1 hJ, hM⟩
end Formalism.L2.SG.Pf.OOCore3
