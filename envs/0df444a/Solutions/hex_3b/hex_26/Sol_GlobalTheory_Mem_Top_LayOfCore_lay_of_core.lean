-- Prove2me | solution 1 for GlobalTheory.Mem.Top.LayOfCore.lay_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:16:07.370234+00:00
-- url     : https://prove2.me/submissions/d3861a1a-d362-4b1f-9fd0-e7c033d16bb7

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemSpanOfSemilinear
import Definitions.hex_a6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SizesEqCount
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_65.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosIffSideMemMax
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersAdmissible
import Theorems.hex_02.hex_2e.Thm_GlobalTheory_Mem_Top_LayOfCore_layObj_lay
import Theorems.hex_ff.hex_12.Thm_GlobalTheory_Mem_Top_LayOfCore_isOver
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_Top_LayOfCore_untw
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Mem_Top_LayOfCore_fin
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_Mem_Top_LayOfCore_ledOK
import Theorems.hex_04.hex_f0.Thm_GlobalTheory_Mem_Top_LayOfCore_tupUsed
import Theorems.hex_26.hex_94.Thm_GlobalTheory_Mem_Top_LayOfCore_ev_imp
import Theorems.hex_50.hex_31.Thm_GlobalTheory_Mem_Full_dgam_pos_and_full
import Theorems.hex_63.hex_87.Thm_GlobalTheory_Mem_Top_TamePow_tame_of_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.LayOfCore
variable {K : Ctx} {X : Stages} {f : Fr X.B.toPre} {T : TwDat X.B}
namespace GlobalTheory.Mem.Top.LayOfCore
theorem _root_.solution : Ev fun K => ∀ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (c : V4.Core K X f T),
    StandardLattice.VolumeEqMass₂ X.toD7 → ∃ Y : Lay X.toD7, layObj Y = c.O ∧ Over X.toD7 K.P K.Lv ∧ RecOK K.s K.C K.cD X.toD7 ∧
      LedOK K.s K.C K.cD K.ch Y K.a K.b ∧ DQ.TupUsedAt X.toD7 :=
  ev_imp TamePow.tame_of_pow fun _ hK X _ _ c hv =>
    ⟨lay c hv, layObj_lay c hv, isOver c,
      ⟨c.del, c.etaF, untw c, fin c, (Full.dgam_pos_and_full X.toD7).1, (Full.dgam_pos_and_full X.toD7).2,
        hK X c.isOver c.chiT, c.col.mink, c.col.atT⟩, ledOK c hv, tupUsed c⟩
end GlobalTheory.Mem.Top.LayOfCore
