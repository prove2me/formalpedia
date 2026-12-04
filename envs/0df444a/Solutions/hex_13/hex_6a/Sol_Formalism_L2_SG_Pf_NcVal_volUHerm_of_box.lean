-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.volUHerm_of_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:48.366513+00:00
-- url     : https://prove2.me/submissions/810155b6-327d-4477-8654-9c15ee302036

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_89.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTF
import Definitions.hex_05.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHerm
import Definitions.hex_01.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUFinal
import Theorems.hex_81.hex_8d.Thm_Formalism_L2_SG_Pf_NcVal_VolUHm_volTHermCnt_of_box
import Theorems.hex_95.hex_45.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_typ_arith
import Theorems.hex_0d.hex_e5.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_annX_of
import Theorems.hex_bb.hex_90.Thm_Formalism_L2_SG_Pf_conductor_inverse_different


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution (hB : VolUHermBox X ψ) : VolUHerm X ψ := by
  intro hψ hs v hv
  obtain ⟨-, -, hd⟩ := VolUT.typ_arith X v hv
  have hinv : ∀ y : X.B.I.E, X.B.I.cm.sig (X.B.I.cm.sig y) = y := fun y => star_star y
  exact VolUHm.volTHermCnt_of_box X.B.I.cm.sig v D.R.rS ψ hψ X.B.I.cm.deg2
    (VolUTr.annX_of X ψ Formalism.L2.SG.Pf.conductor_inverse_different hψ hs v) hd hinv (gAt X v) (hB hψ hs v hv)
end Formalism.L2.SG.Pf.NcVal
