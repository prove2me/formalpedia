-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.wPart_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:37:31.05539+00:00
-- url     : https://prove2.me/submissions/bf917aea-4793-42b5-904b-9e23cd96152d

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_8d.hex_a2.Thm_PositivityTheory_Rg_Rs_C3_Fl_wPart_apply
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution (x : GL (Fin N) (w.adicCompletion E)) : wPart N w (iota N w x) = x := by
  rw [wPart_apply, MonoidHom.comp_apply, pFin_finGL, pLoc_locGL]
end PositivityTheory.Rg.Rs.C3.Fl
