-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.latT_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:34.758418+00:00
-- url     : https://prove2.me/submissions/cbe24643-4194-4faf-8984-1ba44dc48350

import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Theorems.hex_11.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLat_index
import Theorems.hex_e1.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLat_int
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (i : ℕ) (hi : i ≤ D.R.m)
    (c : (D.mem u).C.cls i) :
    Formalism.MainNotions.flipTwoThree.LatT (D.sp.X i) (Formalism.MainNotions.flipTwoThree.Tu D u ^ (2 * D.R.f)) (D.clsLat u i c) :=
  ⟨clsLat_int X u i hi c, clsLat_index X u i hi c⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
