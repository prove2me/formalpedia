-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.forms_of_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:04.373984+00:00
-- url     : https://prove2.me/submissions/3be1f040-ec6c-4df0-b728-153c550e79ed

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
import Theorems.hex_fc.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_Br_forms_of_stab
import Theorems.hex_49.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_Br_stab_of_ext
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases (frameTranslate)
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hL : Formalism.L2.Rows.LowerMapTieS Tf) (hE : ExtLevS Tf) :
    ∀ φ ∈ (D.fm u).Fi D.R.m, Pt D u φ ∈ (D.fm u).ptC :=
  forms_of_stab Tf hL (stab_of_ext Tf hL hE)
end Formalism.L2.GlobalTheoryTheory.Br
