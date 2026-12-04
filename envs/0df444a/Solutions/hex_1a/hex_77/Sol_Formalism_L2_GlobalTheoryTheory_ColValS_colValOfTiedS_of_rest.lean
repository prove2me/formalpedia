-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:04:53.062541+00:00
-- url     : https://prove2.me/submissions/a1a7065c-624d-4378-a3e5-6966822f7392

import Definitions.hex_93.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValS
import Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty
import Theorems.hex_3f.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_latT_of_sym
import Theorems.hex_5f.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_classes_level_zero_nonempty
import Theorems.hex_7f.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_column_value_of_tie_local_bases
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution
    (h : ∀ D : D7, Formalism.L2.Forms.ColsTiedSym D → flipTwoThree.adm3 D →
      ∀ u : D.what₂.Word, ∃ B : Formalism.MainNotions.GlobalTheoryTheory.Inhab.ColBase D u, ColRest B) :
    Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility :=
  column_value_of_tie_local_bases fun D F h3 u => by
    obtain ⟨B, co, h1, h2, h3', h4⟩ := h D F h3 u
    exact ⟨B, classes_level_zero_nonempty F u, latT_of_sym F u, co, h1, h2, h3', h4⟩
end Formalism.L2.GlobalTheoryTheory.ColValS
