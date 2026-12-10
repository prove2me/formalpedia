-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.second_branch_of_surjectivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:39.317455+00:00
-- url     : https://prove2.me/submissions/dfc69f7a-6b9b-4003-89e5-409f67c63401

import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Definitions.hex_b2.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_ValuationDetBasisChangeZero
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_b5.hex_5f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchCoordinatesOfSurjectivity
import Theorems.hex_39.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_coordinates_of_surjectivity
import Theorems.hex_a1.hex_d3.Thm_Formalism_L2_G_Triv_admS
import Theorems.hex_a7.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_of_coordinates_and_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (hO : ∀ (D : D7) (u : D.what₂.Word), OntoAll D u)
    (hd : ∀ (D : D7) (u : D.what₂.Word), Forms0 D u → admS D u → DuCount D u) :
    ∀ (D : D7) (u : D.what₂.Word), Formalism.MainNotions.RT.SecondBranchIntegralityUnderForms D u :=
  second_branch_of_coordinates_and_count (fun D u => second_branch_coordinates_of_surjectivity (hO D u)) hd
end Formalism.L2.GlobalTheoryTheory.LemB
