-- Prove2me | solution 1 for GlobalTheory.T.conclusionG6_of_all_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:30:27.415239+00:00
-- url     : https://prove2.me/submissions/a1a4e27b-071b-4e11-ab8f-38efd3ce17e2

import Mathlib
import Definitions.hex_8e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAllParts
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_3b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAllPartsStatement
import Theorems.hex_b4.hex_81.Thm_GlobalTheory_EigenPoint_mem_Z_and_cusp_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CentredStringDecomposition → PurityStringWeight → HeckeCharEqOfLAdicRealisation → MuChar → EigenCharTwist → ResCount → Numerics → Rest → ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG6 D := by
  first | exact @GlobalTheory.EigenPoint.mem_Z_and_cusp_of_steps | exact GlobalTheory.EigenPoint.mem_Z_and_cusp_of_steps | (intros; apply GlobalTheory.EigenPoint.mem_Z_and_cusp_of_steps <;> assumption)
end _root_.GlobalTheory.T
