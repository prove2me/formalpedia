-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_sum_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:24.505141+00:00
-- url     : https://prove2.me/submissions/c8e01122-d7d2-4d42-a6fe-c95104694cda

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Theorems.hex_05.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_prod_eq
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {ι : Type} [DecidableEq ι] (s : Finset ι) (X : ι → Matrix (Fin r) (Fin r) ℂ)
    (h1 : ∀ i ∈ s, (1 + X i).det = 1) (h0 : ∀ i ∈ s, ∀ i' ∈ s, X i * X i' = 0) :
    (1 + ∑ i ∈ s, X i).det = 1 := by
  revert h1 h0
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    rw [Finset.sum_empty, add_zero, Matrix.det_one]
  · intro a s ha ih h1 h0
    rw [bwD_prod_eq s X a ha h0, Matrix.det_mul, h1 a (Finset.mem_insert_self a s),
      ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi i' hi' => h0 i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi')), one_mul]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
