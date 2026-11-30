-- Prove2me | solution 1 for Light.Compiler.scratch_subset_writable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:13:45.76337+00:00
-- url     : https://prove2.me/submissions/42df7360-b41f-4860-af3f-fc07ae82c8cc

import Definitions.hex_4a.hex_f7.Def_Submission_ThreeSumApsp_Lang_Compiler_StatementCode
import Definitions.hex_59.hex_99.Def_Submission_ThreeSumApsp_Lang_Compiler_Cells
import Theorems.hex_ca.hex_48.Thm_ThreeSumApsp_WordRam_AgreeOutside_trans
import Theorems.hex_00.hex_d9.Thm_ThreeSumApsp_WordRam_Steps_trans


set_option autoImplicit false
section
open ThreeSumApsp.WordRam
open Light Light.Compiler
open EndStatement (Instr)
variable {W : ℕ} {Z : Sizes W} {F : ℕ}
namespace Light.Compiler
theorem _root_.solution {q : ℕ} : Scratch Z.F ⊆ Writable Z q :=
  (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
end Light.Compiler
