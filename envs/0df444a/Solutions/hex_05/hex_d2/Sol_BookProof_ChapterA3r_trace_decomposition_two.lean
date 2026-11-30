-- Prove2me | solution 1 for BookProof.ChapterA3r.trace_decomposition_two
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-10-07T05:24:50.663911+00:00
-- url     : https://prove2.me/submissions/ee9dc2ec-092d-49ce-90b8-f6d5db539da5

-- Generated from ChapterA3r.lean — theorem BookProof.ChapterA3r.trace_decomposition_two
import Definitions.hex_06.hex_a8.Def_ChapterA3q
import Mathlib
import Definitions.hex_e6.hex_80.Def_ChapterA3r
import Definitions.hex_35.hex_53.Def_ChapterA3l
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_9f.hex_04.Def_ChapterA3o
open BookProof.ChapterA3l
open BookProof.ChapterA3n
open BookProof.ChapterA3o
open BookProof.ChapterA3r


open Matrix
open scoped BigOperators


open BookProof.ChapterA3n BookProof.ChapterA3o BookProof.ChapterA3q

set_option maxRecDepth 4096 in
theorem solution :
    Matrix.trace (projSym 2) + Matrix.trace (projAnti 2)
        + Matrix.trace (projMixed 2) = 16 := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by decide
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hs (f : Idx 2 → ℂ) :
      ∑ a, f a = ∑ x : Fin 4, ∑ y : Fin 4, f ![x, y] := by
    rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp]
    simp [Fintype.sum_prod_type, finTwoArrowEquiv]
  simp only [Matrix.trace]
  simp_rw [hs]
  simp only [BookProof.ChapterA3n.projSym, projAnti, projMixed, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, hp,
    Finset.sum_pair hn, Matrix.add_apply, permMat, Matrix.of_apply]
  norm_num [Fin.sum_univ_succ, Function.comp_def, funext_iff,
    Equiv.swap_apply_def, signC]


#print axioms solution
