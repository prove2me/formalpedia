-- Prove2me | solution 1 for riesz_fischer
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T00:10:45.401707+00:00
-- url     : https://prove2.me/submissions/eb297f75-41e1-4cb6-a136-82978bd4d253

-- Generated from ChapterPaFreeCompletion.lean — solution of riesz_fischer
import Mathlib
import Definitions.hex_42.hex_b3.Def_ChapterPaFreeCompletion
import Theorems.hex_1a.hex_43.Thm_BookProof_ChapterRieszFischer_ell2_completeSpace
import Theorems.hex_17.hex_cb.Thm_BookProof_ChapterRieszFischer_riesz_fischer_hasSum
import Definitions.hex_3d.hex_7a.Def_ChapterRieszFischer
import Definitions.hex_4f.hex_6d.Def_ChapterA4



open Set
open Filter
open BookProof.ChapterRieszFischer

set_option maxHeartbeats 1000000 in
theorem solution :
    CompleteSpace Ell2 ∧
      ∀ f : Ell2, HasSum (fun i => lp.single 2 i ((f : ℕ → ℝ) i)) f := ⟨ell2_completeSpace, riesz_fischer_hasSum⟩
