-- Prove2me | solution 1 for BookProof.ChapterH8.sirk_band_refinement_poly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T17:54:28.669204+00:00
-- url     : https://prove2.me/submissions/7ab7a389-495a-41f2-827d-49ddf6dae802

-- Generated from ChapterH8.lean — solution of BookProof.ChapterH8.sirk_band_refinement_poly
import Mathlib
import Definitions.hex_70.hex_ed.Def_ChapterH8
import Theorems.hex_b6.hex_df.Thm_BookProof_ChapterH8_adjoint_comp_self_of_nested
import Theorems.hex_5a.hex_10.Thm_BookProof_ChapterH8_fine_range_of_coarse
import Theorems.hex_d7.hex_6a.Thm_BookProof_ChapterH8_compress_aeval_transfer
import Definitions.hex_f7.hex_12.Def_ChapterH5
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Definitions.hex_99.hex_7d.Def_ChapterH4
open BookProof.ChapterH8



open ContinuousLinearMap

noncomputable section


open BookProof.ChapterH4 BookProof.ChapterH5 BookProof.ChapterH6
open BookProof.ChapterH4

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
theorem solution (Vn : F →L[ℂ] E) (Vm : G →L[ℂ] E) (J : F →L[ℂ] G)
    (X : E →L[ℂ] E) (hJ : Vn = Vm.comp J)
    (hVm : (adjoint Vm).comp Vm = ContinuousLinearMap.id ℂ G)
    (hJJ : (adjoint J).comp J = ContinuousLinearMap.id ℂ F)
    (hinvn : ∀ x : F, ∃ y : F, X (Vn x) = Vn y)
    (hinvm : ∀ x : G, ∃ y : G, X (Vm x) = Vm y)
    (p : Polynomial ℂ) (v : E) (hv : Vn ((adjoint Vn) v) = v) :
    Vm ((Polynomial.aeval (compress Vm X) p) ((adjoint Vm) v))
      = Vn ((Polynomial.aeval (compress Vn X) p) ((adjoint Vn) v)) := by

  have hVn : (adjoint Vn).comp Vn = ContinuousLinearMap.id ℂ F :=
    adjoint_comp_self_of_nested Vn Vm J hJ hVm hJJ
  have hvm : Vm ((adjoint Vm) v) = v := fine_range_of_coarse Vn Vm J hJ hVm v hv
  rw [← compress_aeval_transfer Vm X hVm hinvm p v hvm,
    ← compress_aeval_transfer Vn X hVn hinvn p v hv]
