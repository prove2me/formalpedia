-- Prove2me | solution 2 for BookProof.HashimotoShiftInvert.shiftMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:42.843823+00:00
-- url     : https://prove2.me/submissions/c5eb7bca-20fc-4899-b25e-272cb9a66e71

-- Generated from ChapterHashimotoShiftInvert.lean — theorem BookProof.HashimotoShiftInvert.shiftMap_apply
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_a2.hex_fb.Def_ChapterYangMillsFriedrichsLimit
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Mathlib
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
open BookProof.HashimotoShiftInvert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {Dom : Submodule ℂ F}



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.YangMillsFriedrichsLimit
open BookProof.HermiteGalerkin
open Filter Topology
theorem solution (A : Dom →ₗ[ℂ] F) (γ : ℝ) (x : Dom) :
    shiftMap A γ x = A x + (γ : ℂ) • (x : F) := by 
  rfl
