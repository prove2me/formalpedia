-- Prove2me | solution 1 for GlobalTheory.ContraPair.Model.dualIsConjBy_resReal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:29:00.463822+00:00
-- url     : https://prove2.me/submissions/2dea8ecd-4024-45cc-a72b-b4e1c44bdc3e

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_29.hex_95.Thm_GlobalTheory_ContraPair_Model_dualIsConjBy_line_iff
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_GalOfCusp_compNorm_quadChar
import Theorems.hex_66.hex_fb.Thm_GlobalTheory_GalOfCusp_isConjDualBy_one
import Theorems.hex_39.hex_fc.Thm_GlobalTheory_GalOfCusp_isPolarized_triv
import Theorems.hex_62.hex_97.Thm_GlobalTheory_HeightCounting_Blocks_isConjDualBy_resReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
theorem solution (μ : HChar L) :
    DualIsConjBy (line le_rfl μ) (compNorm L (GlobalTheory.HeightCounting.Blocks.resReal μ)) := by
  have h := isPolarized_triv (E := L).1.dual
  rw [pow_one, compNorm_quadChar, isConjDualBy_one] at h
  exact (dualIsConjBy_line_iff _ _ _).2 (GlobalTheory.HeightCounting.Blocks.isConjDualBy_resReal h μ)
