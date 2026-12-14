-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentCoordProper_continuous_unipMat_02a32f924075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:55.895105+00:00
-- url     : https://prove2.me/submissions/df7d9508-55d1-4ef8-beac-ff46cd9fb2b5

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_c6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentCoordProper
import Definitions.hex_83.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHermAtPlace
import Definitions.hex_be.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCoordProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology
noncomputable section
open GroundTheory.Heights₂.Heights.FiniteCovolume.UnipotentCoordProper
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (H : Matrix ι ι ℂ) (X W₀ : ι → ℂ) :
    Continuous (unipMat H X W₀) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold unipMat; first | fun_prop | continuity | measurability | simp_all | aesop)
