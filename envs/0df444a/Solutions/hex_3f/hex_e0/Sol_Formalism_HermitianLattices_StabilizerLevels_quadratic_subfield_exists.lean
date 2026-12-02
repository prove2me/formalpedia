-- Prove2me | solution 1 for Formalism.HermitianLattices.StabilizerLevels.quadratic_subfield_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:40:04.893027+00:00
-- url     : https://prove2.me/submissions/16a19208-1183-42a3-b2a0-a59535b15f41

import Mathlib
import Definitions.hex_99.hex_3a.Def_Formalism_GL3MeanSquares_CongruenceTorsion
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Theorems.hex_c4.hex_34.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_hostQuadSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.StabilizerLevels
theorem solution : HostQuadSub := by
  first
  | exact Formalism.HermitianLattices.StabilizerLevels.PfB.hostQuadSub
  | (intros; exact Formalism.HermitianLattices.StabilizerLevels.PfB.hostQuadSub)
  | (apply Formalism.HermitianLattices.StabilizerLevels.PfB.hostQuadSub <;> first | assumption | infer_instance)
