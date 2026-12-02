-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.Top.chainModel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:43:14.283766+00:00
-- url     : https://prove2.me/submissions/5db15c80-f865-4499-a9a6-3744b5d21b2c

import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_2d.hex_76.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WChain
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Mathlib
import Definitions.hex_36.hex_22.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_EdgeExponent
import Definitions.hex_c7.hex_0a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOneK
import Theorems.hex_66.hex_32.Thm_Formalism_InvariantFactorPaths_G7_chainModel_statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7 Formalism.InvariantFactorPaths.G7.Top
open Formalism.InvariantFactorPaths.G7
theorem solution : ChainModel := by
  first
  | exact Formalism.InvariantFactorPaths.G7.chainModel_statement
  | (intros; exact Formalism.InvariantFactorPaths.G7.chainModel_statement)
  | (apply Formalism.InvariantFactorPaths.G7.chainModel_statement <;> first | assumption | infer_instance)
