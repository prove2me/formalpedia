-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.G7.WModel.norm_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:36.651214+00:00
-- url     : https://prove2.me/submissions/c4e859ea-775d-46c8-b04b-a9084d5203ad

import Mathlib
import Definitions.hex_90.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementW
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.InvariantFactorPaths.G7.WModel
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] nf
theorem solution (x : KK p) : ‖x‖ = abv p x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
