-- Prove2me | solution 2 for GlobalTheory.QCoh.appLinear_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:35.056913+00:00
-- url     : https://prove2.me/submissions/560f193e-a193-4a02-8bb2-3afbe1d9f609

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
theorem solution (M : X.Modules) (U : X.Opens) : appLinear (𝟙 M) U = LinearMap.id := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
