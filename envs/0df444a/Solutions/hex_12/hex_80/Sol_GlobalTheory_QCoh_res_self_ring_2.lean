-- Prove2me | solution 2 for GlobalTheory.QCoh.res_self_ring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:31.32362+00:00
-- url     : https://prove2.me/submissions/15ba57ba-94c7-4936-95a9-0fb47074afd0

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
theorem solution (h : U ≤ U) (s : Γ(X, U)) : X.presheaf.map (homOfLE h).op s = s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
