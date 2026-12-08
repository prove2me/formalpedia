-- Prove2me | solution 3 for GlobalTheory.QCoh.res_self_ring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:25.859491+00:00
-- url     : https://prove2.me/submissions/b8bf4251-064c-4d83-8144-c76fd50f5f95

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
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold X.presheaf.map; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
