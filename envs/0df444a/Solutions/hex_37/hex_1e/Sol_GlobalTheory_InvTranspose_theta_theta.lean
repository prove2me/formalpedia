-- Prove2me | solution 1 for GlobalTheory.InvTranspose.theta_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:31.382531+00:00
-- url     : https://prove2.me/submissions/c17cccc8-ee3c-43b3-93dc-e9d03aac2208

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_77.hex_a5.Thm_GlobalTheory_InvTranspose_flipM_flipM
import Theorems.hex_62.hex_59.Thm_GlobalTheory_InvTranspose_coe_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.InvTranspose
theorem _root_.solution (g : GL (Fin n) R) : theta (theta g) = g := by
  apply Units.ext
  rw [coe_theta]
  exact flipM_flipM _
end GlobalTheory.InvTranspose
