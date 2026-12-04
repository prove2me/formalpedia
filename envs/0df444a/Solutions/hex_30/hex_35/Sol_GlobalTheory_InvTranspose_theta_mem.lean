-- Prove2me | solution 1 for GlobalTheory.InvTranspose.theta_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:26:48.570146+00:00
-- url     : https://prove2.me/submissions/2fb5bfcd-5543-4286-a4a1-41ee3fe1b1bc

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_62.hex_59.Thm_GlobalTheory_InvTranspose_coe_theta
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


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
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.InvTranspose
theorem _root_.solution {O : Subring L} {g : GL (Fin n) L} (hg : g ∈ GLint (Fin n) O) : theta g ∈ GLint (Fin n) O := by
  obtain ⟨k, rfl⟩ := hg
  refine ⟨theta k, ?_⟩
  apply Units.ext
  rw [coe_theta, ← map_inv]
  rfl
end GlobalTheory.InvTranspose
