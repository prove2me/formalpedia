-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_smooth_value_signed_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:16:54.246066+00:00
-- url     : https://prove2.me/submissions/56aaf732-c532-4b2c-b906-af6e498d2080

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Theorems.hex_75.hex_55.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_localSmoothingValue_signed_equivariant
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ)
      (Q Qdual : Point d → Point d),
      O3.IsConvexObjective ell → IsOneLipschitz p ell →
      SignedLpSymmetry p Q Qdual → ∀ x,
      ((repairKernel p d).smooth chi (fun z ↦ ell (Q z))).value x =
        ((repairKernel p d).smooth chi ell).value (Q x) := by
  intro chi hchi ell Q Qdual hconv hlip hsym x
  exact localSmoothingValue_signed_equivariant hp
    (by linarith [two_lt_kernelR0 hp hd] : kernelR0 p d ≠ 0)
    (repairKernelBase p d) rfl ell hsym x
end V7.Stage5AboveTwoLowerS5A2Envelope
