-- Prove2me | solution 1 for GlobalTheory.BK.OrbitBound.pow_mp_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:07.523866+00:00
-- url     : https://prove2.me/submissions/81208488-eaa7-4bd3-b58e-b0bb35700b76

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
import Theorems.hex_23.hex_72.Thm_GlobalTheory_BK_OrbitBound_pow_mp_mul
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu
namespace GlobalTheory.BK.OrbitBound
theorem _root_.solution (x : ZMod e) (k : ℕ) :
    u ^ (minimalPeriod (fun y => u * y) x * k) * x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, mul_assoc, pow_mp_mul u ha hu x, ih]
end GlobalTheory.BK.OrbitBound
