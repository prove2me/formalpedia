-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.pow_mem_dpFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:18.823046+00:00
-- url     : https://prove2.me/submissions/1349743d-de20-4bcf-a885-47ac98fcc7d7

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_9b.hex_e8.Thm_GlobalTheory_Cris_ExpBij_mem_dpFil_zero
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_Cris_ExpBij_mul_mem_dpFil
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
namespace GlobalTheory.Cris.ExpBij
namespace _root_.GlobalTheory.Cris.ExpBij
theorem _root_.solution {m : ℕ} {a : B} (ha : a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m)
    (n : ℕ) : a ^ n ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ (n * m) := by
  induction n with
  | zero => simpa using _root_.GlobalTheory.Cris.ExpBij.mem_dpFil_zero δ (1 : B)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact _root_.GlobalTheory.Cris.ExpBij.mul_mem_dpFil δ ih ha
end _root_.GlobalTheory.Cris.ExpBij
end GlobalTheory.Cris.ExpBij
