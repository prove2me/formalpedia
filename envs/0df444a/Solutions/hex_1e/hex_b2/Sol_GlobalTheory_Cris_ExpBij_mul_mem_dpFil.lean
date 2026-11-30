-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.mul_mem_dpFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:48:40.331388+00:00
-- url     : https://prove2.me/submissions/aa3d353c-c721-44d6-961f-78d3b2af639c

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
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
theorem _root_.solution {m n : ℕ} {a b : B} (ha : a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m)
    (hb : b ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ n) :
    a * b ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ (m + n) := by
  have key : _root_.GlobalTheory.Cris.ExpBij.dpFil δ m * _root_.GlobalTheory.Cris.ExpBij.dpFil δ n ≤
      _root_.GlobalTheory.Cris.ExpBij.dpFil δ (m + n) := by
    unfold _root_.GlobalTheory.Cris.ExpBij.dpFil
    rw [Ideal.span_mul_span']
    refine Ideal.span_mono ?_
    rintro _ ⟨x, ⟨l₁, hl₁, hs₁, rfl⟩, y, ⟨l₂, hl₂, hs₂, rfl⟩, rfl⟩
    refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      exacts [hl₁ p hp, hl₂ p hp]
    · simp only [List.map_append, List.sum_append]
      omega
    · simp [List.map_append, List.prod_append]
  exact key (Ideal.mul_mem_mul ha hb)
end _root_.GlobalTheory.Cris.ExpBij
end GlobalTheory.Cris.ExpBij
