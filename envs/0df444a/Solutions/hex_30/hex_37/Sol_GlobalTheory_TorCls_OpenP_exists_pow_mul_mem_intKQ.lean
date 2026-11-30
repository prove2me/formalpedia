-- Prove2me | solution 1 for GlobalTheory.TorCls.OpenP.exists_pow_mul_mem_intKQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:45.87832+00:00
-- url     : https://prove2.me/submissions/61e0a399-7aa5-4fca-86ae-36407586783c

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Theorems.hex_66.hex_86.Thm_GlobalTheory_TorCls_OpenP_exists_pow_mul_mem
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_TorCls_OpenP_natCast_pow_mem_intKQ
import Theorems.hex_a8.hex_d8.Thm_GlobalTheory_TorCls_OpenP_inclK_mem_intKQ
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_TorCls_OpenP_inclQ_mem_intKQ
import Theorems.hex_a0.hex_2b.Thm_GlobalTheory_TorCls_OpenP_tmul_eq_inclK_mul_inclQ
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.OpenP
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.TorCls.OpenP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) (x : KQ p K r) :
    ∃ N : ℕ, (p : KQ p K r) ^ N * x ∈ intKQ p K r := by
  refine TensorProduct.induction_on (R := ℚ_[p]) (M := K) (N := Qr p r)
    (motive := fun y : K ⊗[ℚ_[p]] Qr p r => ∃ N : ℕ, (p : KQ p K r) ^ N * (show KQ p K r from y) ∈ intKQ p K r) x
    ⟨0, ?_⟩ ?_ ?_
  · change (p : KQ p K r) ^ 0 * (0 : KQ p K r) ∈ intKQ p K r
    rw [mul_zero]; exact zero_mem _
  · intro a b
    obtain ⟨N₁, h₁⟩ := exists_pow_mul_mem p K a
    obtain ⟨N₂, h₂⟩ := exists_pow_mul_mem p (Qr p r) b
    refine ⟨N₁ + N₂, ?_⟩
    rw [tmul_eq_inclK_mul_inclQ]
    have e : (p : KQ p K r) ^ (N₁ + N₂) * (inclK p K r a * inclQ p K r b) =
        inclK p K r ((p : K) ^ N₁ * a) * inclQ p K r ((p : Qr p r) ^ N₂ * b) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, pow_add]; ring
    rw [e]
    exact mul_mem (inclK_mem_intKQ p K r _ h₁) (inclQ_mem_intKQ p K r _ h₂)
  · rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    change (p : KQ p K r) ^ (N + M) * ((show KQ p K r from x) + (show KQ p K r from y)) ∈ intKQ p K r
    generalize (show KQ p K r from x) = x' at hN ⊢
    generalize (show KQ p K r from y) = y' at hM ⊢
    have e : (p : KQ p K r) ^ (N + M) * (x' + y') =
        (p : KQ p K r) ^ M * ((p : KQ p K r) ^ N * x') + (p : KQ p K r) ^ N * ((p : KQ p K r) ^ M * y') := by
      ring
    rw [e]
    exact add_mem (mul_mem (natCast_pow_mem_intKQ p K r M) hN) (mul_mem (natCast_pow_mem_intKQ p K r N) hM)
end GlobalTheory.TorCls.OpenP
