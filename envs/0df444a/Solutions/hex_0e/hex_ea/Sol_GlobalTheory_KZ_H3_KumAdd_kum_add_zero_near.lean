-- Prove2me | solution 1 for GlobalTheory.KZ.H3.KumAdd.kum_add_zero_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:14:16.211967+00:00
-- url     : https://prove2.me/submissions/345ffd48-e413-4b6f-9357-8218674521fc

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_09.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowPropertiesStatement
import Definitions.hex_b3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermPropertiesStatement
import Definitions.hex_fd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongr
import Theorems.hex_e0.hex_c7.Thm_GlobalTheory_KZ_H3_KumAdd_gamma_of_dvd
import Theorems.hex_ce.hex_9b.Thm_GlobalTheory_KZ_H3_KumAdd_exp_val_add_pow
import Theorems.hex_f6.hex_f0.Thm_GlobalTheory_KZ_H3_KumAdd_germ_mul_ne_zero
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_3c.hex_fd.Thm_GlobalTheory_KZ_H3_isRoot_one
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_T_towerUnitClassModPrimePow_properties
import Theorems.hex_41.hex_93.Thm_GlobalTheory_T_upperHalfPlane_holomorphic_germ_properties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KumAdd
namespace GlobalTheory.KZ.H3.KumAdd
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime],
    ∀ n : ℕ, (∀ (x x' : X.Khat l) (χ χ' : SL(2, ℤ) → ZMod (l ^ n)), Kum X l n x χ → Kum X l n x' χ' →
      Kum X l n (x + x') (χ + χ')) ∧ Kum X l n 0 0 ∧
      (∀ (x : X.Khat l) (χ χ' : SL(2, ℤ) → ZMod (l ^ n)), Kum X l n x χ → Near χ χ' → Kum X l n x χ') := by
  intro Ω _ _ ε X l _ n
  have C := GlobalTheory.T.towerUnitClassModPrimePow_properties Ω ε X l n
  refine ⟨?_, ?_, ?_⟩
  · rintro x x' χ χ' ⟨f, a, b, M, hM, hx, ⟨ha, hb, hb0, hr⟩, hδ⟩ ⟨f', a', b', M', hM', hx', ⟨ha', hb', hb0', hr'⟩, hδ'⟩
    refine ⟨f * f', a * a', b * b', M * M', Nat.mul_pos hM hM', ?_,
      ⟨ha.mul ha', hb.mul hb', germ_mul_ne_zero hb hb' hb0 hb0', ?_⟩, ?_⟩
    · rw [map_add, hx, hx', C.2.2.1]
    · rw [Units.val_mul, map_mul, Filter.Germ.coe_mul, Filter.Germ.coe_mul, mul_pow, mul_pow, ← hr, ← hr']
      ring
    · intro δ hδM z hz
      have e1 := hδ δ (gamma_of_dvd (dvd_mul_right M M') hδM) z hz
      have e2 := hδ' δ (gamma_of_dvd (dvd_mul_left M' M) hδM) z hz
      simp only [Pi.mul_apply, Pi.add_apply]
      rw [exp_val_add_pow]
      linear_combination (a' (mob (ofSL δ) z) * b' z) * e1 +
        (Complex.exp (2 * Real.pi * Complex.I * (((χ δ).val : ℕ) : ℂ) / ((l : ℂ) ^ n)) *
          (a z * b (mob (ofSL δ) z))) * e2
  · refine ⟨1, fun _ => 1, fun _ => 1, 1, one_pos, ?_, isRoot_one X _ ?_, ?_⟩
    · rw [map_zero, C.2.2.2.1]
    · intro H
      have := (GlobalTheory.T.upperHalfPlane_holomorphic_germ_properties.1 (fun _ => (1 : ℂ)) (fun _ => 0) (differentiableOn_const 1)
        (differentiableOn_const 0)).1 (by rw [H]; rfl) Complex.I (by simp [Hs])
      simp at this
    · intro δ _ z _
      simp
  · rintro x χ χ' ⟨f, a, b, M, hM, hx, hr, hδ⟩ ⟨M', hM', hN⟩
    refine ⟨f, a, b, M * M', Nat.mul_pos hM hM', hx, hr, fun δ hδM z hz => ?_⟩
    rw [← hN δ (gamma_of_dvd (dvd_mul_left M' M) hδM)]
    exact hδ δ (gamma_of_dvd (dvd_mul_right M M') hδM) z hz
end GlobalTheory.KZ.H3.KumAdd
