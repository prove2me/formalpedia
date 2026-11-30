-- Prove2me | solution 1 for GlobalTheory.KZ.FracGen.siegel_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:58:50.667456+00:00
-- url     : https://prove2.me/submissions/4999650b-7d6f-45f8-ba55-8f5ecd321895

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
import Theorems.hex_1b.hex_68.Thm_GlobalTheory_KZ_FracGen_siegel_add_int
import Theorems.hex_25.hex_00.Thm_GlobalTheory_KZ_FracGen_admissible_of_integral_conj_le
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_7b.hex_89.Thm_GlobalTheory_KZ_SiegelModel_sl_siegel
import Theorems.hex_a5.hex_7a.Thm_GlobalTheory_SiegSep_siegel_add_int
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
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FracGen
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.FracGen
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε)
    (M c : ℕ) (hM : 0 < M) (hc : 1 < c) (hc6 : Nat.Coprime c 6) (hcM : c ≡ 1 [MOD M]) (a b : ℤ)
    (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) :
    Inv X (CongruenceSubgroup.Gamma M) (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) := by
  intro γ hγ
  have hadm := admissible_of_integral_conj_le M c hc hc6 hcM a b hab hM
  rw [GlobalTheory.KZ.SiegelSL.sl_siegel Ω ε X c _ γ hadm]
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  obtain ⟨g00, g01, g10, g11⟩ := hγ
  have d1 : ∀ t : ℤ, ((t : ZMod M) = 1) → ∃ k : ℤ, (t : ℚ) = 1 + M * k := by
    intro t ht
    have : (M : ℤ) ∣ t - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ht, sub_self]
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [show t = 1 + M * k by linarith]; push_cast; ring⟩
  have d0 : ∀ t : ℤ, ((t : ZMod M) = 0) → ∃ k : ℤ, (t : ℚ) = M * k := by
    intro t ht
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t M).1 ht
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  obtain ⟨k00, h00⟩ := d1 _ g00
  obtain ⟨k01, h01⟩ := d0 _ g01
  obtain ⟨k10, h10⟩ := d0 _ g10
  obtain ⟨k11, h11⟩ := d1 _ g11
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : GlobalTheory.Sieg.act ![(a : ℚ) / M, (b : ℚ) / M] γ =
      fun i => (![(a : ℚ) / M, (b : ℚ) / M] : Fin 2 → ℚ) i + ((![a * k00 + b * k10, a * k01 + b * k11] : Fin 2 → ℤ) i : ℚ) := by
    funext i
    fin_cases i
    · simp only [GlobalTheory.Sieg.act, Fin.sum_univ_two]
      simp [h00, h10]
      field_simp
      ring
    · simp only [GlobalTheory.Sieg.act, Fin.sum_univ_two]
      simp [h01, h11]
      field_simp
      ring
  rw [e, siegel_add_int X c _ _ hadm]
end GlobalTheory.KZ.FracGen
