-- Prove2me | solution 1 for GlobalTheory.SiegSep.siegel_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:27:41.785321+00:00
-- url     : https://prove2.me/submissions/f444a4a4-f1c9-47eb-9381-7e6b17ec269f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_a5.hex_7a.Thm_GlobalTheory_SiegSep_siegel_add_int
import Theorems.hex_65.hex_17.Thm_GlobalTheory_SiegSep_norm_facts
import Theorems.hex_25.hex_82.Thm_GlobalTheory_SiegSep_isAdmissibleSmoothingFactor_of_emod_index
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε) {c M : ℕ} (hM : 0 < M)
    (hc : 1 < c) (h6 : Nat.Coprime c 6) (hcM : c ≡ 1 [MOD M]) {a b : ℤ} (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) :
    siegel T c ![(a : ℚ) / M, (b : ℚ) / M] =
      siegel T c ![(((a % M).toNat : ℕ) : ℚ) / M, (((b % M).toNat : ℕ) : ℚ) / M] := by
  obtain ⟨ta, tb, -, -⟩ := norm_facts hM hab
  rw [← siegel_add_int T (isAdmissibleSmoothingFactor_of_emod_index hM hc h6 hcM hab) ![a / M, b / M]]
  congr 1
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have qa : ((((a % M).toNat : ℕ)) : ℚ) = ((a % M : ℤ) : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) ta; rwa [Int.cast_natCast] at this
  have qb : ((((b % M).toNat : ℕ)) : ℚ) = ((b % M : ℤ) : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) tb; rwa [Int.cast_natCast] at this
  have ha : (a : ℚ) = ((a % M : ℤ) : ℚ) + M * ((a / M : ℤ) : ℚ) := by
    exact_mod_cast (Int.emod_add_mul_ediv a M).symm
  have hb : (b : ℚ) = ((b % M : ℤ) : ℚ) + M * ((b / M : ℤ) : ℚ) := by
    exact_mod_cast (Int.emod_add_mul_ediv b M).symm
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [qa, ha]; field_simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [qb, hb]; field_simp
end GlobalTheory.SiegSep
