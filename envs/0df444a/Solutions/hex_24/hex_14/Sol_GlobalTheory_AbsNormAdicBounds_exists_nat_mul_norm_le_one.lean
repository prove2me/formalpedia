-- Prove2me | solution 1 for GlobalTheory.AbsNormAdicBounds.exists_nat_mul_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:49:37.473183+00:00
-- url     : https://prove2.me/submissions/f55d4419-3cc9-4b77-a278-6d4f6876cc9d

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_72.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulNormLeOne
import Theorems.hex_a2.hex_f6.Thm_GlobalTheory_AbsNormAdicBounds_exists_norm_eq_zpow
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_AbsNormAdicBounds_norm_absNorm_mul_le_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.AbsNormAdicBounds
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.AbsNormAdicBounds
theorem _root_.solution {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (H : ℝ) (hH : 1 ≤ H) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ H ∧
      ∀ y : v.adicCompletion F, ‖y‖ ≤ H → ‖(n : v.adicCompletion F) * y‖ ≤ 1 := by
  have hqN := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hqN
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hH hq
  refine ⟨Ideal.absNorm v.asIdeal ^ m, pow_pos (by omega) m, by exact_mod_cast hm1, ?_⟩
  intro y hy
  have hyle : ‖y‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ m := by
    by_cases h0 : y = 0
    · rw [h0, norm_zero]; positivity
    · obtain ⟨k, hk⟩ := exists_norm_eq_zpow v y h0
      have hlt : (Ideal.absNorm v.asIdeal : ℝ) ^ k <
          (Ideal.absNorm v.asIdeal : ℝ) ^ ((m + 1 : ℕ) : ℤ) := by
        rw [zpow_natCast, ← hk]; exact hy.trans_lt hm2
      have hkm : k < ((m + 1 : ℕ) : ℤ) := (zpow_lt_zpow_iff_right₀ hq).1 hlt
      rw [hk, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hq.le (by push_cast at hkm; omega)
  rw [norm_mul, Nat.cast_pow, norm_pow]
  calc ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F)‖ ^ m * ‖y‖
      ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F)‖ ^ m *
          (Ideal.absNorm v.asIdeal : ℝ) ^ m := by gcongr
    _ = (‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F)‖ *
          (Ideal.absNorm v.asIdeal : ℝ)) ^ m := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) (norm_absNorm_mul_le_one v)
end GlobalTheory.AbsNormAdicBounds
