-- Prove2me | solution 1 for GlobalTheory.GramHeight.final_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:05.086247+00:00
-- url     : https://prove2.me/submissions/d021ad20-191b-4a33-800f-0a0a7263a901

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_9b.hex_e3.Thm_P2M_GlobalTheory_GramHeight_one_le_prod__98ba5751be98
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_GramHeight_one_le_QQ
import Theorems.hex_9b.hex_50.Thm_GlobalTheory_GramHeight_QQ_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution (Z : GramM D) {b : ℝ} (hb : 1 ≤ b) (n : ℕ)
    (hY : D.host.rdE ^ (2 * (D.R.rS + 1) ^ 2) ≤ b ^ (D.R.m ^ 2)) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : W ≤ (b ^ (D.R.m ^ 2)) ^ (2 * n + 5)) :
    W ^ D.R.f * QQ D Z ^ 2 ≤ HHZ D b ((2 * n + 7 : ℕ) : ℝ) Z := by
  have hm : D.R.m = 2 * D.R.rS + 2 := (GlobalTheory.real_places_facts D).2.2.2.1
  have hb0 : 0 < b := by linarith
  have hm2 : 2 ≤ D.R.m := by omega
  have eC2 : ((2 * n + 7 : ℕ) : ℝ) * (D.R.m : ℝ) ^ 2 = (((2 * n + 7) * D.R.m ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have eC2f : ((2 * n + 7 : ℕ) : ℝ) * (D.R.m : ℝ) ^ 2 * (D.R.f : ℝ) = (((2 * n + 7) * D.R.m ^ 2 * D.R.f : ℕ) : ℝ) := by
    push_cast; ring
  have eCm : ((2 * n + 7 : ℕ) : ℝ) * (D.R.m : ℝ) = (((2 * n + 7) * D.R.m : ℕ) : ℝ) := by push_cast; ring
  have hH : 1 ≤ b ^ (((2 * n + 7 : ℕ) : ℝ) * (D.R.m : ℝ) ^ 2) := Real.one_le_rpow hb (by positivity)
  have hQ := QQ_le D Z hH hY
  rw [eC2, Real.rpow_natCast] at hQ
  have hs1 : 1 ≤ sizeZ D b ((2 * n + 7 : ℕ) : ℝ) Z :=
    one_le_prod' _ _ (fun τ _ => one_le_prod' _ _ (fun l _ => le_max_left _ _))
  have h0 : 0 ≤ QQ D Z := le_trans zero_le_one (one_le_QQ D Z)
  unfold HHZ
  rw [eC2f, Real.rpow_natCast, eCm, Real.rpow_natCast, ← pow_mul]
  have hs0 : 0 ≤ sizeZ D b ((2 * n + 7 : ℕ) : ℝ) Z := le_trans zero_le_one hs1
  calc W ^ D.R.f * QQ D Z ^ 2
      ≤ ((b ^ (D.R.m ^ 2)) ^ (2 * n + 5)) ^ D.R.f *
        ((b ^ (D.R.m ^ 2) * b ^ ((2 * n + 7) * D.R.m ^ 2)) ^ ((D.R.rS + 1) * D.R.f) *
          sizeZ D b ((2 * n + 7 : ℕ) : ℝ) Z) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hW0 hW _) (pow_le_pow_left₀ h0 hQ 2) (pow_nonneg h0 2)
          (pow_nonneg (pow_nonneg (pow_nonneg hb0.le _) _) _)
    _ = b ^ (D.R.m ^ 2 * (2 * n + 5) * D.R.f + (D.R.m ^ 2 + (2 * n + 7) * D.R.m ^ 2) * ((D.R.rS + 1) * D.R.f) * 2) *
          sizeZ D b ((2 * n + 7 : ℕ) : ℝ) Z ^ 2 := by ring
    _ ≤ b ^ ((2 * n + 7) * D.R.m ^ 2 * D.R.f * ((2 * n + 7) * D.R.m)) * sizeZ D b ((2 * n + 7 : ℕ) : ℝ) Z ^ 4 := by
        refine mul_le_mul (pow_le_pow_right₀ hb ?_) (pow_le_pow_right₀ hs1 (by norm_num)) (pow_nonneg hs0 2)
          (pow_nonneg hb0.le _)
        have hexp : (2 * n + 5) + (1 + (2 * n + 7)) * D.R.m ≤ (2 * n + 7) * (2 * n + 7) * D.R.m := by
          nlinarith [Nat.mul_le_mul_left n hm2, Nat.zero_le (n * n * D.R.m), Nat.zero_le (n * D.R.m)]
        have := Nat.mul_le_mul_left (D.R.m ^ 2 * D.R.f) hexp
        have e2 : (D.R.rS + 1) * 2 = D.R.m := by omega
        calc D.R.m ^ 2 * (2 * n + 5) * D.R.f + (D.R.m ^ 2 + (2 * n + 7) * D.R.m ^ 2) * ((D.R.rS + 1) * D.R.f) * 2
            = D.R.m ^ 2 * D.R.f * ((2 * n + 5) + (1 + (2 * n + 7)) * D.R.m) := by rw [← e2]; ring
          _ ≤ D.R.m ^ 2 * D.R.f * ((2 * n + 7) * (2 * n + 7) * D.R.m) := this
          _ = (2 * n + 7) * D.R.m ^ 2 * D.R.f * ((2 * n + 7) * D.R.m) := by ring
end GlobalTheory.GramHeight
