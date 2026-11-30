-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_three_le_1cebeeeaa07f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:00.570229+00:00
-- url     : https://prove2.me/submissions/872f2d21-b245-42b8-a1c8-3dc4f6271f77

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_da.hex_cb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {c : ℝ} (hc : 1 ≤ c) (Z : GramM D) : (3 : ℝ) ^ D.R.f ≤ HHZ D large₂.sc.b c Z := by
  have hb := d_two_le_b D large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  have hm2 : (2 : ℝ) ≤ D.R.m := by rw [rows_m_cast]; have : (0 : ℝ) ≤ D.R.rS := by positivity
                                   linarith
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have h2 : 1 ≤ sizeZ D large₂.sc.b c Z ^ 4 := one_le_pow₀ (rows_one_le_sizeZ _ _ _)
  have hE : ((2 * D.R.f : ℕ) : ℝ) ≤ c * (D.R.m : ℝ) ^ 2 * D.R.f * (c * D.R.m) := by
    have e : c * (D.R.m : ℝ) ^ 2 * D.R.f * (c * D.R.m) = (c ^ 2 * (D.R.m : ℝ) ^ 3) * D.R.f := by ring
    rw [e]; push_cast
    have h8 : (2 : ℝ) ≤ c ^ 2 * (D.R.m : ℝ) ^ 3 := by
      have a1 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ hc
      have a2 : (2 : ℝ) ≤ (D.R.m : ℝ) ^ 3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ D.R.m) (by linarith : (0:ℝ) ≤ D.R.m)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h8 hf0
  have h1 : (3 : ℝ) ^ D.R.f ≤ (large₂.sc.b ^ (c * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (c * (D.R.m : ℝ)) := by
    rw [← Real.rpow_mul hb0.le]
    calc (3 : ℝ) ^ D.R.f ≤ (large₂.sc.b ^ 2) ^ D.R.f := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
      _ = large₂.sc.b ^ ((2 * D.R.f : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hE
  unfold HHZ
  calc (3 : ℝ) ^ D.R.f ≤ (large₂.sc.b ^ (c * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ (c * (D.R.m : ℝ)) * 1 := by rw [mul_one]; exact h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
end Formalism.MainNotions.BridgeLemma₂
