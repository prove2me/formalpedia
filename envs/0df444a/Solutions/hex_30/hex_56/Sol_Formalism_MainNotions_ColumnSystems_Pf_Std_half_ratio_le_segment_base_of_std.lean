-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.half_ratio_le_segment_base_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:44:34.223061+00:00
-- url     : https://prove2.me/submissions/090f67a0-5e60-4580-ace4-480b81d0ae59

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT)) :
    (X.a : ℝ) / (2 * X.Q) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
  have hA : (X.seg C0 CE1 CE2 j).A0 X.p =
      ⌊((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ)⌋ := rfl
  rw [hA]
  have hp1 := h.p1
  have ha := h.apos
  have hQ1 := h.Q1
  have hQ0 : 0 < X.Q := by linarith
  have hQj1 : (1 : ℝ) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) := by
    push_cast
    exact one_le_pow₀ hp1
  have hQj0 : (0 : ℝ) < ((X.p ^ segG X.TT j : ℕ) : ℝ) := by linarith
  have hQjQ : ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q := by
    push_cast
    exact pow_le_pow_right₀ hp1 (h.segB j).1
  have hε : (X.N1 : ℝ) * X.La C0 / X.k ≤ 1 / 240 := by
    have h1 := h.LaK
    have h2 := h.de6
    have : 40 * (X.N1 : ℝ) * X.La C0 / X.k = 40 * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
    rw [this] at h1
    linarith
  have hN5 : X.E0 C0 CE1 CE2 + X.Q ≤ (X.a : ℝ) / 240 := by
    have h1 := h.N5
    have h2 : X.E0 C0 CE1 CE2 / X.a + X.Q / X.a = (X.E0 C0 CE1 CE2 + X.Q) / X.a := by ring
    rw [h2] at h1
    have h3 : (X.E0 C0 CE1 CE2 + X.Q) / X.a ≤ 1 / 240 := le_trans h1 hε
    have := (div_le_iff₀ ha).mp h3
    linarith
  have hnum : 0 ≤ (X.a : ℝ) - X.E0 C0 CE1 CE2 := by linarith
  have h1 : ((X.a : ℝ) - X.E0 C0 CE1 CE2) / X.Q ≤
      ((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hnum hQj0 hQjQ
  have h2 := Int.sub_one_lt_floor (((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ))
  have h3 : (X.a : ℝ) / (2 * X.Q) ≤ ((X.a : ℝ) - X.E0 C0 CE1 CE2) / X.Q - 1 := by
    rw [div_le_iff₀ (by linarith)]
    have : (((X.a : ℝ) - X.E0 C0 CE1 CE2) / X.Q - 1) * (2 * X.Q) =
        2 * ((X.a : ℝ) - X.E0 C0 CE1 CE2 - X.Q) := by
      field_simp
    rw [this]
    linarith
  linarith
end Std
end Formalism.MainNotions.ColumnSystems.Pf
