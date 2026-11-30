-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.SegHyp.top_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:34.426484+00:00
-- url     : https://prove2.me/submissions/48e886e3-9b67-4d27-8e6d-f8c42ce755b7

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Theorems.hex_4e.hex_d2.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarseA_mul
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_ec.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_top_degree_le_two_b
import Theorems.hex_5e.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_Pcap
import Theorems.hex_17.hex_e4.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_de0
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace SegHyp
theorem _root_.solution (H : SegHyp p S b' de be aS Q) {aTop : Fin s → ℕ} {b : SegBlock s r}
    (hK : Kept p r S aTop b) (i : Fin s) :
    (p : ℝ) ^ (S.G - S.d i) * (oEff S b i : ℝ) ≤
      min (S.bTop i : ℝ) (aS / (p : ℝ) ^ (S.d i)) + errTop p r S b' := by
  have hp5 := H.p0
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hb := H.bpos
  have hLa := H.La0
  have hde0 := H.de0
  have hde6 := H.de6
  have hbe0 := H.be0
  have hbeLe := H.beLe
  have hk : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have ha0 : (0 : ℝ) ≤ (S.a : ℝ) := Nat.cast_nonneg _
  have hP0 : 0 < (p : ℝ) ^ (S.G - S.d i) := by positivity
  have hx0 : 0 < (p : ℝ) ^ (S.d i) := by positivity
  have hxp : (p : ℝ) ≤ (p : ℝ) ^ (S.d i) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (S.d i) := pow_le_pow_right₀ hp1 (H.dlt i).1
  have hcap := H.Pcap b i
  have hA := coarseA_mul p S b i
  have hB2 := H.top_degree_le_two_b i
  have hband := H.band (S.d i) (H.dodd i)
  have hab0 : 0 ≤ (S.a : ℝ) / b' := by positivity
  have hax : (S.a : ℝ) / (p : ℝ) ^ (S.d i) ≤ (S.a : ℝ) / p := div_le_div_of_nonneg_left ha0 hp0 hxp
  unfold errTop
  by_cases hs : (i : ℕ) < S.sigma
  · obtain ⟨-, -, -, hsum, -⟩ := hK.2.2.1 i hs
    have hlt := (H.sig i).mp hs
    have hlo : (p : ℝ) ^ (S.d i) < ((S.a : ℝ) / b') * (1 - 2 * de) := by
      by_contra hcon
      exact hband ⟨not_lt.mp hcon, by nlinarith⟩
    have hxb : (p : ℝ) ^ (S.d i) * b' < (S.a : ℝ) * (1 - 2 * de) := by
      have e : ((S.a : ℝ) / b') * (1 - 2 * de) = (S.a : ℝ) * (1 - 2 * de) / b' := by ring
      rw [e, lt_div_iff₀ hb] at hlo
      exact hlo
    have hbi : (S.bTop i : ℝ) ≤ aS / (p : ℝ) ^ (S.d i) := by
      rw [le_div_iff₀ hx0]
      have h1 : (S.bTop i : ℝ) * (p : ℝ) ^ (S.d i) ≤ (1 + be) * ((p : ℝ) ^ (S.d i) * b') := by
        have := mul_le_mul_of_nonneg_right (H.bT i).2 hx0.le
        linarith
      have h2 : (1 + be) * ((p : ℝ) ^ (S.d i) * b') ≤ (1 + be) * ((S.a : ℝ) * (1 - 2 * de)) :=
        mul_le_mul_of_nonneg_left hxb.le (by linarith)
      have h3 : (1 + be) * (1 - 2 * de) ≤ 1 := by nlinarith [mul_nonneg hbe0 hde0]
      have h4 : (1 + be) * ((S.a : ℝ) * (1 - 2 * de)) ≤ (S.a : ℝ) := by
        have := mul_le_mul_of_nonneg_left h3 ha0
        linarith
      linarith [H.aS]
    rw [min_eq_left hbi]
    have hoe : (oEff S b i : ℝ) = ((b.w i + b.sg i : ℕ) : ℝ) := by
      unfold oEff
      rw [if_pos hs]
    rw [hoe]
    have hm := mul_le_mul_of_nonneg_left hsum hP0.le
    have e1 : (p : ℝ) ^ (S.G - S.d i) * ((coarseA p S b i : ℝ) * (1 + 4 / (p : ℝ) ^ 2) +
        S.La * (cap p S b i : ℝ) / ((r : ℝ) + 1)) =
        ((coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i)) * (1 + 4 / (p : ℝ) ^ 2) +
        S.La / ((r : ℝ) + 1) * ((p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ)) := by ring
    rw [e1] at hm
    have h5 : ((coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i)) * (1 + 4 / (p : ℝ) ^ 2) ≤
        (S.bTop i : ℝ) + 8 * (b' / (p : ℝ) ^ 2) := by
      have h51 : ((coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i)) * (1 + 4 / (p : ℝ) ^ 2) ≤
          (S.bTop i : ℝ) * (1 + 4 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hA (by positivity)
      have h52 : (S.bTop i : ℝ) * (4 / (p : ℝ) ^ 2) ≤ (2 * b') * (4 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hB2 (by positivity)
      have e : (2 * b') * (4 / (p : ℝ) ^ 2) = 8 * (b' / (p : ℝ) ^ 2) := by ring
      linarith
    have h6 : S.La / ((r : ℝ) + 1) * ((p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ)) ≤
        S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) + 2 * (S.La * b' / ((p : ℝ) * ((r : ℝ) + 1))) := by
      have h61 : S.La / ((r : ℝ) + 1) * ((p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ)) ≤
          S.La / ((r : ℝ) + 1) * ((S.a : ℝ) / p + 2 * (b' / p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : S.La / ((r : ℝ) + 1) * ((S.a : ℝ) / p + 2 * (b' / p)) =
          S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) + 2 * (S.La * b' / ((p : ℝ) * ((r : ℝ) + 1))) := by
        field_simp
      linarith
    have n1 : 0 ≤ b' / (p : ℝ) := by positivity
    have n2 : 0 ≤ S.La * b' / ((r : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨-, hoc, -, -⟩ := hK.2.1 i (not_lt.mp hs)
    have hge : (S.a : ℝ) / b' ≤ (p : ℝ) ^ (S.d i) := not_lt.mp (fun h => hs ((H.sig i).mpr h))
    have hhi : ((S.a : ℝ) / b') * (1 + 2 * de) < (p : ℝ) ^ (S.d i) := by
      by_contra hcon
      exact hband ⟨by nlinarith, not_lt.mp hcon⟩
    have hxb : (S.a : ℝ) * (1 + 2 * de) < (p : ℝ) ^ (S.d i) * b' := by
      have e : ((S.a : ℝ) / b') * (1 + 2 * de) = (S.a : ℝ) * (1 + 2 * de) / b' := by ring
      rw [e, div_lt_iff₀ hb] at hhi
      exact hhi
    have hmin : (S.a : ℝ) / (p : ℝ) ^ (S.d i) ≤ min (S.bTop i : ℝ) (aS / (p : ℝ) ^ (S.d i)) := by
      apply le_min
      · rw [div_le_iff₀ hx0]
        have h1 : (1 - be) * ((p : ℝ) ^ (S.d i) * b') ≤ (S.bTop i : ℝ) * (p : ℝ) ^ (S.d i) := by
          have := mul_le_mul_of_nonneg_right (H.bT i).1 hx0.le
          linarith
        have h2 : (1 - be) * ((S.a : ℝ) * (1 + 2 * de)) ≤ (1 - be) * ((p : ℝ) ^ (S.d i) * b') :=
          mul_le_mul_of_nonneg_left hxb.le (by linarith)
        have h3 : 1 ≤ (1 - be) * (1 + 2 * de) := by nlinarith [mul_nonneg hbe0 hde0, mul_nonneg hde0 hde0]
        have h4 : (S.a : ℝ) ≤ (1 - be) * ((S.a : ℝ) * (1 + 2 * de)) := by
          have := mul_le_mul_of_nonneg_left h3 ha0
          linarith
        linarith
      · exact div_le_div_of_nonneg_right H.aS hx0.le
    have hoe : (oEff S b i : ℝ) = (b.o i : ℝ) := by
      unfold oEff
      rw [if_neg hs]
    rw [hoe]
    have hm := mul_le_mul_of_nonneg_left hoc hP0.le
    have e1 : (p : ℝ) ^ (S.G - S.d i) * ((cap p S b i : ℝ) + S.La * (coarseA p S b i : ℝ) / ((r : ℝ) + 1)) =
        (p : ℝ) ^ (S.G - S.d i) * (cap p S b i : ℝ) +
        S.La / ((r : ℝ) + 1) * ((coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i)) := by ring
    rw [e1] at hm
    have h6 : S.La / ((r : ℝ) + 1) * ((coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i)) ≤
        2 * (S.La * b' / ((r : ℝ) + 1)) := by
      have h61 : S.La / ((r : ℝ) + 1) * ((coarseA p S b i : ℝ) * (p : ℝ) ^ (S.G - S.d i)) ≤
          S.La / ((r : ℝ) + 1) * (2 * b') := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : S.La / ((r : ℝ) + 1) * (2 * b') = 2 * (S.La * b' / ((r : ℝ) + 1)) := by ring
      linarith
    have n1 : 0 ≤ b' / (p : ℝ) ^ 2 := by positivity
    have n2 : 0 ≤ S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) := by positivity
    have n3 : 0 ≤ S.La * b' / ((p : ℝ) * ((r : ℝ) + 1)) := by positivity
    linarith
end SegHyp
end Formalism.MainNotions.ColumnSystems.Pf
