-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_pair_of_three_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:45:13.651628+00:00
-- url     : https://prove2.me/submissions/2e7f6e03-23b4-4b89-95aa-b193dcd4b786

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_85.hex_93.Thm_Formalism_MainNotions_ColumnSystems_Pf_inter_strip
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
import Theorems.hex_f9.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_pair
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_30.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_half_ratio_le_segment_base_of_std
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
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
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc H : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (hU : PairUAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hS : PairSAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (hX : PairXAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : KeptPairAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hI hc j m hm hmA rz ry hd t ht
  have hs := hstd X hD hI hc
  obtain ⟨⟨hP, hK⟩, hjp⟩ := ht
  have hk : 0 < X.k := by unfold Loc.k; positivity
  have hkk : X.k = (X.m : ℝ) + 1 := rfl
  have hLa0 : 0 ≤ X.La C0 := le_trans zero_le_one hs.La1
  have hA0 : (0 : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
    refine le_trans ?_ (hs.half_ratio_le_segment_base_of_std j)
    have := hs.apos
    have := hs.Q1
    positivity
  have he : (X.N1 : ℝ) * X.La C0 / X.k ≤ 1 := by
    have a1 := hs.LaK
    have a2 := hs.de6
    have e : 40 * (X.N1 : ℝ) * X.La C0 / X.k = 40 * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
    rw [e] at a1
    linarith
  have e2 : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k =
      ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
  have hle : (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
    refine le_trans hmA ?_
    rw [e2]
    nlinarith
  have hleZ : ((⌈m⌉₊ : ℕ) : ℤ) ≤ (X.seg C0 CE1 CE2 j).A0 X.p := by exact_mod_cast hle
  set A : ℕ := ((X.seg C0 CE1 CE2 j).A0 X.p - (⌈m⌉₊ : ℤ)).toNat with hA
  have hAz : (A : ℤ) = (X.seg C0 CE1 CE2 j).A0 X.p - (⌈m⌉₊ : ℤ) := Int.toNat_of_nonneg (by omega)
  have hAr : (A : ℝ) = ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) - (⌈m⌉₊ : ℝ) := by exact_mod_cast hAz
  have hA1 : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * (1 - X.N1 * X.La C0 / X.k) ≤ (A : ℝ) := by
    rw [hAr]
    rw [e2] at hmA
    linarith
  have hA2 : (A : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
    rw [hAr]
    have : (0 : ℝ) ≤ (⌈m⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hUi := hU X hD hI hc j rz ry hd A hA1 hA2 t.1 t.2.1 hP hK
  have hSi := hS X hD hI hc j rz ry hd A hA1 hA2 t.1 t.2.1 hP hK
  have hXi := hX X hD hI hc j rz ry hd A hA1 hA2 t.1 t.2.1 hP hK
  have hcap : ∀ l, l ≤ segS X.TT j → ((pairC t.1 l : ℤ) : ℝ) ≤
      ((cap X.p (X.seg C0 CE1 CE2 j) (pairMap C0 CE1 CE2 X j rz ry t).1 l : ℤ) : ℝ) := by
    intro l hl
    have := cap_pair X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) rz ry t.2.1 t.2.2 hP.1 l hl
    have h2 : cap X.p (X.seg C0 CE1 CE2 j) (pairMap C0 CE1 CE2 X j rz ry t).1 l =
        (X.seg C0 CE1 CE2 j).A0 X.p - A + pairC t.1 l := this
    rw [h2]
    push_cast
    linarith
  refine ⟨hd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  ·
    obtain ⟨-, -, t3, -, t5, -, -, -⟩ := pair_top hP.1 i
    have eO : pairO t.1 (clA C0 CE1 CE2 X j rz ry) i = pairW t.1 i.val + pairSg t.1 (clA C0 CE1 CE2 X j rz ry) i := by
      unfold pairSg; ring
    have n0 := Int.toNat_of_nonneg (show 0 ≤ pairO t.1 (clA C0 CE1 CE2 X j rz ry) i by rw [eO]; omega)
    have hσ : ¬ i.val < (X.seg C0 CE1 CE2 j).sigma := by omega
    have eo : (pairMap C0 CE1 CE2 X j rz ry t).1.o i = (pairO t.1 (clA C0 CE1 CE2 X j rz ry) i).toNat := if_neg hσ
    have ew : (pairMap C0 CE1 CE2 X j rz ry t).1.w i = 0 := if_neg hσ
    have esg : (pairMap C0 CE1 CE2 X j rz ry t).1.sg i = 0 := if_neg hσ
    obtain ⟨u1, u2⟩ := hUi i hi
    refine ⟨?_, ?_, ew, esg⟩
    · rw [eo]
      show _ ≤ clA C0 CE1 CE2 X j rz ry i
      omega
    · rw [eo]
      have c1 : (((pairO t.1 (clA C0 CE1 CE2 X j rz ry) i).toNat : ℕ) : ℝ) =
          ((pairO t.1 (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) := by exact_mod_cast n0
      rw [c1]
      have := hcap i.val i.2.le
      show _ ≤ _ + X.La C0 * (clA C0 CE1 CE2 X j rz ry i : ℝ) / X.k
      linarith
  ·
    obtain ⟨-, -, t3, t4, t5, t6, -, -⟩ := pair_top hP.1 i
    have n3 := Int.toNat_of_nonneg t3
    have n5 := Int.toNat_of_nonneg t5
    have eO : pairO t.1 (clA C0 CE1 CE2 X j rz ry) i = pairW t.1 i.val + pairSg t.1 (clA C0 CE1 CE2 X j rz ry) i := by
      unfold pairSg; ring
    have eo : (pairMap C0 CE1 CE2 X j rz ry t).1.o i = 0 := if_pos hi
    have ew : (pairMap C0 CE1 CE2 X j rz ry t).1.w i = (pairW t.1 i.val).toNat := if_pos hi
    have esg : (pairMap C0 CE1 CE2 X j rz ry t).1.sg i = (pairSg t.1 (clA C0 CE1 CE2 X j rz ry) i).toNat := if_pos hi
    obtain ⟨s1, s2⟩ := hSi i hi
    have c5 : (((pairSg t.1 (clA C0 CE1 CE2 X j rz ry) i).toNat : ℕ) : ℝ) =
        ((pairSg t.1 (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) := by exact_mod_cast n5
    have c3 : (((pairW t.1 i.val).toNat : ℕ) : ℝ) = ((pairW t.1 i.val : ℤ) : ℝ) := by exact_mod_cast n3
    refine ⟨eo, ?_, ?_, ?_, ?_⟩
    · rw [ew]
      show _ ≤ clA C0 CE1 CE2 X j rz ry i
      omega
    · rw [esg]
      show _ ≤ clC C0 CE1 CE2 X j rz ry i
      omega
    · rw [ew, esg]
      push_cast
      rw [c3, c5]
      have e3 : ((pairO t.1 (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) =
          ((pairW t.1 i.val : ℤ) : ℝ) + ((pairSg t.1 (clA C0 CE1 CE2 X j rz ry) i : ℤ) : ℝ) := by exact_mod_cast eO
      have h4 := hcap i.val i.2.le
      have h5 : X.La C0 * ((pairC t.1 i.val : ℤ) : ℝ) / X.k ≤
          X.La C0 * ((cap X.p (X.seg C0 CE1 CE2 j) (pairMap C0 CE1 CE2 X j rz ry t).1 i.val : ℤ) : ℝ) / X.k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hLa0) hk.le
      show _ ≤ (clA C0 CE1 CE2 X j rz ry i : ℝ) * (1 + 4 / (X.p : ℝ) ^ 2) +
        X.La C0 * ((cap X.p (X.seg C0 CE1 CE2 j) (pairMap C0 CE1 CE2 X j rz ry t).1 i.val : ℤ) : ℝ) / X.k
      linarith
    · rw [esg, c5]
      exact s2
  ·
    have hd0 := (inter_strip hP.2).2.1
    have eD : pairD t.1 t.2.1 = ∑ x, t.2.1 x - ∑ x : Fin X.m, t.1 (Fin.last _) x.succ := by
      unfold pairD pairTail
      rw [finPos_eq (2 * segS X.TT j + 1) (2 * segS X.TT j + 1) (by omega)]
      rfl
    have nD := Int.toNat_of_nonneg (show 0 ≤ pairD t.1 t.2.1 by rw [eD]; exact hd0)
    have cD : (((pairD t.1 t.2.1).toNat : ℕ) : ℝ) = ((pairD t.1 t.2.1 : ℤ) : ℝ) := by exact_mod_cast nD
    have hB : (0 : ℝ) ≤ ((X.seg C0 CE1 CE2 j).bPlus : ℝ) := Nat.cast_nonneg _
    have hj : (t.2.2 : ℝ) ≤ X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / X.k :=
      le_trans (by exact_mod_cast hjp) (Nat.floor_le (by positivity))
    have hC : ∀ i : Fin (segS X.TT j), (clC C0 CE1 CE2 X j rz ry i : ℝ) ≤
        2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by
      intro i
      obtain ⟨hP0, -, -, -, -⟩ := hs.levels j i
      have hcb := (coarse_bounds (X.aT (segPos X.TT j i)) (X.p ^ (segG X.TT j - (segDists X.TT j).get i)) (ry i)
        (fun c => (hd.1 i c).2) (hd.2.2 i).1 (hd.2.2 i).2).1
      have hw := (hs.winA _ (pos_mem X.TT j i).1).2
      have hkY : 2 / (X.k * X.Y) ≤ 1 := by
        rw [div_le_one (by have := hs.Y1; positivity)]
        have := hs.k5
        have := hs.Y1
        nlinarith
      have ha := hs.apos
      show (clC C0 CE1 CE2 X j rz ry i : ℝ) ≤ 2 * (X.a : ℝ) / ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ)
      rw [le_div_iff₀ hP0]
      refine le_trans hcb (le_trans hw ?_)
      nlinarith
    have hsum : ∑ i, (clC C0 CE1 CE2 X j rz ry i : ℝ) ≤
        ∑ i, 2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := Finset.sum_le_sum fun i _ => hC i
    have hsum0 : (0 : ℝ) ≤ ∑ i, 2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    have hq : X.La C0 / X.k * ∑ i, (clC C0 CE1 CE2 X j rz ry i : ℝ) ≤
        (X.La C0 / X.k + 4 / (X.p : ℝ) ^ 2) * ∑ i, 2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by
      have a1 : X.La C0 / X.k * ∑ i, (clC C0 CE1 CE2 X j rz ry i : ℝ) ≤
          X.La C0 / X.k * ∑ i, 2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have a2 : (0 : ℝ) ≤ 4 / (X.p : ℝ) ^ 2 * ∑ i, 2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by positivity
      nlinarith
    have h4 := hcap (segS X.TT j) le_rfl
    show (((pairD t.1 t.2.1).toNat + t.2.2 : ℕ) : ℝ) ≤
      ((cap X.p (X.seg C0 CE1 CE2 j) (pairMap C0 CE1 CE2 X j rz ry t).1 (segS X.TT j) : ℤ) : ℝ) +
        (X.La C0 / X.k + 4 / (X.p : ℝ) ^ 2) * ∑ i, 2 * (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) +
        X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / X.k
    push_cast
    rw [cD]
    linarith
end Formalism.MainNotions.ColumnSystems.Pf
