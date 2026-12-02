-- Prove2me | solution 1 for ValiantModel.theorem_1_1_characterization
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:16:44.597254+00:00
-- url     : https://prove2.me/submissions/e2a80fa6-f209-46fb-ae7b-fd853724a770
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8d.hex_e5.Def_HighDimProb_Chaining_VcDim
import Definitions.hex_24.hex_73.Def_ValiantModel_Learnable
import Definitions.hex_2c.hex_a7.Def_ValiantModel_IsCompressionScheme
import Definitions.hex_72.hex_9e.Def_ValiantModel_IsCompressionRate
import Definitions.hex_96.hex_eb.Def_ValiantModel_ProtocolShape
import Theorems.hex_19.hex_39.Thm_ValiantModel_theorem_4_6
import Theorems.hex_fa.hex_f6.Thm_ValiantModel_theorem_4_9
import Theorems.hex_21.hex_91.Thm_ValiantModel_theorem_4_10

section
open HighDimProb.Chaining

namespace ValiantModel.Dev.Goal

theorem logb_two_le (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem card_point (d : ℕ) : Fintype.card (Point d) = 2 ^ d := by
  simp [Point, Fintype.card_fun]

theorem ceil_le_two_mul (d : ℕ) (hd : 1 ≤ d) (S : Finset (Point d)) (hS : S.Nonempty) :
    1 + ⌈Real.logb (3 / 2) (S.card : ℝ)⌉₊ ≤ 3 * d := by
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hS
  have hle : (S.card : ℝ) ≤ (3 / 2 : ℝ) ^ ((2 * d : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]
    have : (S.card : ℝ) ≤ 2 ^ d := by
      have := Finset.card_le_univ S
      rw [card_point] at this
      exact_mod_cast this
    refine this.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h2 : Real.logb (3 / 2) (S.card : ℝ) ≤ ((2 * d : ℕ) : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hpos).2 hle
  have : ⌈Real.logb (3 / 2) (S.card : ℝ)⌉₊ ≤ 2 * d := Nat.ceil_le.2 (by exact_mod_cast h2)
  omega

theorem fwd (H : ConceptSequence) (hL : Learnable H) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ S : Finset (Point d), (positiveVS (H d) S).Nonempty →
      ∃ σS : Strategy d, σS.depth ≤ C * d ^ k ∧ IsCompressionScheme (H d) S σS := by
  obtain ⟨C6, hC6, h6⟩ := theorem_4_6
  obtain ⟨Cv, kv, hv⟩ := (theorem_4_10 H).2 hL
  obtain ⟨L, m, hc, Cm, k, hm⟩ := hL
  refine ⟨⌈3 * C6 * Cv * (Cm * 54 ^ k + 1)⌉₊, k + kv + 2, fun d hd S hV => ?_⟩
  obtain ⟨qd, hqd, hS⟩ := h6 H L m hc d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨.leaf, by simp [Strategy.depth], ?_⟩
    intro h0 _ x hx; simp at hx
  obtain ⟨-, σS, hσ, hcs⟩ := hS S hSne hV
  refine ⟨σS, ?_, hcs⟩
  have hlog := ceil_le_two_mul d hd S hSne
  -- the real bound
  have hm' : (m d (1 / 18) (1 / 3) : ℝ) ≤ Cm * (54 * d) ^ k := by
    have := hm d hd (1 / 18) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (d : ℝ) / ((1 / 18) * (1 / 3)) = 54 * d := by ring
    rwa [e] at this
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ hd1
  have ha : (((max (m d (1 / 18) (1 / 3)) 1 : ℕ)) : ℝ) ≤ (Cm * 54 ^ k + 1) * (d : ℝ) ^ k := by
    rw [Nat.cast_max]
    have hCm : (0 : ℝ) ≤ Cm * 54 ^ k := by positivity
    refine max_le ?_ ?_
    · calc (m d (1 / 18) (1 / 3) : ℝ) ≤ Cm * (54 * d) ^ k := hm'
        _ = Cm * 54 ^ k * (d : ℝ) ^ k := by rw [mul_pow]; ring
        _ ≤ _ := by nlinarith
    · simp only [Nat.cast_one]; nlinarith
  have hvc : ((vcDim (H d)).toNat : ℝ) ≤ Cv * (d : ℝ) ^ kv := by exact_mod_cast hv d hd
  have hq2 : (qd : ℝ) ≤ ((Cm * 54 ^ k + 1) * (d : ℝ) ^ k) * (C6 * (d * (Cv * (d : ℝ) ^ kv))) := by
    refine hqd.trans ?_
    have h0 : (0 : ℝ) ≤ C6 * (d * ((vcDim (H d)).toNat : ℝ)) := by positivity
    have hp : (0 : ℝ) ≤ (Cm * 54 ^ k + 1) * (d : ℝ) ^ k := by positivity
    calc _ ≤ ((Cm * 54 ^ k + 1) * (d : ℝ) ^ k) * (C6 * (d * ((vcDim (H d)).toNat : ℝ))) :=
          mul_le_mul_of_nonneg_right ha h0
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hp
          apply mul_le_mul_of_nonneg_left _ hC6.le
          exact mul_le_mul_of_nonneg_left hvc hd0
  have hdep : (σS.depth : ℝ) ≤ (qd : ℝ) * (3 * d) := by
    have : σS.depth ≤ qd * (3 * d) := hσ.trans (Nat.mul_le_mul_left _ hlog)
    exact_mod_cast this
  have hCm0 : (0 : ℝ) ≤ Cm := Nat.cast_nonneg _
  have hfin : (σS.depth : ℝ) ≤ (3 * C6 * Cv * (Cm * 54 ^ k + 1)) * (d : ℝ) ^ (k + kv + 2) := by
    calc (σS.depth : ℝ) ≤ (qd : ℝ) * (3 * d) := hdep
      _ ≤ (((Cm * 54 ^ k + 1) * (d : ℝ) ^ k) * (C6 * (d * (Cv * (d : ℝ) ^ kv)))) * (3 * d) :=
          mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = (3 * C6 * Cv * (Cm * 54 ^ k + 1)) * (d : ℝ) ^ (k + kv + 2) := by ring
  have hk : (3 * C6 * Cv * (Cm * 54 ^ k + 1)) ≤ (⌈3 * C6 * Cv * (Cm * 54 ^ k + 1)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hpw : (0 : ℝ) ≤ (d : ℝ) ^ (k + kv + 2) := by positivity
  have : (σS.depth : ℝ) ≤ (⌈3 * C6 * Cv * (Cm * 54 ^ k + 1)⌉₊ : ℝ) * (d : ℝ) ^ (k + kv + 2) :=
    hfin.trans (mul_le_mul_of_nonneg_right hk hpw)
  exact_mod_cast this

theorem bound_B (C9 C : ℝ) (hC9 : 0 < C9) (hC : 0 ≤ C) (k : ℕ) (d : ℕ) (hd : 1 ≤ d) (ε δ : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    C9 * ((((d : ℝ) * ((C * (d : ℝ) ^ k : ℝ)) + Real.logb 2 (1 / δ)) / ε) *
        Real.logb 2 (max ((((d : ℝ) * ((C * (d : ℝ) ^ k : ℝ)) + Real.logb 2 (1 / δ)) / ε)) 1)) ≤
      (2 * C9 * (C + 2) ^ 2) * ((d : ℝ) / (ε * δ)) ^ (2 * k + 4) := by
  set u : ℝ := (d : ℝ) / (ε * δ) with hu
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  have hu1 : 1 ≤ u := by
    rw [hu, one_le_div hεδ]; nlinarith
  have hdu : (d : ℝ) ≤ u := by
    have h1 : ε * δ ≤ 1 := by nlinarith
    rw [hu, le_div_iff₀ hεδ]; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ d)]
  have hεu : 1 / ε ≤ u := by
    rw [hu, div_le_div_iff₀ hε hεδ]; nlinarith
  have hδu : 1 / δ ≤ u := by
    rw [hu, div_le_div_iff₀ hδ hεδ]; nlinarith
  have hlog : Real.logb 2 (1 / δ) ≤ 2 * u := by
    have := logb_two_le (1 / δ) (by positivity); linarith
  have hlog0 : 0 ≤ Real.logb 2 (1 / δ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  set A : ℝ := (((d : ℝ) * ((C * (d : ℝ) ^ k : ℝ)) + Real.logb 2 (1 / δ)) / ε) with hA
  have hupow : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have hdk : (d : ℝ) ^ k ≤ u ^ k := pow_le_pow_left₀ (by linarith) hdu k
  have hA0 : 0 ≤ A := by
    rw [hA]; positivity
  have hA' : A ≤ (C + 2) * u ^ (k + 2) := by
    have h1 : (d : ℝ) * (C * (d : ℝ) ^ k) ≤ C * u ^ (k + 1) := by
      calc (d : ℝ) * (C * (d : ℝ) ^ k) = C * ((d : ℝ) * (d : ℝ) ^ k) := by ring
        _ ≤ C * (u * u ^ k) := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact mul_le_mul hdu hdk (by positivity) (by linarith)
        _ = C * u ^ (k + 1) := by ring
    have h2 : A ≤ (C * u ^ (k + 1) + 2 * u) * u := by
      rw [hA, div_eq_mul_one_div]
      calc _ ≤ (C * u ^ (k + 1) + 2 * u) * (1 / ε) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hεu (by positivity)
    refine h2.trans ?_
    have e1 : u ^ 2 ≤ u ^ (k + 2) := pow_le_pow_right₀ hu1 (by omega)
    calc (C * u ^ (k + 1) + 2 * u) * u = C * u ^ (k + 2) + 2 * u ^ 2 := by ring
      _ ≤ (C + 2) * u ^ (k + 2) := by nlinarith
  have hA1 : 1 ≤ (C + 2) * u ^ (k + 2) := by
    have := hupow (k + 2); nlinarith
  have hlogA : Real.logb 2 (max A 1) ≤ 2 * ((C + 2) * u ^ (k + 2)) := by
    have := logb_two_le (max A 1) (by positivity)
    have hm : max A 1 ≤ (C + 2) * u ^ (k + 2) := max_le hA' hA1
    linarith
  have hlogA0 : 0 ≤ Real.logb 2 (max A 1) := Real.logb_nonneg (by norm_num) (le_max_right _ _)
  calc C9 * (A * Real.logb 2 (max A 1)) ≤ C9 * (((C + 2) * u ^ (k + 2)) * (2 * ((C + 2) * u ^ (k + 2)))) := by
        apply mul_le_mul_of_nonneg_left _ hC9.le
        exact mul_le_mul hA' hlogA hlogA0 (by linarith)
    _ = (2 * C9 * (C + 2) ^ 2) * u ^ (2 * k + 4) := by ring

theorem bwd (H : ConceptSequence)
    (h : ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ S : Finset (Point d), (positiveVS (H d) S).Nonempty →
      ∃ σS : Strategy d, σS.depth ≤ C * d ^ k ∧ IsCompressionScheme (H d) S σS) :
    Learnable H := by
  obtain ⟨C, k, hC⟩ := h
  obtain ⟨C9, hC9, h9⟩ := (theorem_4_9).2
  obtain ⟨L, hL⟩ := h9 H (fun d => C * d ^ k) (by
    intro d hd S hV
    obtain ⟨σS, hσ, hcs⟩ := hC d hd S hV
    refine ⟨σS, hσ.trans ?_, hcs⟩
    exact Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨L, fun d ε δ =>
    ⌈C9 * ((((d : ℝ) * ((C * d ^ k : ℕ) : ℝ) + Real.logb 2 (1 / δ)) / ε) *
      Real.logb 2 (max ((((d : ℝ) * ((C * d ^ k : ℕ) : ℝ) + Real.logb 2 (1 / δ)) / ε)) 1))⌉₊,
    ?_, ?_⟩
  · intro d hd ε δ hε hε1 hδ hδ1
    obtain ⟨hw, hg⟩ := hL d hd ε δ hε hε1 hδ hδ1
    refine ⟨fun p hp => ?_, hg⟩
    obtain ⟨h1, h2⟩ := hw p hp
    exact ⟨h1.trans (Nat.le_ceil _), h2.trans (Nat.le_ceil _)⟩
  · refine ⟨⌈2 * C9 * ((C : ℝ) + 2) ^ 2⌉₊ + 1, 2 * k + 4, fun d hd ε δ hε hε1 hδ hδ1 => ?_⟩
    have hb := bound_B C9 C hC9 (Nat.cast_nonneg _) k d hd ε δ hε hε1 hδ hδ1
    have e : (((C * d ^ k : ℕ)) : ℝ) = (C : ℝ) * (d : ℝ) ^ k := by push_cast; ring
    beta_reduce
    rw [e]
    set u : ℝ := (d : ℝ) / (ε * δ)
    have hu1 : 1 ≤ u := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      show 1 ≤ (d : ℝ) / (ε * δ)
      rw [one_le_div (mul_pos hε hδ)]; nlinarith
    have hup : 1 ≤ u ^ (2 * k + 4) := one_le_pow₀ hu1
    have hc := Nat.ceil_lt_add_one (a := C9 * ((((d : ℝ) * ((C : ℝ) * (d : ℝ) ^ k) + Real.logb 2 (1 / δ)) / ε) *
      Real.logb 2 (max ((((d : ℝ) * ((C : ℝ) * (d : ℝ) ^ k) + Real.logb 2 (1 / δ)) / ε)) 1)))
      (by
        have hlog0 : 0 ≤ Real.logb 2 (1 / δ) := by
          apply Real.logb_nonneg (by norm_num)
          rw [le_div_iff₀ hδ]; linarith
        have : 0 ≤ ((d : ℝ) * ((C : ℝ) * (d : ℝ) ^ k) + Real.logb 2 (1 / δ)) / ε := by positivity
        have h2 : 0 ≤ Real.logb 2 (max ((((d : ℝ) * ((C : ℝ) * (d : ℝ) ^ k) + Real.logb 2 (1 / δ)) / ε)) 1) :=
          Real.logb_nonneg (by norm_num) (le_max_right _ _)
        positivity)
    have hk := Nat.le_ceil (2 * C9 * ((C : ℝ) + 2) ^ 2)
    push_cast
    calc _ ≤ _ := hc.le
      _ ≤ (2 * C9 * ((C : ℝ) + 2) ^ 2) * u ^ (2 * k + 4) + 1 := by linarith
      _ ≤ (⌈2 * C9 * ((C : ℝ) + 2) ^ 2⌉₊ + 1) * u ^ (2 * k + 4) := by
          have : (0 : ℝ) ≤ 2 * C9 * ((C : ℝ) + 2) ^ 2 := by positivity
          nlinarith

end ValiantModel.Dev.Goal

namespace ValiantModel

theorem chk_theorem_1_1_characterization (H : ConceptSequence) :
    Learnable H ↔
      ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ S : Finset (Point d), (positiveVS (H d) S).Nonempty →
        ∃ σS : Strategy d, σS.depth ≤ C * d ^ k ∧ IsCompressionScheme (H d) S σS :=
  ⟨Dev.Goal.fwd H, Dev.Goal.bwd H⟩

end ValiantModel
end

theorem solution : type_of% @ValiantModel.chk_theorem_1_1_characterization := @ValiantModel.chk_theorem_1_1_characterization
