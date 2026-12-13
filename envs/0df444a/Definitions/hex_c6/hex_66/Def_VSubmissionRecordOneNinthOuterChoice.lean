-- Prove2me | Definitions.hex_c6.hex_66.Def_VSubmissionRecordOneNinthOuterChoice
-- name    : VSubmissionRecordOneNinthOuterChoice
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:40:13.874299+00:00
-- url     : https://prove2.me/theorems/c666dfb2-aa5d-56c3-b583-3c47ae055f6b
-- title:
--   Van der Waerden module Submission.Record.OneNinthOuterChoice
-- statement:
--   Module `Submission.Record.OneNinthOuterChoice` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_72.hex_7b.Def_VSubmissionRecordOneNinthWordFamily
import Definitions.hex_2b.hex_91.Def_VSubmissionRecordShortPeriodEvents
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Dilation of all endpoint short periods used by the low-entropy run
coding, with the requested progression length as its outer horizon. -/
def oneNinthSourceDilation (k : ℕ) : ℕ :=
  OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k

def oneNinthSourceUniformCount {k : ℕ} (_s : OneNinthPrimeScale k) : ℕ :=
  k ^ 2 * oneNinthSourceDilation k

def oneNinthSourceWordBound {k : ℕ} (s : OneNinthPrimeScale k) : ℕ :=
  (16 * (3 * k ^ 2 * (oneNinthSourceUniformCount s + Fintype.card s.mesh.Label) + 1) ^ 6) ^
    (2 * s.D)

def oneNinthSourceWordBoundReal {k : ℕ} (s : OneNinthPrimeScale k) : ℝ :=
  (16 * (3 * (k : ℝ) ^ 2 *
    ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ^
      (6 : ℕ)) ^ (2 * s.D)

/-- A source-shaped outer coloring on the new prime-power scale. The actual
word family and its arrangement count are fields, and the local coloring
conditions are exactly the pinned `OuterBalanced` conditions. -/
structure OneNinthOuterChoice {k : ℕ} (s : OneNinthPrimeScale k) where
  words : Finset (Fin k → FullLabel s.D
    (Fin (oneNinthSourceUniformCount s)) s.mesh.Label)
  color : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool
  word_mem : ∀ a d : CyclicGroup s.q s.D,
    oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s)
      (by
        have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
        exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)) a d ∈ words
  card_le : words.card ≤ oneNinthSourceWordBound s
  small : 2 * fixedScale k ≤ k
  balanced : ∀ w ∈ words, (k:ℝ)/2 ≤ (lightPositions w (fixedScale k)).card →
    color ∉ shortBad w (fixedScale k) (4*fcE)

/-- In the doubled-cutoff convention U = 2M, light means U*w ≤ 2k. -/
theorem fixed_light_iff (k w : ℕ) : fixedScale k * w ≤ k ↔ (2*fixedScale k)*w ≤ 2*k := by
  rw [mul_assoc]; omega

theorem fixed_all_light {L : Type} [Fintype L] [DecidableEq L] {k M : ℕ}
    (w : Fin k → L) (color : L → Bool)
    (h : (k:ℝ)/2 ≤ (lightPositions w M).card → color ∉ shortBad w M (4*fcE))
    (hl : ∀ β, M * wordMultiplicity w β ≤ k) (b : Bool) :
    fcG * (k:ℝ) ≤ (Finset.univ.filter fun i => color (w i) = b).card := by
  have hall : lightPositions w M = Finset.univ := by ext; simp [lightPositions, hl]
  have hc : ((lightPositions w M).card : ℝ) = k := by simp [hall]
  have ht := short_word_light_color_positions_gt w (4*fcE) 1 (by linarith [fcEsmall]) color
    (h (by rw [hc]; linarith [(Nat.cast_nonneg (α := ℝ) k)])) b (by rw [hc,one_mul])
  rw [hall,one_mul, ← fcGe] at ht
  exact ht.le

theorem OneNinthOuterChoice.rich_or_heavyLabel {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (a d : CyclicGroup s.q s.D) :
    (∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s)
        (by
          have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
          exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)) a d j) = b).card) ∨
    ∃ beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
      k < (k / 2) * (Finset.univ.filter fun j : Fin k =>
        oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s)
          (by
            have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
            exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)) a d j = beta).card := by
  let hn : 0 < oneNinthSourceUniformCount s := by
    dsimp [oneNinthSourceUniformCount]
    exact Nat.mul_pos (pow_pos
      (lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2) (dilation_pos _ _)
  let word := oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
    (oneNinthSourceUniformCount s) hn a d
  by_cases hh : ∃ β, k < (k/2) * wordMultiplicity word β
  · exact Or.inr hh
  left
  push Not at hh
  have hl : ∀ β, fixedScale k * wordMultiplicity word β ≤ k := fun β =>
    (Nat.mul_le_mul_right _ (by have := o.small; omega : fixedScale k ≤ k/2)).trans (hh β)
  intro b
  have h := fixed_all_light word o.color (o.balanced word (o.word_mem a d)) hl b
  have hu := mul_le_mul_of_nonneg_right (show 1/100 ≤ fcG by linarith [fcGe,fcEsmall]) (Nat.cast_nonneg (α := ℝ) k)
  have h' : (k:ℝ) ≤ 100 * (Finset.univ.filter fun i => o.color (word i) = b).card := by linarith
  exact_mod_cast h'

theorem fixed_word_log (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (oneNinthSourceWordBoundReal s) ≤ δ * k := by
  have hsmall := Scaling.eventually_rpow_log_le
    (a := (fcA+(fcA+fcE/2))) (b := 1) (C := 280) (eps := δ)
    (by (try simp only [fcA, fcLoss] at * <;> linarith [fcEpos, fcEsmall, fcCe, fcBe, fcGe])) (by norm_num) hδ
  filter_upwards [hsmall,
      OneNinthPrimeScale.eventually_mesh_label_card_le,
      OAI.QuantitativeVanDerWaerden.eventually_fixedScale_lt_subsqrt,
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ))
          Filter.atTop Filter.atTop)).eventually_ge_atTop (1 : ℝ),
      Filter.eventually_ge_atTop (2 : ℕ)] with k hsmall hlabels hscale hlog hk
  intro s
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hlogk : 1 ≤ Real.log (k : ℝ) := by simpa using hlog
  have hD : (s.D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) := by
    rw [s.hD]
    have hceil := Nat.ceil_lt_add_one
      (Real.rpow_nonneg (Nat.cast_nonneg k) (fcA : ℝ))
    have hone : 1 ≤ (k : ℝ) ^ (fcA : ℝ) := Real.one_le_rpow hk1 fcApos.le
    exact_mod_cast (show (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) ≤
      2 * (k : ℝ) ^ (fcA : ℝ) by linarith)
  have hlabelN : (Fintype.card s.mesh.Label : ℝ) ≤ (k : ℝ) ^ 4 := by
    exact_mod_cast hlabels s
  have hlam : 1 ≤ (oneNinthSourceDilation k : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (dilation_pos (fixedScale k) k))
  have hkpos : (0 : ℝ) < k := by positivity
  have hloglam : Real.log (oneNinthSourceDilation k : ℝ) ≤
      (fixedScale k : ℝ) * Real.log (2 * (k : ℝ)) := by
    exact log_dilation_le (hM := by omega)
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by positivity : (k : ℝ) ≠ 0)]
    have hlog2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk2R
    linarith
  have hloglam' : Real.log (oneNinthSourceDilation k : ℝ) ≤
      2 * (fixedScale k : ℝ) * Real.log k := by
    calc
      _ ≤ (fixedScale k : ℝ) * Real.log (2 * (k : ℝ)) := hloglam
      _ ≤ (fixedScale k : ℝ) * (2 * Real.log k) :=
        mul_le_mul_of_nonneg_left hlog2k (by positivity)
      _ = _ := by ring
  have hN : (oneNinthSourceUniformCount s : ℝ) =
      (k : ℝ) ^ 2 * (oneNinthSourceDilation k : ℝ) := by
    simp [oneNinthSourceUniformCount, oneNinthSourceDilation, Nat.cast_mul,
      Nat.cast_pow]
  have hNlabel : (oneNinthSourceUniformCount s : ℝ) +
      Fintype.card s.mesh.Label ≤ 2 * (k : ℝ) ^ 4 *
        (oneNinthSourceDilation k : ℝ) := by
    rw [hN]
    have hk2pow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      have hpow : 1 ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      calc
        (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := by ring
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (k : ℝ) ^ 4 := by ring
    have hfirst := mul_le_mul_of_nonneg_right hk2pow (by positivity :
      0 ≤ (oneNinthSourceDilation k : ℝ))
    have hsecond := mul_le_mul_of_nonneg_left hlam (by positivity :
      0 ≤ (k : ℝ) ^ 4)
    nlinarith [hlabelN]
  have hbase : 3 * (k : ℝ) ^ 2 *
      ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1 ≤
        7 * (k : ℝ) ^ 6 * (oneNinthSourceDilation k : ℝ) := by
    have hk6 : 1 ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
    have hmul := mul_le_mul_of_nonneg_left hNlabel
      (by positivity : 0 ≤ 3 * (k : ℝ) ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right hk6
      (show 0 ≤ (oneNinthSourceDilation k : ℝ) by positivity)]
  have hlogk_nonneg : 0 ≤ Real.log k := by linarith
  have hlog16 : Real.log 16 ≤ 4 * Real.log k := by
    have hpowNat : 16 ≤ k ^ 4 := by
      have h := Nat.pow_le_pow_left hk 4
      norm_num at h ⊢
      exact h
    have hpow : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hpowNat
    calc
      Real.log 16 ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log (by norm_num) hpow
      _ = 4 * Real.log k := by rw [Real.log_pow]; norm_num
  have hlog7 : Real.log 7 ≤ 3 * Real.log k := by
    have hpowNat : 7 ≤ k ^ 3 := by
      have h := Nat.pow_le_pow_left hk 3
      norm_num at h ⊢
      omega
    have hpow : (7 : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hpowNat
    calc
      Real.log 7 ≤ Real.log ((k : ℝ) ^ 3) := Real.log_le_log (by norm_num) hpow
      _ = 3 * Real.log k := by rw [Real.log_pow]; norm_num
  have hwordlog : Real.log (oneNinthSourceWordBoundReal s) ≤
      2 * (s.D : ℝ) * (58 + 12 * fixedScale k) * Real.log k := by
    have htail : Real.log (3 * (k : ℝ) ^ 2 *
        ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ≤
        Real.log 7 + 6 * Real.log k + Real.log (oneNinthSourceDilation k : ℝ) := by
      calc
        _ ≤ Real.log (7 * (k : ℝ) ^ 6 * (oneNinthSourceDilation k : ℝ)) :=
          Real.log_le_log (by positivity) hbase
        _ = _ := by
          rw [Real.log_mul (by positivity : (7 : ℝ) * (k : ℝ) ^ 6 ≠ 0)
            (by positivity : (oneNinthSourceDilation k : ℝ) ≠ 0),
            Real.log_mul (by norm_num : (7 : ℝ) ≠ 0)
            (by positivity : (k : ℝ) ^ 6 ≠ 0), Real.log_pow]
          norm_num
    have htail' : Real.log (3 * (k : ℝ) ^ 2 *
        ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ≤
        (9 + 2 * (fixedScale k : ℝ)) * Real.log k := by
      nlinarith [htail, hlog7, hloglam', hlogk_nonneg]
    have hlogcount : Real.log (16 *
        (3 * (k : ℝ) ^ 2 *
          ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ^ 6) ≤
        (58 + 12 * (fixedScale k : ℝ)) * Real.log k := by
      have hmainpos : 0 < 3 * (k : ℝ) ^ 2 *
          ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1 := by positivity
      calc
        _ = Real.log 16 + 6 * Real.log (3 * (k : ℝ) ^ 2 *
            ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) := by
          rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0)
            (by exact (pow_pos hmainpos 6).ne'),
            Real.log_pow]
          norm_num
        _ ≤ 4 * Real.log k + 6 * ((9 + 2 * (fixedScale k : ℝ)) * Real.log k) := by
          exact add_le_add hlog16
            (mul_le_mul_of_nonneg_left htail' (by norm_num))
        _ = _ := by ring
    rw [oneNinthSourceWordBoundReal, Real.log_pow]
    calc
      _ = 2 * (s.D : ℝ) * Real.log (16 *
          (3 * (k : ℝ) ^ 2 *
            ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ^ 6) := by
        norm_num [Nat.cast_mul]
      _ ≤ 2 * (s.D : ℝ) * ((58 + 12 * (fixedScale k : ℝ)) * Real.log k) :=
        mul_le_mul_of_nonneg_left hlogcount
          (by exact_mod_cast (Nat.zero_le (2 * s.D)))
      _ = _ := by ring
  have hprod : 2 * (s.D : ℝ) * (58 + 12 * fixedScale k) * Real.log k ≤
      280 * (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) * Real.log k := by
    have hcoef : (58 + 12 * (fixedScale k : ℝ)) ≤
        70 * (fixedScale k : ℝ) := by
      have hscale_pos : 1 ≤ (fixedScale k : ℝ) := by
        have hp := OAI.QuantitativeVanDerWaerden.fixedScale_ge_dimension k hlogk
        have hone : (1 : ℝ) ≤ (k : ℝ) ^ (fcA : ℝ) := Real.one_le_rpow hk1 fcApos.le
        linarith
      nlinarith
    have hbound : 2 * (s.D : ℝ) * (fixedScale k : ℝ) ≤
        4 * (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) := by
      have hpower : (k : ℝ) ^ (fcA : ℝ) *
          (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) = (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) := by
        rw [← Real.rpow_add hkpos]
      calc
        _ ≤ 2 * (2 * (k : ℝ) ^ (fcA : ℝ)) * (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) := by
          gcongr
        _ = 4 * ((k : ℝ) ^ (fcA : ℝ) *
            (k : ℝ) ^ ((fcA + fcE / 2) : ℝ)) := by ring
        _ = 4 * (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) := by rw [hpower]
    calc
      2 * (s.D : ℝ) * (58 + 12 * (fixedScale k : ℝ)) * Real.log k
          ≤ 70 * (2 * (s.D : ℝ) * (fixedScale k : ℝ) * Real.log k) := by
            have hmul := mul_le_mul_of_nonneg_right hcoef hlogk_nonneg
            nlinarith [hmul]
      _ ≤ 70 * (4 * (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) * Real.log k) := by
            gcongr
      _ = 280 * (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) * Real.log k := by ring
  have hsmall' : 280 * (k : ℝ) ^ ((fcA+(fcA+fcE/2)) : ℝ) * Real.log k ≤ δ * k := by
    simpa using hsmall
  exact hwordlog.trans (hprod.trans hsmall')

theorem eventually_oneNinthOuterWord_log_small :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (oneNinthSourceWordBoundReal s) ≤ (k : ℝ) / 1280 := by
  filter_upwards [fixed_word_log (1 / 1280) (by norm_num)] with k h s
  linarith [h s]

end
end OAI.QuantitativeVanDerWaerden


