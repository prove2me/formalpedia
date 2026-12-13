-- Prove2me | Definitions.hex_ce.hex_fe.Def_VSubmissionRecordFixedOuter
-- name    : VSubmissionRecordFixedOuter
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:42:46.226972+00:00
-- url     : https://prove2.me/theorems/cefe056b-fbdb-5c55-9c1e-01fb584f9361
-- title:
--   Van der Waerden module Submission.Record.FixedOuter
-- statement:
--   Module `Submission.Record.FixedOuter` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_c6.hex_66.Def_VSubmissionRecordOneNinthOuterChoice
import Definitions.hex_cc.hex_09.Def_VSubmissionRecordRepeatAnchor
import Definitions.hex_84.hex_84.Def_VSubmissionRecordTwoTests
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

variable [cfg : FixedCoeff]
open Filter Topology
open scoped Classical

theorem fixed_incidence_margin (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
    ∀ h₀ D : ℕ, 0 < h₀ → h₀ ≤ k ^ 4 →
      (D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) →
      (((h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) : ℕ) : ℝ) ≤
        Real.exp ((fixedScale k : ℝ) * δ) := by
  have hlogBig := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (182 / δ : ℝ))
  filter_upwards [hlogBig, eventually_ge_atTop (10 : ℕ)] with k hlogBig hk
  intro h₀ D hh₀ hh₀k hD
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hkp : 1 ≤ (k : ℝ) ^ (fcA : ℝ) := Real.one_le_rpow hk1 fcApos.le
  have hlogpos : 0 ≤ Real.log k := by positivity
  have hlog : (182 / δ : ℝ) ≤ Real.log k := by simpa using hlogBig
  have hpowerBound : (h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) ≤
      k ^ (88 * D + 6) := by
    have hh₀' : h₀ ≤ k ^ 4 := hh₀k
    have hh₀plus : h₀ + 1 ≤ k ^ 5 := by
      have hk2 : 2 ≤ k := by omega
      have hkpow : 0 < k ^ 4 := by positivity
      have hsmall : k ^ 4 + 1 ≤ 2 * k ^ 4 := by omega
      have hpow : 2 * k ^ 4 ≤ k ^ 5 := by
        calc
          2 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right _ hk2
          _ = k ^ 5 := by rw [pow_succ]; exact Nat.mul_comm _ _
      omega
    have hp4 : (k ^ 4) ^ D = k ^ (4 * D) := (pow_mul k 4 D).symm
    have hp42 : (k ^ 42) ^ (2 * D) = k ^ (84 * D) := by
      calc
        (k ^ 42) ^ (2 * D) = k ^ (42 * (2 * D)) := (pow_mul k 42 (2 * D)).symm
        _ = k ^ (84 * D) := by
          have hexp : 42 * (2 * D) = 84 * D := by omega
          exact congrArg (fun n : ℕ => k ^ n) hexp
    calc
      _ ≤ k ^ 5 * (k ^ 4) ^ D * k * (k ^ 42) ^ (2 * D) := by
        gcongr
      _ = k ^ (88 * D + 6) := by
        rw [hp4, hp42]
        calc
          k ^ 5 * k ^ (4 * D) * k * k ^ (84 * D) =
              (k ^ 5 * k ^ (4 * D)) * (k ^ 1 * k ^ (84 * D)) := by
                simp only [pow_one]
                ac_rfl
          _ = k ^ (5 + 4 * D) * k ^ (1 + 84 * D) := by rw [← pow_add, ← pow_add]
          _ = k ^ ((5 + 4 * D) + (1 + 84 * D)) := by rw [← pow_add]
          _ = k ^ (88 * D + 6) := by
            congr 1
            omega
  have hrealPow : (k : ℝ) ^ (88 * D + 6) =
      Real.exp (((88 * D + 6 : ℕ) : ℝ) * Real.log k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hkpos]
    ring
  have hE : ((88 * D + 6 : ℕ) : ℝ) ≤ 182 * (k : ℝ) ^ (fcA : ℝ) := by
    have hD' := hD
    norm_num at hD' ⊢
    nlinarith [hkp]
  have hceilPow : (k : ℝ) ^ (fcA : ℝ) ≤
      (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceilLog : Real.log k ≤ (⌈Real.log k⌉₊ : ℝ) := Nat.le_ceil _
  have hscale : (k : ℝ) ^ (fcA : ℝ) * (Real.log k) ^ 2 ≤
      (fixedScale k : ℝ) := by
    unfold fixedScale
    push_cast
    calc
      _ ≤ (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) * (Real.log k) ^ 2 :=
        mul_le_mul_of_nonneg_right hceilPow (sq_nonneg _)
      _ ≤ (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) *
          (⌈Real.log k⌉₊ : ℝ) ^ 2 := by gcongr
  have hlogMargin : 182 * Real.log k ≤ (Real.log k)^2 * δ := by
    have hl := (div_le_iff₀ hδ).mp hlog
    linarith [mul_le_mul_of_nonneg_right hl hlogpos]
  have hExponent : ((88 * D + 6 : ℕ) : ℝ) * Real.log k ≤ (fixedScale k : ℝ) * δ := by
    calc
      _ ≤ 182 * (k : ℝ) ^ fcA * Real.log k := mul_le_mul_of_nonneg_right hE hlogpos
      _ ≤ (k : ℝ) ^ fcA * (Real.log k)^2 * δ := by
        linarith [mul_le_mul_of_nonneg_left hlogMargin (Real.rpow_nonneg hkpos.le fcA)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale hδ.le
  calc
    (((h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) : ℕ) : ℝ)
        ≤ (k : ℝ) ^ (88 * D + 6) := by exact_mod_cast hpowerBound
    _ = Real.exp (((88 * D + 6 : ℕ) : ℝ) * Real.log k) := hrealPow
    _ ≤ Real.exp ((fixedScale k : ℝ) * δ) := Real.exp_le_exp.mpr hExponent

theorem fixed_repeat_incidence (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^
          (2 * s.D) : ℕ) : ℝ) ≤
        Real.exp ((fixedScale k : ℝ) * δ) := by
  have hlabels := OneNinthPrimeScale.eventually_mesh_label_card_le
  have hmargin := fixed_incidence_margin δ hδ
  filter_upwards [hlabels, hmargin, eventually_ge_atTop (10 : ℕ)]
    with k hlabels hmargin hk10
  intro s
  have h0pos : 0 < 2 * k := by omega
  have hpow : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ k) 3
  have hpow' : 2 ≤ k ^ 3 := by norm_num at hpow ⊢; omega
  have h0le : 2 * k ≤ k ^ 4 := by
    calc
      2 * k ≤ k ^ 3 * k := Nat.mul_le_mul_right k hpow'
      _ = k ^ 4 := by rw [pow_succ]; rfl
  have hlabel := hlabels s
  have hcoord : ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ≤ k ^ 42 :=
    ShortPeriodIncidence.coordinateBudget_le_pow42 s.mesh _ k hk10 h0le hlabel
  have hcoordpow : ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) ≤
      (k ^ 42) ^ (2 * s.D) := Nat.pow_le_pow_left hcoord _
  have hprod : (2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) ≤
      (2 * k + 1) * (2 * k) ^ s.D * k * (k ^ 42) ^ (2 * s.D) :=
    Nat.mul_le_mul_left _ hcoordpow
  have hmargin' := hmargin (2 * k) s.D h0pos h0le (by
    have hk3 : 3 ≤ k := s.k_lower
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hpow : 1 ≤ (k : ℝ) ^ (fcA : ℝ) :=
      Real.one_le_rpow hk1 fcApos.le
    have hceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
      rw [s.hD]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    linarith)
  have hprodR :
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) : ℕ) : ℝ) ≤
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        (k ^ 42) ^ (2 * s.D) : ℕ) : ℝ) := by exact_mod_cast hprod
  exact hprodR.trans hmargin'

/-- A global count for injective words and a through-label count for repeated
words pay for the two tails in a single local lemma. -/
theorem fixed_outer_choice : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
    Nonempty (OneNinthOuterChoice s) := by
  let ε := 4 * fcE
  have he : 0 < ε := mul_pos (by norm_num) fcEpos
  let δ := ε^2 / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hpow := Scaling.eventually_rpow_log_le (a := 0) (b := fcA)
    (C := 4) (eps := δ) fcApos (by norm_num) hδ
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (2 : ℝ))
  filter_upwards [fixed_word_log δ hδ, fixed_repeat_incidence δ hδ,
      eventually_fixedScale_return_bounds, hpow, hlog] with k hwords hrep hscale hpow hlog s
  have hk3 := s.k_lower
  have hk : 0 < k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hlogk : 2 ≤ Real.log k := hlog
  have hlog2 := Real.log_le_log (by norm_num) hkR
  have hM : fixedScale k ≤ k := by omega
  have hδM : 4 * Real.log k ≤ δ * fixedScale k := by
    simp only [Real.rpow_zero, mul_one] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (fixedScale_ge_dimension k (by linarith)) hδ.le)
  have hlarge : 2 + Real.log 2 ≤ ε^2 * fixedScale k / 2 := by
    unfold δ at hδM
    linarith
  have hpay (x T : ℝ) (hx : x ≤ Real.exp (T * δ)) (ht : (fixedScale k : ℝ) ≤ T) :
      x * Real.exp (-(ε^2 * T / 2)) ≤ 1 / (8 * k) := by
    have hl : Real.log (8 * (k : ℝ)) ≤ δ * T := by
      rw [Real.log_mul (by norm_num) hkpos.ne', show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
      push_cast
      linarith [mul_le_mul_of_nonneg_left ht hδ.le]
    refine (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, one_div, ← Real.exp_log (show (0:ℝ) < 8 * k by positivity), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    unfold δ at *
    linarith
  let n := oneNinthSourceUniformCount s
  let lam := oneNinthSourceDilation k
  have hn : 0 < n := Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)
  let w := oneNinthFullLabelWord s s.mesh lam n hn
  obtain ⟨W, hm, hc⟩ := exists_oneNinth_fullLabelWord_family s s.mesh lam n hn
  let words := W.filter (fun v => ∃ a d : CyclicGroup s.q s.D, w a d = v)
  have hmem (a d : CyclicGroup s.q s.D) : w a d ∈ words :=
    Finset.mem_filter.mpr ⟨hm a d, a,d,rfl⟩
  have hcard : words.card ≤ oneNinthSourceWordBound s := (Finset.card_filter_le _ _).trans hc
  have hcardR : (words.card : ℝ) ≤ oneNinthSourceWordBoundReal s := by
    unfold oneNinthSourceWordBound at hcard
    unfold oneNinthSourceWordBoundReal
    exact_mod_cast hcard
  have hwpos : (0 : ℝ) < words.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hmem 0 0⟩
  have hfirst : (words.card : ℝ) ≤ Real.exp ((k:ℝ) * δ) := by
    rw [mul_comm, ← Real.log_le_iff_le_exp hwpos]
    exact (Real.log_le_log hwpos hcardR).trans (hwords s)
  obtain ⟨color, hcolor⟩ := fixed_two_tests words hk hscale.1 hM ε he hlarge
    (hpay _ _ hfirst (by exact_mod_cast hM)) (hpay _ _ (hrep s) le_rfl) (by
      intro β
      obtain ⟨S,hS,hthrough⟩ := ShortPeriodIncidence.repeat_words_through s.mesh n s.D k hn β
      refine le_trans (Finset.card_le_card ?_) hS
      intro v hv
      obtain ⟨hv, hi, hβ⟩ := Finset.mem_filter.mp hv
      obtain ⟨a,d,rfl⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨i,_,hiβ⟩ := Finset.mem_image.mp hβ
      have hq : 0 < s.q := by have := s.two_le; omega
      have hw : (fun z : Fin k => literalFullLabel s.mesh s.q s.D lam n hn (a + z.val • d)) = w a d := by
        funext z
        simp only [w, oneNinthFullLabelWord, nsmul_eq_mul]
      have ht := hthrough (lam := lam) (a := a) (d := d) hq
      simp only [hw] at ht
      exact ht hi ⟨i,(congrFun hw i).trans hiβ⟩)
  exact ⟨⟨words,color,hmem,hcard,hscale.2.1,hcolor⟩⟩

end OAI.QuantitativeVanDerWaerden


