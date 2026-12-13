-- Prove2me | Definitions.hex_d0.hex_fc.Def_VSubmissionRecordNoRepeatAsymptotics
-- name    : VSubmissionRecordNoRepeatAsymptotics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:59:12.049382+00:00
-- url     : https://prove2.me/theorems/d0fcaadb-7b5e-58bc-9019-4987584bbcac
-- title:
--   Van der Waerden module Submission.Record.NoRepeatAsymptotics
-- statement:
--   Module `Submission.Record.NoRepeatAsymptotics` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_82.hex_67.Def_VSubmissionRecordOneNinthNoRepeat
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter Topology

/-- Exact rank-uniform balance for the certificate and progression-count
branches. This verifies the scalar cancellation used by the archived two-case
rich-event route; it does not provide either combinatorial count. -/
theorem oneNinth_ranked_split_margin_identity (κ : ℚ) :
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    (fcBq : ℚ) * θ - κ * (fcCq : ℚ) =
        ((fcGq : ℚ) * (fcBq : ℚ) - 2 * (fcCq : ℚ)) / 2 ∧
      (fcBq : ℚ) * ((fcGq : ℚ) - θ) -
          (2 - κ) * (fcCq : ℚ) =
        ((fcGq : ℚ) * (fcBq : ℚ) - 2 * (fcCq : ℚ)) / 2 := by
  dsimp
  constructor <;> field_simp [fcBqpos.ne'] <;> ring

theorem oneNinth_ranked_split_margin_pos :
    0 < ((fcGq : ℚ) * (fcBq : ℚ) - 2 * (fcCq : ℚ)) / 2 := by
  exact fcMuQpos

/-- The balanced rich-event split uses a valid tail fraction for every
normalized digit rank in `[0,1]`. -/
theorem oneNinth_ranked_split_theta_range (κ : ℚ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
      (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
    0 < θ ∧ θ < fcGq := by
  obtain ⟨_,h,h',_,_⟩ := rank_split_margin fcBq fcGq fcCq κ fcBqpos fcCqpos fcMargin hκ0 hκ1
  exact ⟨h,h'⟩

/-- A generic entropy-versus-tail comparison for a squared cyclic volume.
The dimension contributes the `k^(a)` factor, the logarithmic modulus
bound contributes `k^(1-a) log k`, and a rich Bernoulli tail contributes
`p^n`. The strict scalar margin is kept as an explicit hypothesis so the
lemma can be reused with different checked parameter choices. -/
theorem cyclicVolume_mul_bernoulliTail_lt_one
    {k D q n : ℕ} {p α β γ τ δ : ℝ}
    (hk : 1 < k) (hq : 1 ≤ q) (hp : 0 < p)
    (hβ : 0 ≤ β) (_hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hδγ : δ < γ) (hmargin : 2 * β * α < τ * (γ - δ))
    (hD : (D : ℝ) ≤ β * (k : ℝ) ^ (fcA : ℝ))
    (hqlog : Real.log (q : ℝ) ≤ α * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k)
    (hn : τ * (k : ℝ) ≤ n)
    (hplog : Real.log p ≤ -(γ - δ) * Real.log k) :
    ((q ^ (2 * D) : ℕ) : ℝ) * p ^ n < 1 ∧
      ((q ^ (2 * D) : ℕ) : ℝ) * p ^ n ≤
        Real.exp (-((τ * (γ - δ) - 2 * β * α) *
          (k : ℝ) * Real.log k)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hklog : 0 ≤ Real.log k :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by norm_num) hqR
  have hqlog0 : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hpLog0 : Real.log p ≤ 0 := by
    calc
      Real.log p ≤ -(γ - δ) * Real.log k := hplog
      _ ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hδγ)) hklog]
  have hDlog : 2 * (D : ℝ) * Real.log q ≤
      2 * β * α * (k : ℝ) * Real.log k := by
    have hstep1 := mul_le_mul_of_nonneg_right hD hqlog0
    have hcoef : 0 ≤ 2 * β * (k : ℝ) ^ (fcA : ℝ) := by positivity
    have hstep2 := mul_le_mul_of_nonneg_left hqlog hcoef
    have hpow : (k : ℝ) ^ (fcA : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) = k := by
      rw [← Real.rpow_add hkpos]
      rw [show fcA + (1 - fcA) = 1 by ring, Real.rpow_one]
    calc
      2 * (D : ℝ) * Real.log q ≤
          2 * (β * (k : ℝ) ^ (fcA : ℝ)) * Real.log q := by
        calc
          _ = 2 * ((D : ℝ) * Real.log q) := by ring
          _ ≤ 2 * (β * (k : ℝ) ^ (fcA : ℝ) * Real.log q) :=
            mul_le_mul_of_nonneg_left hstep1 (by norm_num)
          _ = _ := by ring
      _ ≤ 2 * β * (k : ℝ) ^ (fcA : ℝ) *
          (α * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) := by
        calc
          _ = 2 * β * (k : ℝ) ^ (fcA : ℝ) * Real.log q := by ring
          _ ≤ _ := hstep2
      _ = 2 * β * α * (k : ℝ) * Real.log k := by
        calc
          _ = 2 * β * α * ((k : ℝ) ^ (fcA : ℝ) *
              (k : ℝ) ^ ((1 - fcA) : ℝ)) * Real.log k := by ring
          _ = _ := by rw [hpow]
  have hnR : τ * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htail : (n : ℝ) * Real.log p ≤
      -(τ * (γ - δ) * (k : ℝ) * Real.log k) := by
    have hfirst := mul_le_mul_of_nonpos_right hnR hpLog0
    have hsecond := mul_le_mul_of_nonneg_left hplog (mul_nonneg hτ (Nat.cast_nonneg k))
    nlinarith
  have hgap : 0 < τ * (γ - δ) - 2 * β * α := by nlinarith [hmargin]
  have hlogsumBound : 2 * (D : ℝ) * Real.log q + (n : ℝ) * Real.log p ≤
      -((τ * (γ - δ) - 2 * β * α) * (k : ℝ) * Real.log k) := by
    nlinarith [hDlog, htail]
  have hkR1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hkl : 0 < (k : ℝ) * Real.log k := mul_pos hkpos (Real.log_pos hkR1)
  have hlogsum : 2 * (D : ℝ) * Real.log q + (n : ℝ) * Real.log p < 0 := by
    have hmarginK := mul_pos hgap hkl
    nlinarith [hlogsumBound]
  have hprodpos : 0 < ((q ^ (2 * D) : ℕ) : ℝ) * p ^ n := by positivity
  have hlogprod : Real.log (((q ^ (2 * D) : ℕ) : ℝ) * p ^ n) =
      2 * (D : ℝ) * Real.log q + (n : ℝ) * Real.log p := by
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hp.ne'), Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hloglt : Real.log (((q ^ (2 * D) : ℕ) : ℝ) * p ^ n) < Real.log 1 := by
    rw [hlogprod, Real.log_one]
    exact hlogsum
  have hlt := (Real.log_lt_log_iff hprodpos (by norm_num : (0 : ℝ) < 1)).mp hloglt
  have hexpPos : 0 < Real.exp
      (-((τ * (γ - δ) - 2 * β * α) * (k : ℝ) * Real.log k)) := Real.exp_pos _
  have hlogle : Real.log (((q ^ (2 * D) : ℕ) : ℝ) * p ^ n) ≤
      Real.log (Real.exp (-((τ * (γ - δ) - 2 * β * α) *
        (k : ℝ) * Real.log k))) := by
    rw [Real.log_exp, hlogprod]
    exact hlogsumBound
  have hle := (Real.log_le_log_iff hprodpos hexpPos).mp hlogle
  exact ⟨hlt, hle⟩

/-- A rank-sized `q^R` family is beaten by a Bernoulli tail whenever its
rank-dependent entropy coefficient is strictly below the tail coefficient.
This pointwise estimate is the analytic step needed after a repeated-key
certificate count has supplied the `q^R` budget. -/
theorem cyclicRankVolume_mul_bernoulliTail_lt_one
    {k R q n : ℕ} {p α β γ δ κ θ : ℝ}
    (hk : 1 < k) (hq : 1 ≤ q) (hp : 0 < p)
    (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hθ : 0 < θ)
    (hδγ : δ < γ) (hmargin : β * α * κ < θ * (γ - δ))
    (hR : (R : ℝ) ≤ κ * β * (k : ℝ) ^ (fcA : ℝ))
    (hqlog : Real.log (q : ℝ) ≤ α * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k)
    (hn : θ * (k : ℝ) ≤ n)
    (hplog : Real.log p ≤ -(γ - δ) * Real.log k) :
    ((q ^ R : ℕ) : ℝ) * p ^ n < 1 ∧
      ((q ^ R : ℕ) : ℝ) * p ^ n ≤
        Real.exp (-((θ * (γ - δ) - β * α * κ) *
          (k : ℝ) * Real.log k)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hklog : 0 ≤ Real.log k :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by norm_num) hqR
  have hqlog0 : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hpLog0 : Real.log p ≤ 0 := by
    calc
      Real.log p ≤ -(γ - δ) * Real.log k := hplog
      _ ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hδγ)) hklog]
  have hRlog : (R : ℝ) * Real.log q ≤
      κ * β * α * (k : ℝ) * Real.log k := by
    have hstep1 := mul_le_mul_of_nonneg_right hR hqlog0
    have hcoef : 0 ≤ κ * β * (k : ℝ) ^ (fcA : ℝ) := by positivity
    have hstep2 := mul_le_mul_of_nonneg_left hqlog hcoef
    have hpow : (k : ℝ) ^ (fcA : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) = k := by
      rw [← Real.rpow_add hkpos]
      rw [show fcA + (1 - fcA) = 1 by ring, Real.rpow_one]
    calc
      (R : ℝ) * Real.log q ≤
          (κ * β * (k : ℝ) ^ (fcA : ℝ)) * Real.log q := hstep1
      _ ≤ κ * β * (k : ℝ) ^ (fcA : ℝ) *
          (α * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) := hstep2
      _ = κ * β * α * (k : ℝ) * Real.log k := by
        calc
          _ = κ * β * α * ((k : ℝ) ^ (fcA : ℝ) *
              (k : ℝ) ^ ((1 - fcA) : ℝ)) * Real.log k := by ring
          _ = _ := by rw [hpow]
  have hnR : θ * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htail : (n : ℝ) * Real.log p ≤
      -(θ * (γ - δ) * (k : ℝ) * Real.log k) := by
    have hfirst := mul_le_mul_of_nonpos_right hnR hpLog0
    have hsecond := mul_le_mul_of_nonneg_left hplog
      (mul_nonneg (le_of_lt hθ) (Nat.cast_nonneg k))
    nlinarith
  have hkR : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 1 < k by omega)
  have hlogsumBound : (R : ℝ) * Real.log q + (n : ℝ) * Real.log p ≤
      -((θ * (γ - δ) - β * α * κ) * (k : ℝ) * Real.log k) := by
    have hbound := add_le_add hRlog htail
    nlinarith
  have hgap : 0 < θ * (γ - δ) - β * α * κ := by nlinarith [hmargin]
  have hlogsum : (R : ℝ) * Real.log q + (n : ℝ) * Real.log p < 0 := by
    have hstrict := mul_pos hgap (mul_pos hkpos (Real.log_pos hkR))
    nlinarith [hlogsumBound]
  have hprodpos : 0 < ((q ^ R : ℕ) : ℝ) * p ^ n := by positivity
  have hlogprod : Real.log (((q ^ R : ℕ) : ℝ) * p ^ n) =
      (R : ℝ) * Real.log q + (n : ℝ) * Real.log p := by
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hp.ne'), Nat.cast_pow,
      Real.log_pow, Real.log_pow]
  have hloglt : Real.log (((q ^ R : ℕ) : ℝ) * p ^ n) < Real.log 1 := by
    rw [hlogprod, Real.log_one]
    exact hlogsum
  have hlt := (Real.log_lt_log_iff hprodpos (by norm_num : (0 : ℝ) < 1)).mp hloglt
  have hexpPos : 0 < Real.exp
      (-((θ * (γ - δ) - β * α * κ) * (k : ℝ) * Real.log k)) := Real.exp_pos _
  have hlogle : Real.log (((q ^ R : ℕ) : ℝ) * p ^ n) ≤
      Real.log (Real.exp (-((θ * (γ - δ) - β * α * κ) *
        (k : ℝ) * Real.log k))) := by
    rw [Real.log_exp, hlogprod]
    exact hlogsumBound
  have hle := (Real.log_le_log_iff hprodpos hexpPos).mp hlogle
  exact ⟨hlt, hle⟩

/-- At the one-ninth scale, the crude squared-volume union bound for
no-repeat rich signatures is eventually below one when the flip probability
is `2 k^(-489/1000)`. This handles only the no-repeat branch; repeated-key rich
signatures still require the rank-sensitive certificate count. -/
theorem eventually_oneNinth_noRepeat_tail_beats_volume :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ((s.q ^ (2 * s.D) : ℕ) : ℝ) *
        (2 * (k : ℝ) ^ (-fcB : ℝ)) ^
          Nat.ceil ((fcG : ℝ) * (k : ℝ)) < 1 / 8 := by
  have hDscale := Scaling.eventually_le_nat_rpow
    fcApos (1 / fcLoss)
  have hlogscale := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (Real.log 2 / (fcLoss : ℝ)))
  have hpSmall := Scaling.eventually_rpow_le
    (a := -fcB) (b := 0) (C := 2) (eps := 1 / 2)
    (by linarith [fcBpos]) (by norm_num) (by norm_num)
  have hqLog := OneNinthPrimeScale.eventually_log_upper
    (η := (fcLoss : ℝ)) fcLoss_pos
  let gap : ℝ := (fcG : ℝ) * ((fcB : ℝ) - fcLoss) -
    2 * ((1 + fcLoss) : ℝ) * (fcC + fcLoss)
  have hgap : 0 < gap := sub_pos.mpr fc_volume_gap
  have hlarge := Filter.eventually_ge_atTop (Nat.ceil (1 / gap) + 2)
  filter_upwards [hDscale, hlogscale, hpSmall, hqLog,
      Filter.eventually_ge_atTop (3 : ℕ), hlarge] with k hDscale hlogscale hpSmall hqLog hk hklarge
  intro s
  have hkR : 1 < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hkpos : (0 : ℝ) < k := by linarith
  have hklog : 0 < Real.log k := Real.log_pos hkR
  have hq : 1 ≤ s.q := by have hq' := s.two_le; omega
  have hp : 0 < 2 * (k : ℝ) ^ (-fcB : ℝ) := by positivity
  have hp1 : 2 * (k : ℝ) ^ (-fcB : ℝ) < 1 := by
    have hsmall : 2 * (k : ℝ) ^ (-fcB : ℝ) ≤ 1 / 2 := by
      simpa only [Real.rpow_zero, mul_one] using hpSmall
    exact lt_of_le_of_lt hsmall (by norm_num)
  have hDceil : (s.D : ℝ) <
      (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
  have hD : (s.D : ℝ) ≤ ((1 + fcLoss) : ℝ) * (k : ℝ) ^ (fcA : ℝ) := by
    have hx := (div_le_iff₀ fcLoss_pos).mp hDscale
    nlinarith
  have hqlog := hqLog s
  have hplog : Real.log (2 * (k : ℝ) ^ (-fcB : ℝ)) ≤
      -((fcB : ℝ) - fcLoss) * Real.log k := by
    have hfactor : (2 : ℝ) ≠ 0 := by norm_num
    have hkPow : (k : ℝ) ^ (-fcB : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hkpos _).ne'
    have hlogEq : Real.log (2 * (k : ℝ) ^ (-fcB : ℝ)) =
        Real.log 2 + (-fcB : ℝ) * Real.log k := by
      rw [Real.log_mul hfactor hkPow, Real.log_rpow hkpos]
    have hlogMargin : Real.log 2 ≤ (fcLoss : ℝ) * Real.log k := by
      rw [mul_comm]
      exact (div_le_iff₀ fcLoss_pos).mp hlogscale
    rw [hlogEq]
    nlinarith
  have hn : (fcG : ℝ) * (k : ℝ) ≤
      (Nat.ceil ((fcG : ℝ) * (k : ℝ)) : ℝ) := Nat.le_ceil _
  have hmargin : 2 * ((1 + fcLoss) : ℝ) * (fcC + fcLoss) <
      (fcG : ℝ) * ((fcB : ℝ) - fcLoss) := fc_volume_gap
  have hvolume := cyclicVolume_mul_bernoulliTail_lt_one
    (k := k) (D := s.D) (q := s.q)
    (n := Nat.ceil ((fcG : ℝ) * (k : ℝ)))
    (p := 2 * (k : ℝ) ^ (-fcB : ℝ))
    (α := fcC + fcLoss) (β := (1 + fcLoss))
    (γ := fcB) (τ := fcG) (δ := fcLoss)
    (by omega) hq hp (add_nonneg zero_le_one fcLoss_pos.le) fcBpos fcGpos.le fcLoss_lt
    hmargin hD hqlog hn hplog
  have hceil : (1 / gap : ℝ) ≤ (Nat.ceil (1 / gap) : ℝ) := Nat.le_ceil _
  have hklargeR : (Nat.ceil (1 / gap) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hklarge
  have hceilBound : 1 ≤ gap * (Nat.ceil (1 / gap) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hgap.le
    have hinv : gap * (1 / gap) = 1 := by field_simp [ne_of_gt hgap]
    rw [hinv] at hmul
    exact hmul
  have hgapK : 1 < gap * (k : ℝ) := by
    have hstep : gap * (Nat.ceil (1 / gap) : ℝ) <
        gap * ((Nat.ceil (1 / gap) : ℝ) + 2) := by
      rw [mul_add]
      exact lt_add_of_pos_right _ (mul_pos hgap (by norm_num))
    have hle := mul_le_mul_of_nonneg_left hklargeR hgap.le
    rw [mul_add] at hle
    have hgap2 : 0 < gap * 2 := mul_pos hgap (by norm_num)
    have hsum : 1 < gap * (Nat.ceil (1 / gap) : ℝ) + gap * 2 :=
      lt_of_le_of_lt hceilBound (by
        exact lt_add_of_pos_right _ hgap2)
    exact lt_of_lt_of_le hsum hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk : (100000 : ℝ) * Real.log 2 ≤ Real.log k := by
    have hx : Real.log 2 / (fcLoss : ℝ) ≤ Real.log k := hlogscale
    have hl : fcLoss ≤ 1/100000 := by unfold fcLoss; linarith only [fcEsmall]
    linarith only [(div_le_iff₀ fcLoss_pos).mp hx, mul_le_mul_of_nonneg_left hl hklog.le]
  have hgapEighth : 3 * Real.log 2 < gap * (k : ℝ) * Real.log k := by
    have hmul := mul_lt_mul_of_pos_right hgapK hlog2
    have hle := mul_le_mul_of_nonneg_left hlogk (le_of_lt (mul_pos hgap hkpos))
    nlinarith
  have hlogEighth : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
    rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (8 : ℝ) = 2 * 4 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
      show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hexpEighth : Real.exp (-(gap * (k : ℝ) * Real.log k)) < 1 / 8 := by
    have hx : -(gap * (k : ℝ) * Real.log k) < Real.log (1 / 8 : ℝ) := by
      rw [hlogEighth]
      linarith
    calc
      _ < Real.exp (Real.log (1 / 8 : ℝ)) := Real.exp_lt_exp.mpr hx
      _ = 1 / 8 := Real.exp_log (by norm_num)
  have hvolumeHalf := hvolume.2
  have hvolumeHalf' :
      ((s.q ^ (2 * s.D) : ℕ) : ℝ) *
        (2 * (k : ℝ) ^ (-fcB : ℝ)) ^
          Nat.ceil ((fcG : ℝ) * (k : ℝ)) < 1 / 8 := by
    have hbound :
        ((s.q ^ (2 * s.D) : ℕ) : ℝ) *
          (2 * (k : ℝ) ^ (-fcB : ℝ)) ^
            Nat.ceil ((fcG : ℝ) * (k : ℝ)) ≤
          Real.exp (-(gap * (k : ℝ) * Real.log k)) := by
      simpa [gap] using hvolumeHalf
    exact lt_of_le_of_lt hbound hexpEighth
  exact hvolumeHalf'

/-- The preceding volume-tail comparison, combined with the audited finite
union bound, makes the actual no-repeat rich-signature event have probability
strictly below one, uniformly in the outer choice and target bit. -/
theorem eventually_oneNinth_noRepeat_rich_union_probability_lt_one :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∀ o : OneNinthOuterChoice s,
      ∀ hU : 0 < oneNinthSourceUniformCount s, ∀ b : Bool,
      FiniteProbability.prob
        (FiniteProbability.bernoulliWeight
          (2 * (k : ℝ) ^ (-fcB : ℝ)))
        ((oneNinthNoRepeatRichSignatures s o hU (fcG) b).biUnion
          fun σ => SparsePerturbation.targetEvent σ b) < 1 / 8 := by
  have htail := eventually_oneNinth_noRepeat_tail_beats_volume
  have hpSmall := Scaling.eventually_rpow_le
    (a := -fcB) (b := 0) (C := 2) (eps := 1 / 2)
    (by linarith [fcBpos]) (by norm_num) (by norm_num)
  filter_upwards [htail, hpSmall, Filter.eventually_ge_atTop (3 : ℕ)]
    with k htail hpSmall hk
  intro s o hU b
  have hp : 0 ≤ 2 * (k : ℝ) ^ (-fcB : ℝ) := by positivity
  have hp1 : 2 * (k : ℝ) ^ (-fcB : ℝ) ≤ 1 := by
    have hsmall : 2 * (k : ℝ) ^ (-fcB : ℝ) ≤ 1 / 2 := by
      simpa only [Real.rpow_zero, mul_one] using hpSmall
    exact le_trans hsmall (by norm_num)
  have hbound := oneNinth_noRepeat_rich_signature_probability_le_q_pow_twoD
    s o hU (2 * (k : ℝ) ^ (-fcB : ℝ)) (fcG) hp hp1 b
  exact lt_of_le_of_lt hbound (htail s)

/-- A uniform strict exponential margin survives the sum over all possible
integer rank strata: there are at most `D + 1` terms, and with `D = O(k^.49)`
this polynomial prefactor is dominated by `exp(-k log k / 100000)`. This is the
analytic aggregation step after a rank-by-rank certificate count. -/
theorem oneNinth_rank_strata_exponential_sum_lt_eighth
    {k D : ℕ} (hk : max 25 ⌈2 / fcLoss⌉₊ ≤ k)
    (hD : (D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ)) :
    ∑ _i ∈ Finset.range (D + 1),
      Real.exp (-((fcLoss : ℝ) * (k : ℝ) * Real.log k)) < 1 / 8 := by
  let E : ℝ := Real.exp (-((fcLoss : ℝ) * (k : ℝ) * Real.log k))
  have hkR : (25 : ℝ) ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk : 25 ≤ k)
  have hscale₂ : 2 ≤ (k : ℝ) * fcLoss := (div_le_iff₀ fcLoss_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk))
  have hkpos : 0 < (k : ℝ) := by positivity
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkone
  have hpow : (k : ℝ) ^ (fcA : ℝ) ≤ (k : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hkone (by linarith [fcAlt] : (fcA : ℝ) ≤ 1)
  have hDplus : (D : ℝ) + 1 ≤ 3 * (k : ℝ) := by
    have hD' : (D : ℝ) ≤ 2 * (k : ℝ) := by nlinarith [hD, hpow]
    nlinarith
  have harg : -((fcLoss : ℝ) * (k : ℝ) * Real.log k) ≤
      -2 * Real.log k := by
    have hcoeff : 2 ≤ (fcLoss : ℝ) * (k : ℝ) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) hlog]
  have hexp : E ≤ 1 / (k : ℝ) ^ 2 := by
    have hle := Real.exp_le_exp.mpr harg
    have hpowexp : Real.exp (-2 * Real.log (k : ℝ)) = 1 / (k : ℝ) ^ 2 := by
      calc
        Real.exp (-2 * Real.log (k : ℝ)) =
            Real.exp (-Real.log ((k : ℝ) ^ 2)) := by
          rw [Real.log_pow]
          congr 1
          ring
        _ = 1 / (k : ℝ) ^ 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          norm_num [one_div]
    simpa [E] using hle.trans_eq hpowexp
  have hEpos : 0 ≤ E := by positivity
  have hsum : (∑ _i ∈ Finset.range (D + 1), E) = ((D : ℝ) + 1) * E := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [show (∑ _i ∈ Finset.range (D + 1),
      Real.exp (-((fcLoss : ℝ) * (k : ℝ) * Real.log k))) =
      ∑ _i ∈ Finset.range (D + 1), E by simp [E], hsum]
  calc
    ((D : ℝ) + 1) * E ≤ ((D : ℝ) + 1) * (1 / (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (3 * (k : ℝ)) / (k : ℝ) ^ 2 := by
      have hscale := mul_le_mul_of_nonneg_right hDplus
        (by positivity : 0 ≤ (1 / (k : ℝ) ^ 2))
      simpa [div_eq_mul_inv, mul_assoc] using hscale
    _ < 1 / 8 := by
      have hklarge : (24 : ℝ) < (k : ℝ) := by linarith
      have hpos : 0 < (k : ℝ) := by positivity
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
      nlinarith [hklarge, sq_nonneg ((k : ℝ) - 24)]

/-- The rank-strata aggregation bound at the actual dimension. -/
theorem oneNinth_actual_rank_strata_exponential_sum_lt_eighth
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : max 25 ⌈2 / fcLoss⌉₊ ≤ k) :
    ∑ _i ∈ Finset.range (s.D + 1),
      Real.exp (-((fcLoss : ℝ) * (k : ℝ) * Real.log k)) < 1 / 8 := by
  apply oneNinth_rank_strata_exponential_sum_lt_eighth hk
  have hkR : (25 : ℝ) ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk : 25 ≤ k)
  have hscale₂ : 2 ≤ (k : ℝ) * fcLoss := (div_le_iff₀ fcLoss_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk))
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpow : 1 ≤ (k : ℝ) ^ (fcA : ℝ) :=
    Real.one_le_rpow (by linarith) fcApos.le
  have hceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hcast : (s.D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) := by
    nlinarith
  exact hcast

end OAI.QuantitativeVanDerWaerden


