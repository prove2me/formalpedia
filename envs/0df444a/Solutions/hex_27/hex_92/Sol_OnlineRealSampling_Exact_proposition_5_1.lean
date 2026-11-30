-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:48.564893+00:00
-- url     : https://prove2.me/submissions/48361f4a-749d-40e3-bc11-b27717c114b3

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_cf.hex_d1.Thm_OnlineRealSampling_Exact_proposition_3_1

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F6
open OnlineRealSampling.Exact

noncomputable def psum (ω : ℕ → Bool) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, bitReal (ω j) / 2 ^ (j + 1)

lemma bitReal_nonneg (b : Bool) : 0 ≤ bitReal b := by unfold bitReal; split <;> norm_num
lemma bitReal_le_one (b : Bool) : bitReal b ≤ 1 := by unfold bitReal; split <;> norm_num

lemma summable_geo (r : ℕ) : Summable (fun j : ℕ => (1 : ℝ) / 2 ^ (j + r + 1)) := by
  have : (fun j : ℕ => (1 : ℝ) / 2 ^ (j + r + 1)) = fun j => (1 / 2 ^ (r+1)) * (1/2) ^ j := by
    funext j; rw [div_pow, one_pow, pow_add, pow_add]; field_simp; ring
  rw [this]; exact (summable_geometric_two).mul_left _

lemma tsum_geo (r : ℕ) : ∑' j : ℕ, (1 : ℝ) / 2 ^ (j + r + 1) = 1 / 2 ^ r := by
  have : (fun j : ℕ => (1 : ℝ) / 2 ^ (j + r + 1)) = fun j => (1 / 2 ^ (r+1)) * (1/2) ^ j := by
    funext j; rw [div_pow, one_pow, pow_add, pow_add]; field_simp; ring
  rw [this, tsum_mul_left, tsum_geometric_two, pow_succ]; field_simp

lemma summable_bits (ω : ℕ → Bool) : Summable (fun j => bitReal (ω j) / 2 ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (bitReal_nonneg _) (by positivity))
    (fun j => div_le_div_of_nonneg_right (bitReal_le_one _) (by positivity)) ?_
  simpa using summable_geo 0

lemma coinFraction_bounds (ω : ℕ → Bool) (r : ℕ) :
    psum ω r ≤ coinFraction ω ∧ coinFraction ω ≤ psum ω r + 1 / 2 ^ r := by
  have hs := summable_bits ω
  have h := hs.sum_add_tsum_nat_add r
  unfold coinFraction psum
  rw [← h]
  have hs2 : Summable (fun j => bitReal (ω (j + r)) / 2 ^ (j + r + 1)) :=
    (summable_nat_add_iff r).2 hs
  constructor
  · have : 0 ≤ ∑' j, bitReal (ω (j + r)) / 2 ^ (j + r + 1) :=
      tsum_nonneg (fun j => div_nonneg (bitReal_nonneg _) (by positivity))
    linarith
  · have : ∑' j, bitReal (ω (j + r)) / 2 ^ (j + r + 1) ≤ 1 / 2 ^ r := by
      rw [← tsum_geo r]
      exact hs2.tsum_le_tsum (fun j => div_le_div_of_nonneg_right (bitReal_le_one _) (by positivity)) (summable_geo r)
    linarith

lemma psum_succ (ω : ℕ → Bool) (r : ℕ) : psum ω (r+1) = psum ω r + bitReal (ω r) / 2 ^ (r+1) := by
  unfold psum; rw [Finset.sum_range_succ]


@[simp] lemma bind_val {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
@[simp] lemma addZ_val (w : ℕ) (a b : ℤ) : (addZ w a b).val = a + b := rfl
@[simp] lemma subZ_val (w : ℕ) (a b : ℤ) : (subZ w a b).val = a - b := rfl
@[simp] lemma mulZ_val (w : ℕ) (a b : ℤ) : (mulZ w a b).val = a * b := rfl
@[simp] lemma leZ_val (w : ℕ) (a b : ℤ) : (leZ w a b).val = decide (a ≤ b) := rfl
@[simp] lemma ltZ_val (w : ℕ) (a b : ℤ) : (ltZ w a b).val = decide (a < b) := rfl
@[simp] lemma pow2_val (w k : ℕ) : (pow2 w k).val = 2 ^ k := rfl
@[simp] lemma shlZ_val (w : ℕ) (a : ℤ) (k : ℕ) : (shlZ w a k).val = a * 2 ^ k := rfl
@[simp] lemma shrZ_val (w : ℕ) (a : ℤ) (k : ℕ) : (shrZ w a k).val = Int.fdiv a (2 ^ k) := rfl
@[simp] lemma bitLengthZ_val (a : ℤ) : (bitLengthZ a).val = bitLen a := rfl
@[simp] lemma ite_val {α : Type} (p : Prop) [Decidable p] (x y : Charged α) :
    (if p then x else y).val = if p then x.val else y.val := by split <;> rfl

@[simp] lemma apply_st {σ : Type} (A : Machine σ) (c : Config σ) (r : Charged σ) (b e n : ℕ) :
    (c.apply A r b e n).st = r.val := rfl
@[simp] lemma apply_pos {σ : Type} (A : Machine σ) (c : Config σ) (r : Charged σ) (b e n : ℕ) :
    (c.apply A r b e n).pos = c.pos + b := rfl

lemma coinFraction_mem (ω : ℕ → Bool) : 0 ≤ coinFraction ω ∧ coinFraction ω ≤ 1 := by
  have := coinFraction_bounds ω 0
  simp [psum] at this
  exact this

lemma qvar_mem (M z : ℕ) (hM : 1 ≤ M) (hz : z < M) (ω : ℕ → Bool) :
    0 ≤ Qvar M z ω ∧ Qvar M z ω ≤ 1 := by
  obtain ⟨h0, h1⟩ := coinFraction_mem ω
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hzr : (z : ℝ) + 1 ≤ M := by exact_mod_cast hz
  unfold Qvar
  constructor
  · positivity
  · rw [div_le_one hMr]; linarith

/-- The inductive invariant of IntervalSample (all program counters). -/
structure Inv (O : CDFOracle) (M z : ℕ) (ω : ℕ → Bool) (s : ISState) (pos : ℕ) : Prop where
  hZ : s.Z = z
  hM : s.M = M
  hpos : pos = s.r
  hbs : (s.bs : ℝ) / 2 ^ s.r = psum ω s.r
  hqd : 0 < s.qd
  hlo : cdfPrev O.F s.lo ≤ Qvar M z ω
  hhi : Qvar M z ω ≤ (match s.hi with | none => 1 | some h => O.F h)
  hans : s.pc = ISPC.decide → s.ans = O.φ s.mid (s.t + 1)
  hmain : (s.pc = ISPC.bit ∧ Nat.log 2 M + 1 ≤ s.t ∧ s.r + 1 + Nat.log 2 M = s.t) ∨
    (s.pc ≠ ISPC.bit ∧ (s.r : ℤ) = max 0 ((s.t : ℤ) - (Nat.log 2 M : ℤ)) ∧
      s.qhat ≤ Qvar M z ω ∧ Qvar M z ω ≤ s.qhat + 2 / 2 ^ s.t)

lemma inv_init (O : CDFOracle) (M z : ℕ) (hM : 1 ≤ M) (hz : z < M) (ω : ℕ → Bool) :
    Inv O M z ω (ISState.init z M) 0 := by
  obtain ⟨h0, h1⟩ := qvar_mem M z hM hz ω
  refine ⟨rfl, rfl, rfl, by simp [ISState.init, psum], by simp [ISState.init], ?_, ?_, ?_, ?_⟩
  · simpa [ISState.init, cdfPrev] using h0
  · simpa [ISState.init] using h1
  · simp [ISState.init]
  · right
    refine ⟨by simp [ISState.init], by simp [ISState.init], ?_, ?_⟩
    · simpa [ISState.init, ISState.qhat] using h0
    · simp [ISState.init, ISState.qhat]; linarith

/-- Steps that leave all the invariant data unchanged. -/
lemma inv_same (O : CDFOracle) (M z : ℕ) (ω : ℕ → Bool) (s s' : ISState) (pos : ℕ)
    (h : Inv O M z ω s pos) (hpc : s.pc ≠ ISPC.bit) (hpc' : s'.pc ≠ ISPC.bit)
    (hans' : s'.pc = ISPC.decide → s'.ans = O.φ s'.mid (s'.t + 1)) (hZ : s'.Z = s.Z) (hMM : s'.M = s.M) (hr : s'.r = s.r)
    (hbs : s'.bs = s.bs) (hqn : s'.qn = s.qn) (hqd : s'.qd = s.qd) (ht : s'.t = s.t)
    (hlo : s'.lo = s.lo) (hhi : s'.hi = s.hi) : Inv O M z ω s' pos := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hq : s'.qhat = s.qhat := by simp [ISState.qhat, hqn, hqd]
  refine ⟨hZ ▸ h1, hMM ▸ h2, hr ▸ h3, hr ▸ hbs ▸ h4, hqd ▸ h5, hlo ▸ h6, hhi ▸ h7,
    hans', ?_⟩
  rcases h9 with h9 | h9
  · exact absurd h9.1 hpc
  · right; rw [hq, hr, ht]; exact ⟨hpc', h9.2⟩

lemma size_le_iff (M t : ℕ) (hM : 1 ≤ M) : Nat.size M ≤ t ↔ Nat.log 2 M + 1 ≤ t := by
  rw [Nat.size_le, Nat.succ_le_iff, Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]




lemma approxDivision_val (w : ℕ) (a b : ℤ) (k : ℕ) :
    (approxDivision w a b k).val = (approxDivision 1 a b k).val := by
  show (if bitLen b ≤ k + 1 then _ else _ : Charged (ℤ × ℤ)).val =
    (if bitLen b ≤ k + 1 then _ else _ : Charged (ℤ × ℤ)).val
  by_cases h : bitLen b ≤ k + 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; rfl

lemma cdfPrev_succ (F : ℕ → ℝ) (x : ℕ) : cdfPrev F (x + 1) = F x := by
  simp [cdfPrev]

lemma natAbs_size (M : ℕ) : bitLen (M : ℤ) = Nat.size M := by
  simp [bitLen]

theorem inv_step (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M z : ℕ) (hM : 1 ≤ M) (hz : z < M)
    (ω : ℕ → Bool) (c : Config ISState) (h : Inv O M z ω c.st c.pos) :
    Inv O M z ω ((intervalSample w).advance O.toOracleAccess w ω c).st
      ((intervalSample w).advance O.toOracleAccess w ω c).pos := by
  obtain ⟨s, pos, time, calls, ops, maxBits, space⟩ := c
  simp only at h
  obtain ⟨cf0, cf1⟩ := coinFraction_mem ω
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  cases hpc : s.pc with
  | head =>
    have hnb : s.pc ≠ ISPC.bit := by simp [hpc]
    cases hhi : s.hi with
    | none =>
      simp only [Machine.advance, intervalSample, isStep, hpc, ite_val, decide_eq_true_eq, hhi, apply_st, apply_pos, bind_val,
        pure_val, mulZ_val, add_zero]
      exact inv_same O M z ω s _ pos h hnb (by simp) (fun h => absurd h (by simp))
        rfl rfl rfl rfl rfl rfl rfl rfl (by simp [hhi])
    | some hv =>
      simp only [Machine.advance, intervalSample, isStep, hpc, ite_val, decide_eq_true_eq, hhi, apply_st, apply_pos, bind_val,
        pure_val, mulZ_val, addZ_val, ltZ_val, shrZ_val, add_zero]
      split_ifs
      · exact inv_same O M z ω s _ pos h hnb (by simp) (fun h => absurd h (by simp))
          rfl rfl rfl rfl rfl rfl rfl rfl (by simp [hhi])
      · exact inv_same O M z ω s _ pos h hnb (by simp) (fun h => absurd h (by simp))
          rfl rfl rfl rfl rfl rfl rfl rfl (by simp [hhi])
  | ask =>
    have hnb : s.pc ≠ ISPC.bit := by simp [hpc]
    simp only [Machine.advance, intervalSample, isStep, hpc, ite_val, decide_eq_true_eq, apply_st, apply_pos, bind_val,
      pure_val, add_zero]
    exact inv_same O M z ω s _ pos h hnb (by simp) (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | done =>
    simp only [Machine.advance, intervalSample, isStep, hpc]
    exact h
  | decide =>
    obtain ⟨hZ, hMs, hpos, hbs, hqd, hlo, hhi, hans, hmain⟩ := h
    have hans' := hans hpc
    rcases hmain with hm | ⟨-, hr, hq1, hq2⟩
    · exact absurd (hpc.symm.trans hm.1) (by simp)
    have hv := hO.approx_err s.mid (s.t + 1)
    unfold CDFOracle.approx at hv
    have hv1 := (abs_lt.mp hv).1
    have hv2 := (abs_lt.mp hv).2
    have hD : (0 : ℝ) < 2 ^ (s.t + 1) := by positivity
    have hqdr : (0 : ℝ) < s.qd := by exact_mod_cast hqd
    have hD2 : (2 : ℝ) / 2 ^ s.t = 4 / 2 ^ (s.t + 1) := by rw [pow_succ]; field_simp; norm_num
    simp only [Machine.advance, intervalSample, isStep, hpc, ite_val, decide_eq_true_eq, apply_st, apply_pos, bind_val,
      pure_val, pow2_val, addZ_val, mulZ_val, leZ_val, subZ_val, shlZ_val,
      decide_eq_true_eq, add_zero]
    by_cases h1 : (s.ans + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1)
    · -- X⁻ ← X_mid + 1
      rw [if_pos h1]
      have hmid : ((s.mid : ℤ) + 1).toNat = s.mid + 1 := by omega
      refine ⟨hZ, hMs, hpos, hbs, hqd, ?_, hhi, fun h => absurd h (by simp), Or.inr ⟨by simp, hr, hq1, hq2⟩⟩
      simp only [hmid, cdfPrev_succ]
      rw [hans'] at h1
      have h1r : ((O.φ s.mid (s.t + 1) : ℝ) + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1) := by
        exact_mod_cast h1
      have : ((O.φ s.mid (s.t + 1) : ℝ) + 1) / 2 ^ (s.t + 1) ≤ s.qhat := by
        unfold ISState.qhat; rw [div_le_div_iff₀ hD hqdr]; linarith
      rw [add_div] at this
      linarith
    rw [if_neg h1]
    by_cases h2 : s.qn * 2 ^ (s.t + 1) + 4 * s.qd ≤ (s.ans - 1) * s.qd
    · -- X⁺ ← X_mid
      rw [if_pos h2]
      refine ⟨hZ, hMs, hpos, hbs, hqd, hlo, ?_, fun h => absurd h (by simp), Or.inr ⟨by simp, hr, hq1, hq2⟩⟩
      simp only
      rw [hans'] at h2
      have h2r : (s.qn : ℝ) * 2 ^ (s.t + 1) + 4 * s.qd ≤ ((O.φ s.mid (s.t + 1) : ℝ) - 1) * s.qd := by
        exact_mod_cast h2
      have : s.qhat + 2 / 2 ^ s.t ≤ ((O.φ s.mid (s.t + 1) : ℝ) - 1) / 2 ^ (s.t + 1) := by
        rw [hD2]; unfold ISState.qhat
        rw [div_add_div _ _ hqdr.ne' hD.ne', div_le_div_iff₀ (by positivity) hD]
        nlinarith [mul_le_mul_of_nonneg_right h2r hD.le]
      rw [sub_div] at this
      linarith
    rw [if_neg h2]
    by_cases h3 : (bitLengthZ (s.M : ℤ)).val ≤ s.t + 1
    · -- read a bit
      rw [if_pos h3]
      rw [bitLengthZ_val, hMs, natAbs_size, size_le_iff M _ hM] at h3
      refine ⟨hZ, hMs, hpos, hbs, hqd, hlo, hhi, fun h => absurd h (by simp), Or.inl ⟨rfl, ?_, ?_⟩⟩
      · simp only; omega
      · simp only; omega
    · -- ApproxDivision branch
      rw [if_neg h3]
      rw [bitLengthZ_val, hMs, natAbs_size, size_le_iff M _ hM] at h3
      obtain ⟨K, hK⟩ := proposition_3_1
      obtain ⟨herr, ha0, hab, hb2, hb0, -⟩ :=
        hK 1 le_rfl s.Z s.M (s.t + 2) (by omega) (by omega) (by omega)
      rw [approxDivision_val w]
      set a' := (approxDivision 1 (s.Z : ℤ) (s.M : ℤ) (s.t + 2)).val.1 with ha'
      set b' := (approxDivision 1 (s.Z : ℤ) (s.M : ℤ) (s.t + 2)).val.2 with hb'
      rw [hZ, hMs] at herr
      have hb0r : (0 : ℝ) < b' := by exact_mod_cast hb0
      have hlogM : s.t + 1 ≤ Nat.log 2 M := by omega
      have hMpow : (2 : ℝ) ^ (s.t + 1) ≤ M := by
        have h1 : 2 ^ (s.t + 1) ≤ 2 ^ Nat.log 2 M := Nat.pow_le_pow_right (by norm_num) hlogM
        have h2 := Nat.pow_log_le_self 2 (show M ≠ 0 by omega)
        exact_mod_cast h1.trans h2
      have hE : (2 : ℝ) ^ (s.t + 2) = 2 * 2 ^ (s.t + 1) := by rw [pow_succ]; ring
      refine ⟨hZ, hMs, hpos, hbs, by simp only; positivity, hlo, hhi,
        fun h => absurd h (by simp), Or.inr ⟨by simp, ?_, ?_, ?_⟩⟩
      · simp only; push_cast; omega
      · simp only [ISState.qhat]; push_cast
        have hq : ((a' : ℝ) * 2 ^ (s.t + 2) - b') / (b' * 2 ^ (s.t + 2)) = a' / b' - 1 / 2 ^ (s.t + 2) := by
          field_simp
        rw [hq]
        have := (abs_lt.mp herr).1
        unfold Qvar
        have : (z : ℝ) / M ≤ (z + coinFraction ω) / M := by
          apply div_le_div_of_nonneg_right _ hMr.le; linarith
        linarith
      · simp only [ISState.qhat]; push_cast
        have hq : ((a' : ℝ) * 2 ^ (s.t + 2) - b') / (b' * 2 ^ (s.t + 2)) = a' / b' - 1 / 2 ^ (s.t + 2) := by
          field_simp
        rw [hq]
        have := (abs_lt.mp herr).2
        unfold Qvar
        have h1M : (1 : ℝ) / M ≤ 1 / 2 ^ (s.t + 1) := one_div_le_one_div_of_le (by positivity) hMpow
        have : (z + coinFraction ω) / M ≤ z / M + 1 / M := by
          rw [← add_div]; apply div_le_div_of_nonneg_right _ hMr.le; linarith
        have h22 : (2 : ℝ) / 2 ^ (s.t + 1) = 1 / 2 ^ (s.t + 2) + 1 / 2 ^ (s.t + 2) + 1 / 2 ^ (s.t + 1) := by
          rw [hE]; field_simp; norm_num
        rw [h22]
        linarith
  | bit =>
    obtain ⟨hZ, hMs, hpos, hbs, hqd, hlo, hhi, hans, hmain⟩ := h
    rcases hmain with ⟨-, hlt, hrt⟩ | ⟨hnb, -⟩
    swap; · exact absurd hpc hnb
    simp only [Machine.advance, intervalSample, isStep, hpc, ite_val, decide_eq_true_eq, apply_st, apply_pos, bind_val,
      pure_val, addZ_val, shlZ_val]
    rw [hpos]
    have hpsum := psum_succ ω s.r
    have hcb := coinFraction_bounds ω (s.r + 1)
    have hD : (0 : ℝ) < 2 ^ (s.r + 1) := by positivity
    -- the integer value of the new bit string
    have hn : ((s.bs : ℤ) * 2 ^ 1 + if ω s.r = true then 1 else 0).toNat =
        2 * s.bs + (if ω s.r = true then 1 else 0) := by split_ifs <;> omega
    have hbsI : ((((s.bs : ℤ) * 2 ^ 1 + if ω s.r = true then 1 else 0).toNat : ℕ) : ℝ) =
        2 ^ (s.r + 1) * psum ω (s.r + 1) := by
      rw [hn, hpsum, mul_add, ← hbs]
      cases ω s.r <;> simp [bitReal] <;> field_simp <;> ring
    have hbsR : ((s.bs : ℝ) * 2 + if ω s.r = true then 1 else 0) =
        2 ^ (s.r + 1) * psum ω (s.r + 1) := by
      rw [hpsum, mul_add, ← hbs]
      cases ω s.r <;> simp [bitReal] <;> field_simp <;> ring
    have hlogM : (2 : ℝ) ^ s.t ≤ 2 ^ (s.r + 1) * M := by
      have h2 := Nat.pow_log_le_self 2 (show M ≠ 0 by omega)
      have : (2 : ℝ) ^ Nat.log 2 M ≤ M := by exact_mod_cast h2
      rw [← hrt, pow_add]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    refine ⟨hZ, hMs, rfl, ?_,
      by simp only; rw [hMs]; exact mul_pos (by exact_mod_cast (show 0 < M by omega)) (by positivity),
      hlo, hhi,
      fun h => absurd h (by simp), Or.inr ⟨by simp, ?_, ?_, ?_⟩⟩
    · simp only; rw [hbsI]; field_simp
    · simp only; omega
    · simp only [ISState.qhat]; rw [hZ, hMs]; push_cast; rw [hbsR]
      unfold Qvar
      rw [show ((z : ℝ) * 2 ^ (s.r + 1) + 2 ^ (s.r + 1) * psum ω (s.r + 1)) / (M * 2 ^ (s.r + 1)) =
        (z + psum ω (s.r + 1)) / M by field_simp]
      apply div_le_div_of_nonneg_right _ hMr.le; linarith
    · simp only [ISState.qhat]; rw [hZ, hMs]; push_cast; rw [hbsR]
      unfold Qvar
      rw [show ((z : ℝ) * 2 ^ (s.r + 1) + 2 ^ (s.r + 1) * psum ω (s.r + 1)) / (M * 2 ^ (s.r + 1)) =
        (z + psum ω (s.r + 1)) / M by field_simp]
      have h1 : (z + coinFraction ω) / M ≤ (z + psum ω (s.r + 1)) / M + 1 / (2 ^ (s.r + 1) * M) := by
        rw [← div_div, ← add_div]; apply div_le_div_of_nonneg_right _ hMr.le; linarith [hcb.2]
      have h2 : 1 / (2 ^ (s.r + 1) * (M : ℝ)) ≤ 2 / 2 ^ s.t := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith

theorem inv_iter (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M z : ℕ) (hM : 1 ≤ M) (hz : z < M)
    (ω : ℕ → Bool) (n : ℕ) :
    Inv O M z ω ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st
      ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).pos := by
  induction n with
  | zero => exact inv_init O M z hM hz ω
  | succ n ih =>
    simp only [Machine.iter, Function.iterate_succ_apply'] at ih ⊢
    exact inv_step w O hO M z hM hz ω _ ih

theorem prop_5_1 (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M z : ℕ) (hM : 1 ≤ M)
    (hz : z < M) (ω : ℕ → Bool) (n : ℕ)
    (hhead : ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.pc =
      ISPC.head) :
    (((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.r : ℤ) =
        max 0 ((((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.t : ℤ) -
          (Nat.log 2 M : ℤ)) ∧
      ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.qhat ≤
        Qvar M z ω ∧
      Qvar M z ω ≤ ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.qhat +
        2 / 2 ^ ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.t ∧
      cdfPrev O.F ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.lo ≤
        Qvar M z ω ∧
      Qvar M z ω ≤
        (match ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.hi with
          | none => 1
          | some h => O.F h) := by
  have h := inv_iter w O hO M z hM hz ω n
  rcases h.hmain with hm | ⟨-, h1, h2, h3⟩
  · exact absurd (hhead.symm.trans hm.1) (by simp)
  exact ⟨h1, h2, h3, h.hlo, h.hhi⟩

end OnlineRealSampling.Exact.F6

open OnlineRealSampling.Exact in
theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M z : ℕ) (hM : 1 ≤ M)
    (hz : z < M) (ω : ℕ → Bool) (n : ℕ)
    (hhead : ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.pc =
      ISPC.head) :
    (((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.r : ℤ) =
        max 0 ((((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.t : ℤ) -
          (Nat.log 2 M : ℤ)) ∧
      ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.qhat ≤
        Qvar M z ω ∧
      Qvar M z ω ≤ ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.qhat +
        2 / 2 ^ ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.t ∧
      cdfPrev O.F ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.lo ≤
        Qvar M z ω ∧
      Qvar M z ω ≤
        (match ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.hi with
          | none => 1
          | some h => O.F h) :=
  OnlineRealSampling.Exact.F6.prop_5_1 w O hO M z hM hz ω n hhead
