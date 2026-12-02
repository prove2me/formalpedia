-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.cycle_means
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:34:42.512955+00:00
-- url     : https://prove2.me/submissions/d835acbf-3e07-4676-b7b7-97166205bc2a

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

section Sec_Renewal

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable (x : ℕ → ℝ)

lemma retTime_succ_le_iff (j k : ℕ) :
    retTime x (j + 1) ≤ (k : ℕ∞) ↔ ∃ m : ℕ, m ≤ k ∧ retTime x j < (m : ℕ∞) ∧ x m = 0 := by
  have hk : (k : ℕ∞) ≠ ⊤ := ENat.coe_ne_top k
  rw [← ENat.lt_add_one_iff hk]
  show (⨅ (m : ℕ) (_ : retTime x j < (m : ℕ∞)) (_ : x m = 0), (m : ℕ∞)) < (k : ℕ∞) + 1 ↔ _
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, ?_, h1, h2⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h2, h3, ?_⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le h1
    exact_mod_cast this

lemma retTime_succ_le_of_zero {j m : ℕ} (hjm : retTime x j < (m : ℕ∞)) (hm : x m = 0) :
    retTime x (j + 1) ≤ (m : ℕ∞) :=
  (retTime_succ_le_iff x j m).mpr ⟨m, le_rfl, hjm, hm⟩

lemma le_of_retTime_le : ∀ (j k : ℕ), retTime x j ≤ (k : ℕ∞) → j ≤ k
  | 0, _, _ => Nat.zero_le _
  | j + 1, k, h => by
    obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hjm
      · exact h0
    have hj : retTime x j ≤ ((m - 1 : ℕ) : ℕ∞) := by
      have : retTime x j < ((m - 1 + 1 : ℕ) : ℕ∞) := by rwa [Nat.sub_add_cancel hm1]
      exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by exact_mod_cast this)
    have := le_of_retTime_le j (m - 1) hj
    omega

lemma retTime_lt_of_succ_le {j k : ℕ} (h : retTime x (j + 1) ≤ (k : ℕ∞)) :
    retTime x j < (k : ℕ∞) := by
  obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
  exact lt_of_lt_of_le hjm (by exact_mod_cast hmk)

lemma Nset_bdd (k : ℕ) : BddAbove {j : ℕ | retTime x j ≤ (k : ℕ∞)} :=
  ⟨k, fun j hj => le_of_retTime_le x j k hj⟩

lemma Ncount_mem (k : ℕ) : retTime x (NcountNat x k) ≤ (k : ℕ∞) :=
  Nat.sSup_mem ⟨0, by simp [retTime]⟩ (Nset_bdd x k)

lemma Ncount_succ_not (k : ℕ) : ¬ retTime x (NcountNat x k + 1) ≤ (k : ℕ∞) := by
  intro h
  have := le_csSup (Nset_bdd x k) h
  unfold NcountNat at this
  omega

/-- The last return time up to `k`, as a natural number. -/
noncomputable def lastZero (k : ℕ) : ℕ := (retTime x (NcountNat x k)).toNat

lemma retTime_N_eq (k : ℕ) : retTime x (NcountNat x k) = (lastZero x k : ℕ∞) := by
  unfold lastZero
  rw [ENat.coe_toNat]
  exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (Ncount_mem x k)

lemma lastZero_le (k : ℕ) : lastZero x k ≤ k := by
  have := Ncount_mem x k
  rw [retTime_N_eq] at this
  exact_mod_cast this

/-- A finite return time is a zero of the path (or `0`). -/
lemma zero_of_retTime (hx0 : x 0 = 0) : ∀ (j r : ℕ), retTime x j = (r : ℕ∞) → x r = 0
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    rw [this, hx0]
  | j + 1, r, h => by
    obtain ⟨m, hmr, hjm, hm⟩ := (retTime_succ_le_iff x j r).mp (le_of_eq h)
    have h2 := retTime_succ_le_of_zero x hjm hm
    rw [h] at h2
    have : r = m := le_antisymm (by exact_mod_cast h2) hmr
    rw [this]; exact hm

lemma lastZero_zero (hx0 : x 0 = 0) (k : ℕ) : x (lastZero x k) = 0 :=
  zero_of_retTime x hx0 _ _ (retTime_N_eq x k)

lemma no_zero_after_lastZero (k : ℕ) {m : ℕ} (h1 : lastZero x k < m) (h2 : m ≤ k) : x m ≠ 0 := by
  intro hm
  apply Ncount_succ_not x k
  have := retTime_succ_le_of_zero x (j := NcountNat x k) (m := m)
    (by rw [retTime_N_eq]; exact_mod_cast h1) hm
  exact le_trans this (by exact_mod_cast h2)

lemma lastZero_eq_of_zero (hx0 : x 0 = 0) {k : ℕ} (hk : x k = 0) : lastZero x k = k := by
  rcases lt_or_eq_of_le (lastZero_le x k) with h | h
  · exact absurd hk (no_zero_after_lastZero x k h le_rfl)
  · exact h

lemma lastZero_mono (hx0 : x 0 = 0) {k k' : ℕ} (hkk : k ≤ k') : lastZero x k ≤ lastZero x k' := by
  by_contra hc
  push Not at hc
  exact no_zero_after_lastZero x k' hc (le_trans (lastZero_le x k) hkk) (lastZero_zero x hx0 k)

/-- Sum of the busy-period areas up to the `J`-th return. -/
lemma sum_W_eq (p : ℝ) : ∀ (J r : ℕ), retTime x J = (r : ℕ∞) →
    ∑ j ∈ Finset.Icc 1 J, W x p j = ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (x i ^ p)
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    subst this; simp
  | J + 1, r, h => by
    have hlt := retTime_lt_of_succ_le x (le_of_eq h)
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, retTime x J = (r0 : ℕ∞) :=
      ⟨(retTime x J).toNat, (ENat.coe_toNat (ne_top_of_lt hlt)).symm⟩
    have hr0r : r0 < r := by rw [hr0] at hlt; exact_mod_cast hlt
    rw [Finset.sum_Icc_succ_top (by omega), sum_W_eq p J r0 hr0]
    have hW : W x p (J + 1) = ∑ i ∈ Finset.Ioc r0 r, ENNReal.ofReal (x i ^ p) := by
      unfold W
      rw [show J + 1 - 1 = J by omega, hr0, h]
      rw [tsum_eq_sum (s := Finset.Ioc r0 r)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_mem]
        simp only [mem_setOf_eq]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_notMem]
        simp only [mem_setOf_eq, not_and]
        intro h1 h2
        exact hi ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hW]
    have : Finset.Icc 1 r = Finset.Icc 1 r0 ∪ Finset.Ioc r0 r := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

lemma sum_W_N (p : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), ENNReal.ofReal (x i ^ p) :=
  sum_W_eq x p _ _ (retTime_N_eq x k)

lemma sum_W_N_toReal (p : ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
  rw [sum_W_N, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (Real.rpow_nonneg (hx i) p)

lemma V_eq (p : ℝ) (n : ℕ) :
    V x p n = ∑ i ∈ Finset.Ioc (lastZero x n) n, x i ^ p := by
  classical
  unfold V
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, retTime_N_eq x n, Nat.cast_lt]
    omega
  · intro _ _; rfl

end ReflectedRWLDP.SamplePath

end Sec_Renewal

section Sec_ChainProb

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_exp_of_expMoment {P : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) {θ : ℝ}
    (h : expMoment P V θ < ⊤) : Integrable (fun ω => Real.exp (θ * V ω)) P := by
  refine ⟨(measurable_exp.comp (hV.const_mul θ)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have : ∀ ω, ‖Real.exp (θ * V ω)‖ₑ = ENNReal.ofReal (Real.exp (θ * V ω)) := fun ω =>
    Real.enorm_of_nonneg (Real.exp_pos _).le
  simp_rw [this]
  exact h

/-- Under the standing assumptions there is `θ > 0` with `E e^{θ U} < 1`. -/
lemma exists_mgf_lt_one {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ θ > 0, Integrable (fun ω => Real.exp (θ * U 0 ω)) P ∧ mgf (U 0) P θ < 1 := by
  haveI := h.isProbability
  obtain ⟨hm, hp⟩ := h.assumption_2_1
  -- a positive exponent with finite moment
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ expMoment P (U 0) θ0 < ⊤ := by
    unfold thetaPlus at hp
    obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp hp
    obtain ⟨hfin, hθ'⟩ := lt_iSup_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  obtain ⟨θ1, hθ1⟩ : ∃ θ1 : ℝ, θ1 < 0 ∧ expMoment P (U 0) θ1 < ⊤ := by
    unfold thetaMinus at hm
    obtain ⟨θ, hθ⟩ := iInf_lt_iff.mp hm
    obtain ⟨hfin, hθ'⟩ := iInf_lt_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  have hU := h.measurable 0
  have hi0 := integrable_exp_of_expMoment hU hθ0.2
  have hi1 := integrable_exp_of_expMoment hU hθ1.2
  have hsub : Icc θ1 θ0 ⊆ integrableExpSet (U 0) P := by
    intro t ht
    exact (convex_integrableExpSet (X := U 0) (μ := P)).segment_subset hi1 hi0
      (by rw [segment_eq_Icc (by linarith [hθ0.1, hθ1.1])]; exact ht)
  have hint : (0:ℝ) ∈ interior (integrableExpSet (U 0) P) :=
    mem_interior.mpr ⟨Ioo θ1 θ0, fun t ht => hsub (Ioo_subset_Icc_self ht), isOpen_Ioo,
      ⟨hθ1.1, hθ0.1⟩⟩
  have hd : HasDerivAt (mgf (U 0) P) (∫ ω, U 0 ω ∂P) 0 := by
    have := hasDerivAt_mgf hint
    simpa using this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), slope (mgf (U 0) P) 0 θ < 0 ∧ θ ∈ Ioo 0 θ0 := by
    refine ((hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (gt_mem_nhds h.mean_neg)).and (Ioo_mem_nhdsGT hθ0.1)
  obtain ⟨θ, hs, hθ⟩ := hev.exists
  refine ⟨θ, hθ.1, hsub ⟨by linarith [hθ1.1, hθ.1], hθ.2.le⟩, ?_⟩
  rw [slope_def_field, sub_zero, mgf_zero] at hs
  have := (div_neg_iff.mp hs)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hθ.1]
  · linarith

/-- Chernoff bound for a block of `m` consecutive increments. -/
lemma exists_rho {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ a m : ℕ,
      P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω} ≤ ENNReal.ofReal (ρ ^ m) := by
  haveI := h.isProbability
  obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
  refine ⟨mgf (U 0) P θ, mgf_pos hint, hlt, fun a m => ?_⟩
  set s : Finset ℕ := (Finset.range m).map ⟨(a + ·), add_right_injective a⟩
  have hsum : ∀ ω, ∑ i ∈ Finset.range m, U (a + i) ω = (∑ j ∈ s, U j) ω := by
    intro ω
    simp [s, Finset.sum_apply, Finset.sum_map]
  have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
    intro i
    have hid := h.identDistrib i
    have hcomp := hid.comp (measurable_exp.comp (measurable_const_mul θ))
    exact (hcomp.integrable_iff).mpr hint
  have hmgf : ∀ i, mgf (U i) P θ = mgf (U 0) P θ := fun i =>
    by rw [mgf_congr_identDistrib (h.identDistrib i)]
  calc P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω}
      ≤ P {ω | 0 ≤ (∑ j ∈ s, U j) ω} := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        rw [← hsum]; exact hω.le
    _ = ENNReal.ofReal (P.real {ω | 0 ≤ (∑ j ∈ s, U j) ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-θ * 0) * mgf (∑ j ∈ s, U j) P θ) := by
        apply ENNReal.ofReal_le_ofReal
        exact measure_ge_le_exp_mul_mgf 0 hθ.le
          (h.indep.integrable_exp_mul_sum h.measurable (fun i _ => hintU i))
    _ = ENNReal.ofReal (mgf (U 0) P θ ^ m) := by
        rw [mul_zero, Real.exp_zero, one_mul, h.indep.mgf_sum h.measurable s]
        simp only [s, Finset.prod_map, hmgf, Finset.prod_const, Finset.card_map, Finset.card_range]

/-- The chain started at `0` is nonnegative. -/
lemma chain_nonneg (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma chain_succ (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    chain U ω (k + 1) = max (chain U ω k + U k ω) 0 := rfl

/-- After a zero, as long as the chain stays positive it equals the partial sums. -/
lemma chain_run (U : ℕ → Ω → ℝ) (ω : Ω) {a : ℕ} (ha : chain U ω a = 0) :
    ∀ m : ℕ, (∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (a + j)) →
      chain U ω (a + m) = ∑ i ∈ Finset.range m, U (a + i) ω := by
  intro m
  induction m with
  | zero => intro _; simp [ha]
  | succ m ih =>
    intro hpos
    have ih' := ih (fun j h1 h2 => hpos j h1 (by omega))
    have hp := hpos (m + 1) (by omega) le_rfl
    rw [show a + (m + 1) = (a + m) + 1 by ring, chain_succ] at hp ⊢
    rw [Finset.sum_range_succ, ← ih']
    rcases le_total (chain U ω (a + m) + U (a + m) ω) 0 with hle | hle
    · rw [max_eq_right hle] at hp; exact absurd hp (lt_irrefl 0)
    · rw [max_eq_left hle]

end ReflectedRWLDP.SamplePath

end Sec_ChainProb

section Sec_RegenA

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### The Lindley chain of a deterministic sequence, zero counts, and return times -/

/-- The reflected walk from `0` driven by a deterministic increment sequence. -/
noncomputable def lch (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (lch u k + u k) 0

lemma chain_eq_lch {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) : chain U ω = lch (fun i => U i ω) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    show max (lindley 0 U k ω + U k ω) 0 = max (lch (fun i => U i ω) k + U k ω) 0
    rw [← ih]; rfl

/-- Number of zeros of `x` at the times `1, …, n`. -/
noncomputable def zc (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if x (k + 1) = 0 then 1 else 0

lemma zc_zero (x : ℕ → ℝ) : zc x 0 = 0 := rfl

lemma zc_succ (x : ℕ → ℝ) (n : ℕ) : zc x (n + 1) = zc x n + if x (n + 1) = 0 then 1 else 0 := by
  unfold zc; rw [Finset.sum_range_succ]

lemma zc_mono (x : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) : zc x a ≤ zc x b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · rw [zc_succ]; exact le_trans (ih (Nat.lt_succ_iff.mp h)) (Nat.le_add_right _ _)
    · rw [le_antisymm hab h]

lemma zc_succ_le (x : ℕ → ℝ) (n : ℕ) : zc x (n + 1) ≤ zc x n + 1 := by
  rw [zc_succ]; split_ifs <;> omega

/-- `T_j ≤ n` iff at least `j` zeros occur in `1, …, n`. -/
lemma retTime_le_iff (x : ℕ → ℝ) : ∀ (j n : ℕ), retTime x j ≤ (n : ℕ∞) ↔ j ≤ zc x n := by
  intro j
  induction j with
  | zero => intro n; simp [retTime]
  | succ j ih =>
    intro n
    rw [retTime_succ_le_iff]
    constructor
    · rintro ⟨m, hmn, hlt, hm0⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        rcases m with _ | m'
        · exact absurd hlt (by simp)
        · exact ⟨m', rfl⟩
      have h1 : retTime x j ≤ (m' : ℕ∞) := by
        have : retTime x j < ((m' + 1 : ℕ) : ℕ∞) := hlt
        rw [Nat.cast_add, Nat.cast_one] at this
        exact Order.le_of_lt_add_one this
      have h2 := (ih m').mp h1
      have h3 : zc x (m' + 1) = zc x m' + 1 := by rw [zc_succ, if_pos hm0]
      have h4 := zc_mono x hmn
      omega
    · intro hle
      have hex : ∃ m, j + 1 ≤ zc x m := ⟨n, hle⟩
      set m := Nat.find hex
      have hm : j + 1 ≤ zc x m := Nat.find_spec hex
      have hmn : m ≤ n := Nat.find_min' hex hle
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := by
        rcases hm0 : m with _ | m'
        · rw [hm0, zc_zero] at hm; omega
        · exact ⟨m', rfl⟩
      have hlt : ¬ j + 1 ≤ zc x m' := Nat.find_min hex (by omega)
      rw [hm', zc_succ] at hm
      have hz : x (m' + 1) = 0 := by
        by_contra hc; rw [if_neg hc] at hm; omega
      refine ⟨m' + 1, by omega, ?_, hz⟩
      have : retTime x j ≤ (m' : ℕ∞) := (ih m').mpr (by rw [if_pos hz] at hm; omega)
      calc retTime x j ≤ (m' : ℕ∞) := this
        _ < ((m' + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m'

/-- Two elements of `ℕ∞` with the same lower sets of naturals are equal. -/
lemma enat_eq_of_le_iff {a b : ℕ∞} (h : ∀ n : ℕ, a ≤ (n : ℕ∞) ↔ b ≤ (n : ℕ∞)) : a = b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe b => exact absurd ((h b).mpr le_rfl) (by simp)
  | coe a =>
    have h1 := (h a).mp le_rfl
    induction b using ENat.recTopCoe with
    | top => simp at h1
    | coe b =>
      have h2 := (h b).mpr le_rfl
      exact_mod_cast le_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

lemma retTime_mono (x : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) : retTime x i ≤ retTime x j := by
  induction h : retTime x j using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have := (retTime_le_iff x j n).mp (le_of_eq h)
    exact (retTime_le_iff x i n).mpr (le_trans hij this)

/-! ### Agreement: the first cycles depend only on the path up to their end -/

lemma lch_agree {u u' : ℕ → ℝ} {m : ℕ} (h : ∀ i < m, u i = u' i) : ∀ i ≤ m, lch u i = lch u' i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    show max (lch u i + u i) 0 = max (lch u' i + u' i) 0
    rw [ih (by omega), h i (by omega)]

lemma zc_agree {x x' : ℕ → ℝ} {m : ℕ} (h : ∀ i ≤ m, x i = x' i) : ∀ n ≤ m, zc x n = zc x' n := by
  intro n hn
  unfold zc
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h (k + 1) (by simp at hk; omega)]

lemma retTime_agree {x x' : ℕ → ℝ} {m J : ℕ} (h : ∀ i ≤ m, x i = x' i)
    (hJ : retTime x J ≤ (m : ℕ∞)) : ∀ j ≤ J, retTime x' j = retTime x j := by
  intro j hj
  have hJz := (retTime_le_iff x J m).mp hJ
  apply enat_eq_of_le_iff
  intro n
  rw [retTime_le_iff, retTime_le_iff]
  rcases le_total n m with hn | hn
  · rw [zc_agree h n hn]
  · have e1 := zc_mono x hn
    have e2 := zc_mono x' hn
    rw [← zc_agree h m le_rfl] at e2
    constructor <;> intro _ <;> omega

lemma W_agree {x x' : ℕ → ℝ} {m J : ℕ} (h : ∀ i ≤ m, x i = x' i)
    (hJ : retTime x J ≤ (m : ℕ∞)) (p : ℝ) : ∀ j ≤ J, W x' p j = W x p j := by
  intro j hj
  unfold W
  rw [retTime_agree h hJ j hj, retTime_agree h hJ (j - 1) (by omega)]
  refine tsum_congr fun i => ?_
  simp only [Set.indicator_apply, mem_setOf_eq]
  split_ifs with hi
  · have : (i : ℕ∞) ≤ (m : ℕ∞) := le_trans hi.2 (le_trans (retTime_mono x hj) hJ)
    rw [h i (by exact_mod_cast this)]
  · rfl

/-! ### Shifting at a zero -/

lemma lch_shift {u : ℕ → ℝ} {m : ℕ} (hm : lch u m = 0) :
    ∀ j, lch u (m + j) = lch (fun i => u (m + i)) j := by
  intro j
  induction j with
  | zero => rw [add_zero]; exact hm
  | succ j ih =>
    show max (lch u (m + j) + u (m + j)) 0 = max (lch (fun i => u (m + i)) j + u (m + j)) 0
    rw [ih]

lemma zc_shift {x y : ℕ → ℝ} {m : ℕ} (h : ∀ j, x (m + j) = y j) :
    ∀ n, zc x (m + n) = zc x m + zc y n := by
  intro n
  induction n with
  | zero => simp [zc_zero]
  | succ n ih =>
    rw [← add_assoc, zc_succ, ih, zc_succ, show m + n + 1 = m + (n + 1) by ring, h (n + 1)]
    ring

lemma zc_retTime {x : ℕ → ℝ} {J m : ℕ} (hJ : retTime x J = (m : ℕ∞)) : zc x m = J := by
  have h1 := (retTime_le_iff x J m).mp (le_of_eq hJ)
  by_contra hne
  have h2 : J + 1 ≤ zc x m := by omega
  have h3 := (retTime_le_iff x (J + 1) m).mpr h2
  have h4 := retTime_lt_of_succ_le x h3
  rw [hJ] at h4
  exact lt_irrefl _ h4

lemma retTime_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) : ∀ i, retTime x (J + i) = (m : ℕ∞) + retTime y i := by
  intro i
  have hzm := zc_retTime hJ
  apply enat_eq_of_le_iff
  intro n
  rw [retTime_le_iff]
  rcases le_or_gt m n with hn | hn
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [zc_shift h n', hzm, Nat.cast_add,
      ENat.add_le_add_iff_left (ENat.natCast_ne_top m), retTime_le_iff]
    omega
  · constructor
    · intro hle
      exfalso
      have : J ≤ zc x n := by omega
      have h5 := (retTime_le_iff x J n).mpr this
      rw [hJ] at h5
      exact absurd (by exact_mod_cast h5 : m ≤ n) (not_le.mpr hn)
    · intro hle
      exfalso
      have : (m : ℕ∞) ≤ (n : ℕ∞) := le_trans le_self_add hle
      exact absurd (by exact_mod_cast this : m ≤ n) (not_le.mpr hn)

lemma W_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) (p : ℝ) {i : ℕ} (hi : 1 ≤ i) : W x p (J + i) = W y p i := by
  unfold W
  have e1 : J + i - 1 = J + (i - 1) := by omega
  rw [e1, retTime_shift h hJ, retTime_shift h hJ]
  set f : ℕ → ℝ≥0∞ := fun k => indicator {k : ℕ | (m : ℕ∞) + retTime y (i - 1) < (k : ℕ∞) ∧
      (k : ℕ∞) ≤ (m : ℕ∞) + retTime y i} (fun k : ℕ => ENNReal.ofReal (x k ^ p)) k
  have hsplit := (ENNReal.summable (f := fun n => f (n + m))).sum_add_tsum_nat_add'
  rw [← hsplit]
  have hzero : ∑ k ∈ Finset.range m, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [f]
    apply indicator_of_notMem
    rintro ⟨h1, _⟩
    have : (k : ℕ∞) < (m : ℕ∞) := by exact_mod_cast Finset.mem_range.mp hk
    exact absurd (lt_of_le_of_lt le_self_add h1) (not_lt.mpr this.le)
  rw [hzero, zero_add]
  refine tsum_congr fun k => ?_
  simp only [f]
  have hc : ((k + m : ℕ) : ℕ∞) = (m : ℕ∞) + (k : ℕ∞) := by push_cast; ring
  by_cases hk : retTime y (i - 1) < (k : ℕ∞) ∧ (k : ℕ∞) ≤ retTime y i
  · rw [indicator_of_mem (s := {k : ℕ | retTime y (i - 1) < (k : ℕ∞) ∧ (k : ℕ∞) ≤ retTime y i}) hk,
      indicator_of_mem]
    · rw [show k + m = m + k by ring, h k]
    · simp only [mem_setOf_eq, hc]
      exact ⟨(ENat.add_lt_add_iff_left (ENat.natCast_ne_top m)).mpr hk.1,
        (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mpr hk.2⟩
  · rw [indicator_of_notMem (s := {k : ℕ | retTime y (i - 1) < (k : ℕ∞) ∧ (k : ℕ∞) ≤ retTime y i}) hk,
      indicator_of_notMem]
    simp only [mem_setOf_eq, hc]
    intro hc2
    apply hk
    exact ⟨(ENat.add_lt_add_iff_left (ENat.natCast_ne_top m)).mp hc2.1,
      (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp hc2.2⟩

lemma blocksum_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) (p : ℝ) (L : ℕ) :
    ∑ j ∈ Finset.Ioc J (J + L), W x p j = ∑ j ∈ Finset.Ioc 0 L, W y p j := by
  have hI : Finset.Ioc J (J + L) = (Finset.Ioc 0 L).map (addLeftEmbedding J) := by
    rw [Finset.map_add_left_Ioc, add_zero]
  rw [hI, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact W_shift h hJ p (Finset.mem_Ioc.mp hj).1

end ReflectedRWLDP.SamplePath

end Sec_RegenA

section Sec_RegenB

open MeasureTheory Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Measurability of the cycle functionals on the sequence space -/

lemma measurable_lch (k : ℕ) : Measurable (fun u : ℕ → ℝ => lch u k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    show Measurable (fun u : ℕ → ℝ => max (lch u k + u k) 0)
    exact (ih.add (measurable_pi_apply k)).max measurable_const

lemma measurable_zc (n : ℕ) : Measurable (fun u : ℕ → ℝ => zc (lch u) n) := by
  apply measurable_to_countable'
  intro v
  unfold zc
  have : ∀ k, Measurable (fun u : ℕ → ℝ => if lch u (k + 1) = 0 then (1 : ℕ) else 0) := fun k =>
    Measurable.ite (measurableSet_eq_fun (measurable_lch (k + 1)) measurable_const)
      measurable_const measurable_const
  exact (Finset.measurable_sum (Finset.range n) fun k _ => this k) (MeasurableSet.of_discrete)

lemma measurableSet_retTime_le (j n : ℕ) :
    MeasurableSet {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)} := by
  have : {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)} =
      (fun u => zc (lch u) n) ⁻¹' Ici j := by
    ext u; simp [retTime_le_iff]
  rw [this]
  exact measurable_zc n MeasurableSet.of_discrete

lemma measurable_retTime (j : ℕ) : Measurable (fun u : ℕ → ℝ => retTime (lch u) j) := by
  apply measurable_to_countable'
  intro v
  induction v using ENat.recTopCoe with
  | top =>
    have : (fun u : ℕ → ℝ => retTime (lch u) j) ⁻¹' {⊤} =
        ⋂ n : ℕ, {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)}ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff, mem_setOf_eq]
      constructor
      · intro hu n hn; rw [hu] at hn; simp at hn
      · intro hu
        induction hv : retTime (lch u) j using ENat.recTopCoe with
        | top => rfl
        | coe a => exact absurd (le_of_eq hv) (hu a)
    rw [this]
    exact MeasurableSet.iInter fun n => (measurableSet_retTime_le j n).compl
  | coe n =>
    have : (fun u : ℕ → ℝ => retTime (lch u) j) ⁻¹' {(n : ℕ∞)} =
        {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)} ∩
          ⋂ k ∈ Finset.range n, {u : ℕ → ℝ | retTime (lch u) j ≤ (k : ℕ∞)}ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_setOf_eq, Finset.mem_range]
      constructor
      · intro hu
        refine ⟨le_of_eq hu, fun k hk hle => ?_⟩
        rw [hu] at hle
        exact absurd (by exact_mod_cast hle : n ≤ k) (not_le.mpr hk)
      · rintro ⟨h1, h2⟩
        obtain ⟨a, ha, han⟩ := ENat.le_natCast_iff.mp h1
        rcases lt_or_eq_of_le han with hlt | heq
        · exact absurd (le_of_eq ha) (h2 a hlt)
        · rw [ha, heq]
    rw [this]
    exact (measurableSet_retTime_le j n).inter
      (Finset.measurableSet_biInter _ fun k _ => (measurableSet_retTime_le j k).compl)

lemma measurable_W (p : ℝ) (j : ℕ) : Measurable (fun u : ℕ → ℝ => W (lch u) p j) := by
  unfold W
  refine Measurable.ennreal_tsum fun i => ?_
  simp only [Set.indicator_apply, mem_setOf_eq]
  have hs : MeasurableSet {u : ℕ → ℝ | retTime (lch u) (j - 1) < (i : ℕ∞) ∧
      (i : ℕ∞) ≤ retTime (lch u) j} :=
    (measurable_retTime (j - 1) (MeasurableSet.of_discrete (s := Iio (i : ℕ∞)))).inter
      (measurable_retTime j (MeasurableSet.of_discrete (s := Ici (i : ℕ∞))))
  exact Measurable.ite hs ((measurable_lch i).pow_const p).ennreal_ofReal measurable_const

lemma measurable_blocksum (p : ℝ) (a b : ℕ) :
    Measurable (fun u : ℕ → ℝ => ∑ j ∈ Finset.Ioc a b, W (lch u) p j) :=
  Finset.measurable_sum _ fun j _ => measurable_W p j

end ReflectedRWLDP.SamplePath

end Sec_RegenB

section Sec_RegenC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The increment sequence as a random element of `ℕ → ℝ`. -/
def useq (U : ℕ → Ω → ℝ) (ω : Ω) : ℕ → ℝ := fun i => U i ω
/-- The increments before time `m` (padded with zeros). -/
noncomputable def tseq (U : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℕ → ℝ :=
  fun i => if i < m then U i ω else 0
/-- The increments from time `m` on. -/
def sseq (U : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℕ → ℝ := fun i => U (m + i) ω

lemma measurable_useq {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) : Measurable (useq U) :=
  measurable_pi_lambda _ hU

lemma measurable_sseq {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (m : ℕ) :
    Measurable (sseq U m) :=
  measurable_pi_lambda _ fun i => hU (m + i)

lemma measurable_tseq {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (m : ℕ) :
    Measurable (tseq U m) :=
  measurable_pi_lambda _ fun i => by
    by_cases hi : i < m
    · simp only [tseq, if_pos hi]; exact hU i
    · simp only [tseq, if_neg hi]; exact measurable_const

/-- The shifted increment sequence has the same law as the original one. -/
lemma map_sseq_eq {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (m : ℕ) : P.map (sseq U m) = P.map (useq U) := by
  have h1 : P.map (useq U) = Measure.infinitePi fun i => P.map (U i) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map hU).mp hind
  have hind' : iIndepFun (fun i => U (m + i)) P := hind.precomp (add_right_injective m)
  have h2 : P.map (sseq U m) = Measure.infinitePi fun i => P.map (U (m + i)) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => hU (m + i))).mp hind'
  rw [h1, h2]
  congr 1
  funext i
  rw [(hid (m + i)).map_eq, (hid i).map_eq]

lemma prob_sseq {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (m : ℕ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P (sseq U m ⁻¹' B) = P (useq U ⁻¹' B) := by
  rw [← Measure.map_apply (measurable_sseq hU m) hB, ← Measure.map_apply (measurable_useq hU) hB,
    map_sseq_eq hU hind hid m]

/-- The increments before `m` are independent of the increments from `m` on. -/
lemma prob_tseq_sseq {P : Measure Ω} {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun U P) (m : ℕ) {S B : Set (ℕ → ℝ)} (hS : MeasurableSet S)
    (hB : MeasurableSet B) :
    P (tseq U m ⁻¹' S ∩ sseq U m ⁻¹' B) = P (tseq U m ⁻¹' S) * P (sseq U m ⁻¹' B) := by
  set mU : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (U i) inferInstance
  have hI : iIndep mU P := (iIndepFun_iff_iIndep _ _ _).mp hind
  have hle : ∀ i, mU i ≤ ‹MeasurableSpace Ω› := fun i => (hU i).comap_le
  have hInd := indep_iSup_of_disjoint hle hI (S := Iio m) (T := Ici m)
    (Set.disjoint_left.mpr fun i h1 h2 => absurd (mem_Iio.mp h1) (not_lt.mpr (mem_Ici.mp h2)))
  have ht : Measurable[⨆ i ∈ Iio m, mU i] (tseq U m) := by
    refine @measurable_pi_lambda Ω ℕ (fun _ => ℝ) (⨆ i ∈ Iio m, mU i) _ _ fun i => ?_
    by_cases hi : i < m
    · have : (fun c => tseq U m c i) = U i := by funext c; simp [tseq, hi]
      rw [this]
      exact (comap_measurable (U i)).mono (le_iSup₂ (f := fun i _ => mU i) i hi) le_rfl
    · have : (fun c => tseq U m c i) = fun _ => 0 := by funext c; simp [tseq, hi]
      rw [this]; exact @measurable_const _ _ _ (⨆ i ∈ Iio m, mU i) _
  have hs : Measurable[⨆ i ∈ Ici m, mU i] (sseq U m) := by
    refine @measurable_pi_lambda Ω ℕ (fun _ => ℝ) (⨆ i ∈ Ici m, mU i) _ _ fun i => ?_
    exact (comap_measurable (U (m + i))).mono
      (le_iSup₂ (f := fun i _ => mU i) (m + i) (mem_Ici.mpr (Nat.le_add_right m i))) le_rfl
  exact (Indep_iff _ _ P).mp hInd _ _ (ht hS) (hs hB)

/-- Before time `m` the chain of the truncated sequence equals the chain. -/
lemma lch_tseq (U : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ∀ i ≤ m, lch (tseq U m ω) i = lch (useq U ω) i :=
  lch_agree fun i hi => by simp [tseq, useq, hi]

/-- After a zero at time `m`, the chain is the chain of the shifted sequence. -/
lemma lch_sseq (U : ℕ → Ω → ℝ) {m : ℕ} {ω : Ω} (hm : lch (useq U ω) m = 0) :
    ∀ j, lch (useq U ω) (m + j) = lch (sseq U m ω) j :=
  lch_shift hm

/-- **One regeneration step.** Conditionally on the first `J` cycles (an event `G` determined by the
path up to `T_J`), the increments after `T_J` are a fresh copy of the increment sequence. -/
lemma regen_step {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (J : ℕ) (G : (ℕ → ℝ) → Prop) (hGm : MeasurableSet {u : ℕ → ℝ | G (lch u)})
    (hG : ∀ (x x' : ℕ → ℝ) (m : ℕ), retTime x J = (m : ℕ∞) → (∀ i ≤ m, x i = x' i) →
      (G x ↔ G x'))
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω)) ∧
        sseq U m ω ∈ B} =
      P {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} * P (useq U ⁻¹' B) := by
  set S : ℕ → Set (ℕ → ℝ) := fun m => {u | retTime (lch u) J = (m : ℕ∞) ∧ G (lch u)}
  have hSm : ∀ m, MeasurableSet (S m) := fun m =>
    (measurable_retTime J (MeasurableSet.of_discrete (s := {(m : ℕ∞)}))).inter hGm
  -- the event `{T_J = m} ∩ G` only depends on the increments before `m`
  have hE : ∀ m : ℕ, {ω | retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω))} =
      tseq U m ⁻¹' S m := by
    intro m
    ext ω
    simp only [mem_setOf_eq, mem_preimage, S]
    have hag := lch_tseq U m ω
    constructor
    · rintro ⟨h1, h2⟩
      have hr := retTime_agree (fun i hi => (hag i hi).symm) (le_of_eq h1) J le_rfl
      refine ⟨hr.trans h1, (hG _ _ m h1 (fun i hi => (hag i hi).symm)).mp h2⟩
    · rintro ⟨h1, h2⟩
      have hr := retTime_agree hag (le_of_eq h1) J le_rfl
      refine ⟨hr.trans h1, (hG _ _ m h1 hag).mp h2⟩
  have hunion : {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω)) ∧
      sseq U m ω ∈ B} = ⋃ m, (tseq U m ⁻¹' S m ∩ sseq U m ⁻¹' B) := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨m, h1, h2, h3⟩
      refine ⟨m, ?_, h3⟩
      have : ω ∈ {ω | retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω))} := ⟨h1, h2⟩
      rw [hE m] at this; exact this
    · rintro ⟨m, h1, h3⟩
      have : ω ∈ tseq U m ⁻¹' S m := h1
      rw [← hE m] at this
      exact ⟨m, this.1, this.2, h3⟩
  have hunion2 : {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} =
      ⋃ m, tseq U m ⁻¹' S m := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h1
      refine ⟨m, ?_⟩
      rw [← hE m]; exact ⟨hm.symm, h2⟩
    · rintro ⟨m, hm⟩
      rw [← hE m] at hm
      exact ⟨by rw [hm.1]; exact ENat.natCast_ne_top m, hm.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m => tseq U m ⁻¹' S m) := by
    intro a b hab
    rw [Function.onFun, ← hE a, ← hE b]
    refine Set.disjoint_left.mpr fun ω h1 h2 => hab ?_
    have := h1.1.symm.trans h2.1
    exact_mod_cast this
  rw [hunion, hunion2, measure_iUnion, measure_iUnion hdisj, ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun m => ?_
    rw [prob_tseq_sseq hU hind m (hSm m) hB, prob_sseq hU hind hid m hB]
  · exact fun m => (measurable_tseq hU m) (hSm m)
  · intro a b hab
    exact (hdisj hab).mono inter_subset_left inter_subset_left
  · exact fun m => ((measurable_tseq hU m) (hSm m)).inter ((measurable_sseq hU m) hB)

end ReflectedRWLDP.SamplePath

end Sec_RegenC

section Sec_RegenD

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma lch_nonneg (u : ℕ → ℝ) (k : ℕ) : 0 ≤ lch u k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

lemma lch_zero (u : ℕ → ℝ) : lch u 0 = 0 := rfl

lemma chain_eq_lch_useq (U : ℕ → Ω → ℝ) (ω : Ω) : chain U ω = lch (useq U ω) :=
  chain_eq_lch U ω

lemma measurableSet_retTime_eq_top (J : ℕ) :
    MeasurableSet {u : ℕ → ℝ | retTime (lch u) J = ⊤} :=
  measurable_retTime J (MeasurableSet.of_discrete (s := {⊤}))

/-- The chain returns to `0` almost surely. -/
lemma retTime_one_ne_top_ae {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    P {ω | retTime (lch (useq U ω)) 1 = ⊤} = 0 := by
  haveI := h.isProbability
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  have hsub : ∀ m : ℕ, {ω | retTime (lch (useq U ω)) 1 = ⊤} ⊆
      {ω | 0 < ∑ i ∈ Finset.range (m + 1), U (0 + i) ω} := by
    intro m ω hω
    simp only [mem_setOf_eq] at hω ⊢
    have hno : ∀ n, zc (lch (useq U ω)) n = 0 := by
      intro n
      by_contra hne
      have := (retTime_le_iff (lch (useq U ω)) 1 n).mpr (by omega)
      rw [hω] at this; simp at this
    have hpos : ∀ j, 1 ≤ j → 0 < chain U ω (0 + j) := by
      intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := hno (j' + 1)
      rw [zc_succ] at h1
      have hz : lch (useq U ω) (j' + 1) ≠ 0 := by
        intro hz; rw [if_pos hz] at h1; omega
      rw [zero_add, chain_eq_lch_useq]
      exact lt_of_le_of_ne (lch_nonneg _ _) (Ne.symm hz)
    have hrun := chain_run U ω (a := 0) (by rw [chain_eq_lch_useq]; rfl) (m + 1)
      (fun j h1 _ => hpos j h1)
    rw [← hrun]
    exact hpos (m + 1) (by omega)
  have hle : ∀ m : ℕ, P {ω | retTime (lch (useq U ω)) 1 = ⊤} ≤ ENNReal.ofReal (ρ ^ (m + 1)) :=
    fun m => le_trans (measure_mono (hsub m)) (hρ 0 (m + 1))
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (ρ ^ (m + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1)
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-- All regeneration times are finite almost surely. -/
lemma retTime_ne_top_ae {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∀ J, P {ω | retTime (lch (useq U ω)) J = ⊤} = 0 := by
  haveI := h.isProbability
  have hU := h.measurable
  intro J
  induction J with
  | zero => simp [retTime]
  | succ J ih =>
    set B : Set (ℕ → ℝ) := {u | retTime (lch u) 1 ≠ ⊤}
    have hB : MeasurableSet B := (measurableSet_retTime_eq_top 1).compl
    have hstep := regen_step hU h.indep h.identDistrib J (fun _ => True) MeasurableSet.univ
      (fun _ _ _ _ _ => Iff.rfl) hB
    have hP1 : P (useq U ⁻¹' B) = 1 := by
      have : useq U ⁻¹' B = {ω | retTime (lch (useq U ω)) 1 = ⊤}ᶜ := by ext ω; simp [B]
      have hm1 : MeasurableSet {ω | retTime (lch (useq U ω)) 1 = ⊤} :=
        (measurable_useq hU) (measurableSet_retTime_eq_top 1)
      rw [this, prob_compl_eq_one_sub hm1, retTime_one_ne_top_ae h, tsub_zero]
    have hP2 : P {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ True} = 1 := by
      have : {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ True} =
          {ω | retTime (lch (useq U ω)) J = ⊤}ᶜ := by ext ω; simp
      have hm1 : MeasurableSet {ω | retTime (lch (useq U ω)) J = ⊤} :=
        (measurable_useq hU) (measurableSet_retTime_eq_top J)
      rw [this, prob_compl_eq_one_sub hm1, ih, tsub_zero]
    rw [hP1, hP2, one_mul] at hstep
    have hsub : {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ True ∧ sseq U m ω ∈ B} ⊆
        {ω | retTime (lch (useq U ω)) (J + 1) = ⊤}ᶜ := by
      rintro ω ⟨m, hm, -, hB'⟩
      simp only [mem_compl_iff, mem_setOf_eq]
      have hz : lch (useq U ω) m = 0 := zero_of_retTime _ (lch_zero _) J m hm
      rw [retTime_shift (lch_sseq U hz) hm 1]
      exact WithTop.add_ne_top.mpr ⟨ENat.natCast_ne_top m, hB'⟩
    have hmeas : MeasurableSet {ω | retTime (lch (useq U ω)) (J + 1) = ⊤} :=
      (measurable_useq hU) (measurableSet_retTime_eq_top (J + 1))
    have h1 : 1 ≤ 1 - P {ω | retTime (lch (useq U ω)) (J + 1) = ⊤} := by
      rw [← prob_compl_eq_one_sub hmeas]; exact le_trans hstep.symm.le (measure_mono hsub)
    by_contra hc
    have hpos : 0 < P {ω | retTime (lch (useq U ω)) (J + 1) = ⊤} := pos_iff_ne_zero.mpr hc
    exact absurd h1 (not_le.mpr (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'))

/-- **Independence of block sums of cycle areas** (ℕ-indexed form). -/
lemma blocks_indep_nat {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (i : ℕ → ℕ) (hmono : Monotone i) (c : ℕ → ℝ≥0∞) : ∀ K : ℕ,
    P {ω | ∀ l < K, c l ≤ ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W (lch (useq U ω)) p j} =
      ∏ l ∈ Finset.range K,
        P {ω | c l ≤ ∑ j ∈ Finset.Ioc 0 (i (l + 1) - i l), W (lch (useq U ω)) p j} := by
  haveI := h.isProbability
  have hU := h.measurable
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set J := i K
    set L := i (K + 1) - i K
    have hJL : J + L = i (K + 1) := by simp only [J, L]; have := hmono (Nat.le_add_right K 1); omega
    set G : (ℕ → ℝ) → Prop := fun x =>
      ∀ l < K, c l ≤ ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W x p j
    set B : Set (ℕ → ℝ) := {u | c K ≤ ∑ j ∈ Finset.Ioc 0 L, W (lch u) p j}
    have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_blocksum p 0 L)
    have hGm : MeasurableSet {u : ℕ → ℝ | G (lch u)} := by
      simp only [G, setOf_forall]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (measurable_blocksum p _ _)
    have hG : ∀ (x x' : ℕ → ℝ) (m : ℕ), retTime x J = (m : ℕ∞) → (∀ i ≤ m, x i = x' i) →
        (G x ↔ G x') := by
      intro x x' m hm hag
      have hW := W_agree hag (le_of_eq hm) p
      simp only [G]
      refine forall₂_congr fun l hl => ?_
      have hsum : ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W x p j =
          ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W x' p j :=
        Finset.sum_congr rfl fun j hj =>
          (hW j (le_trans (Finset.mem_Ioc.mp hj).2 (hmono (by omega)))).symm
      rw [hsum]
    have hstep := regen_step hU h.indep h.identDistrib J G hGm hG hB
    -- identify the events up to the null set `{T_J = ∞}`
    set E := {ω | ∀ l < K + 1, c l ≤ ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W (lch (useq U ω)) p j}
    set Z := {ω | retTime (lch (useq U ω)) J = ⊤}
    have hZ : P Z = 0 := retTime_ne_top_ae h J
    have hmemE : ∀ ω (m : ℕ), retTime (lch (useq U ω)) J = (m : ℕ∞) →
        (ω ∈ E ↔ G (lch (useq U ω)) ∧ sseq U m ω ∈ B) := by
      intro ω m hm
      have hz : lch (useq U ω) m = 0 := zero_of_retTime _ (lch_zero _) J m hm
      have hbs : ∑ j ∈ Finset.Ioc (i K) (i (K + 1)), W (lch (useq U ω)) p j =
          ∑ j ∈ Finset.Ioc 0 L, W (lch (sseq U m ω)) p j := by
        have := blocksum_shift (lch_sseq U hz) hm p L
        rwa [hJL] at this
      simp only [E, B, G, mem_setOf_eq, Nat.forall_lt_succ_right]
      rw [hbs]
    have h1 : P E = P {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧
        G (lch (useq U ω)) ∧ sseq U m ω ∈ B} := by
      apply le_antisymm
      · calc P E ≤ P ({ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧
              G (lch (useq U ω)) ∧ sseq U m ω ∈ B} ∪ Z) := by
              apply measure_mono
              intro ω hω
              by_cases hT : retTime (lch (useq U ω)) J = ⊤
              · exact Or.inr hT
              · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hT
                exact Or.inl ⟨m, hm.symm, (hmemE ω m hm.symm).mp hω⟩
          _ ≤ _ + P Z := measure_union_le _ _
          _ = _ := by rw [hZ, add_zero]
      · apply measure_mono
        rintro ω ⟨m, hm, hGω, hBω⟩
        exact (hmemE ω m hm).mpr ⟨hGω, hBω⟩
    have h2 : P {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} =
        P {ω | G (lch (useq U ω))} := by
      apply le_antisymm (measure_mono fun ω hω => hω.2)
      calc P {ω | G (lch (useq U ω))}
          ≤ P ({ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} ∪ Z) := by
            apply measure_mono
            intro ω hω
            by_cases hT : retTime (lch (useq U ω)) J = ⊤
            · exact Or.inr hT
            · exact Or.inl ⟨hT, hω⟩
        _ ≤ _ + P Z := measure_union_le _ _
        _ = _ := by rw [hZ, add_zero]
    rw [h1, hstep, h2, Finset.prod_range_succ]
    congr 1

/-- **Regeneration: block sums of cycle areas over disjoint consecutive index ranges are independent,
and a block of `L` consecutive cycles has the law of the first `L` cycles.** -/
theorem cycle_blocks_indep_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (k : ℕ) (i : Fin (k + 1) → ℕ) (hi : Monotone i) (c : Fin k → ℝ≥0∞) :
    P {ω | ∀ l : Fin k, c l ≤ ∑ j ∈ Finset.Ioc (i l.castSucc) (i l.succ), W (chain U ω) p j} =
      ∏ l : Fin k,
        P {ω | c l ≤ ∑ j ∈ Finset.Ioc 0 (i l.succ - i l.castSucc), W (chain U ω) p j} := by
  set i' : ℕ → ℕ := fun n => i ⟨min n k, by omega⟩
  have hi' : Monotone i' := fun a b hab => hi (Fin.mk_le_mk.mpr (min_le_min_right k hab))
  set c' : ℕ → ℝ≥0∞ := fun n => if hn : n < k then c ⟨n, hn⟩ else 0
  have hcast : ∀ l : Fin k, i l.castSucc = i' l ∧ i l.succ = i' (l + 1) := by
    intro l
    constructor
    · simp only [i']; congr 1; ext; simp [min_eq_left l.2.le]
    · simp only [i']; congr 1; ext; simp [min_eq_left (Nat.succ_le_of_lt l.2)]
  have hE : {ω | ∀ l : Fin k, c l ≤ ∑ j ∈ Finset.Ioc (i l.castSucc) (i l.succ),
      W (chain U ω) p j} = {ω | ∀ l < k, c' l ≤ ∑ j ∈ Finset.Ioc (i' l) (i' (l + 1)),
      W (lch (useq U ω)) p j} := by
    ext ω
    simp only [mem_setOf_eq, chain_eq_lch_useq]
    constructor
    · intro hω l hl
      have := hω ⟨l, hl⟩
      rw [(hcast ⟨l, hl⟩).1, (hcast ⟨l, hl⟩).2] at this
      simpa [c', hl] using this
    · intro hω l
      have := hω l l.2
      rw [(hcast l).1, (hcast l).2]
      simpa [c', l.2] using this
  rw [hE, blocks_indep_nat h i' hi' c' k, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [(hcast l).1, (hcast l).2]
  simp only [c', dif_pos l.2, chain_eq_lch_useq]

end ReflectedRWLDP.SamplePath

end Sec_RegenD

section Sec_RegenE

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The data of the `j`-th cycle: its length `τ_j = T_j − T_{j−1}` and its area `W_j`. -/
noncomputable def cyc (p : ℝ) (j : ℕ) (x : ℕ → ℝ) : ℕ∞ × ℝ≥0∞ :=
  (retTime x j - retTime x (j - 1), W x p j)

lemma measurable_cyc (p : ℝ) (j : ℕ) : Measurable (fun u : ℕ → ℝ => cyc p j (lch u)) := by
  refine Measurable.prodMk ?_ (measurable_W p j)
  exact (measurable_of_countable (fun q : ℕ∞ × ℕ∞ => q.1 - q.2)).comp
    ((measurable_retTime j).prodMk (measurable_retTime (j - 1)))

lemma cyc_agree {x x' : ℕ → ℝ} {m J : ℕ} (h : ∀ i ≤ m, x i = x' i)
    (hJ : retTime x J ≤ (m : ℕ∞)) (p : ℝ) {j : ℕ} (hj : j ≤ J) : cyc p j x' = cyc p j x := by
  unfold cyc
  rw [retTime_agree h hJ j hj, retTime_agree h hJ (j - 1) (by omega), W_agree h hJ p j hj]

lemma enat_add_sub_cancel (m : ℕ) (a : ℕ∞) : (m : ℕ∞) + a - (m : ℕ∞) = a := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe a => rw [← Nat.cast_add, ← ENat.coe_sub, Nat.add_sub_cancel_left]

lemma cyc_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) (p : ℝ) : cyc p (J + 1) x = cyc p 1 y := by
  unfold cyc
  rw [Nat.add_sub_cancel, retTime_shift h hJ 1, hJ, W_shift h hJ p le_rfl, enat_add_sub_cancel]
  simp [retTime]

/-- Joint law of the first `K` cycles: a product. -/
lemma cycles_prod {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (A : ℕ → Set (ℕ∞ × ℝ≥0∞)) (hA : ∀ l, MeasurableSet (A l)) : ∀ K : ℕ,
    P {ω | ∀ l < K, cyc p (l + 1) (lch (useq U ω)) ∈ A l} =
      ∏ l ∈ Finset.range K, P {ω | cyc p 1 (lch (useq U ω)) ∈ A l} := by
  haveI := h.isProbability
  have hU := h.measurable
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set G : (ℕ → ℝ) → Prop := fun x => ∀ l < K, cyc p (l + 1) x ∈ A l
    set B : Set (ℕ → ℝ) := {u | cyc p 1 (lch u) ∈ A K}
    have hB : MeasurableSet B := measurable_cyc p 1 (hA K)
    have hGm : MeasurableSet {u : ℕ → ℝ | G (lch u)} := by
      simp only [G, setOf_forall]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        measurable_cyc p (l + 1) (hA l)
    have hG : ∀ (x x' : ℕ → ℝ) (m : ℕ), retTime x K = (m : ℕ∞) → (∀ i ≤ m, x i = x' i) →
        (G x ↔ G x') := by
      intro x x' m hm hag
      simp only [G]
      refine forall₂_congr fun l hl => ?_
      rw [cyc_agree hag (le_of_eq hm) p (j := l + 1) (by omega)]
    have hstep := regen_step hU h.indep h.identDistrib K G hGm hG hB
    set E := {ω | ∀ l < K + 1, cyc p (l + 1) (lch (useq U ω)) ∈ A l}
    set Z := {ω | retTime (lch (useq U ω)) K = ⊤}
    have hZ : P Z = 0 := retTime_ne_top_ae h K
    have hmemE : ∀ ω (m : ℕ), retTime (lch (useq U ω)) K = (m : ℕ∞) →
        (ω ∈ E ↔ G (lch (useq U ω)) ∧ sseq U m ω ∈ B) := by
      intro ω m hm
      have hz : lch (useq U ω) m = 0 := zero_of_retTime _ (lch_zero _) K m hm
      have hc := cyc_shift (lch_sseq U hz) hm p
      simp only [E, B, G, mem_setOf_eq, Nat.forall_lt_succ_right]
      rw [hc]
    have h1 : P E = P {ω | ∃ m : ℕ, retTime (lch (useq U ω)) K = (m : ℕ∞) ∧
        G (lch (useq U ω)) ∧ sseq U m ω ∈ B} := by
      apply le_antisymm
      · calc P E ≤ P ({ω | ∃ m : ℕ, retTime (lch (useq U ω)) K = (m : ℕ∞) ∧
              G (lch (useq U ω)) ∧ sseq U m ω ∈ B} ∪ Z) := by
              apply measure_mono
              intro ω hω
              by_cases hT : retTime (lch (useq U ω)) K = ⊤
              · exact Or.inr hT
              · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hT
                exact Or.inl ⟨m, hm.symm, (hmemE ω m hm.symm).mp hω⟩
          _ ≤ _ + P Z := measure_union_le _ _
          _ = _ := by rw [hZ, add_zero]
      · apply measure_mono
        rintro ω ⟨m, hm, hGω, hBω⟩
        exact (hmemE ω m hm).mpr ⟨hGω, hBω⟩
    have h2 : P {ω | retTime (lch (useq U ω)) K ≠ ⊤ ∧ G (lch (useq U ω))} =
        P {ω | G (lch (useq U ω))} := by
      apply le_antisymm (measure_mono fun ω hω => hω.2)
      calc P {ω | G (lch (useq U ω))}
          ≤ P ({ω | retTime (lch (useq U ω)) K ≠ ⊤ ∧ G (lch (useq U ω))} ∪ Z) := by
            apply measure_mono
            intro ω hω
            by_cases hT : retTime (lch (useq U ω)) K = ⊤
            · exact Or.inr hT
            · exact Or.inl ⟨hT, hω⟩
        _ ≤ _ + P Z := measure_union_le _ _
        _ = _ := by rw [hZ, add_zero]
    rw [h1, hstep, h2, Finset.prod_range_succ]
    congr 1

/-- The `j`-th cycle has the law of the first one. -/
lemma cyc_law {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) (j : ℕ)
    {A : Set (ℕ∞ × ℝ≥0∞)} (hA : MeasurableSet A) :
    P {ω | cyc p (j + 1) (lch (useq U ω)) ∈ A} = P {ω | cyc p 1 (lch (useq U ω)) ∈ A} := by
  haveI := h.isProbability
  have hc := cycles_prod h (fun l => if l = j then A else univ)
    (fun l => by split_ifs <;> simp [hA]) (j + 1)
  have hl : {ω | ∀ l < j + 1, cyc p (l + 1) (lch (useq U ω)) ∈
      (if l = j then A else univ)} = {ω | cyc p (j + 1) (lch (useq U ω)) ∈ A} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro hω; simpa using hω j (by omega)
    · intro hω l _
      split_ifs with hlj
      · rw [hlj]; exact hω
      · exact mem_univ _
  rw [hl] at hc
  rw [hc, Finset.prod_eq_single j]
  · simp
  · intro l _ hlj; simp [hlj]
  · intro hj; simp at hj

/-- **The cycles `(τ_j, W_j)` of the reflected walk are i.i.d.** -/
theorem cycles_iid_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    iIndepFun (fun (j : ℕ) (ω : Ω) =>
        (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1))) P ∧
      ∀ j : ℕ, IdentDistrib
        (fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1)))
        (fun ω => (retTime (chain U ω) 1 - retTime (chain U ω) 0, W (chain U ω) p 1)) P P := by
  haveI := h.isProbability
  have hU := h.measurable
  have hf : ∀ j : ℕ, (fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j,
      W (chain U ω) p (j + 1))) = fun ω => cyc p (j + 1) (lch (useq U ω)) := by
    intro j; funext ω; simp [cyc, chain_eq_lch_useq]
  have hf1 : (fun ω => (retTime (chain U ω) 1 - retTime (chain U ω) 0, W (chain U ω) p 1)) =
      fun ω => cyc p 1 (lch (useq U ω)) := by
    funext ω; simp [cyc, chain_eq_lch_useq]
  have hmeas : ∀ j, Measurable fun ω => cyc p j (lch (useq U ω)) := fun j =>
    (measurable_cyc p j).comp (measurable_useq hU)
  have hF : (fun (j : ℕ) (ω : Ω) => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j,
      W (chain U ω) p (j + 1))) = fun j ω => cyc p (j + 1) (lch (useq U ω)) := funext hf
  refine ⟨?_, fun j => ?_⟩
  · rw [hF, iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    set K := S.sup id + 1
    have hSK : ∀ i ∈ S, i < K := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hc := cycles_prod h (fun l => if l ∈ S then sets l else univ)
      (fun l => by split_ifs with hl <;> simp [hsets l, hl]) K
    have hl : (⋂ i ∈ S, (fun ω => cyc p (i + 1) (lch (useq U ω))) ⁻¹' sets i) =
        {ω | ∀ l < K, cyc p (l + 1) (lch (useq U ω)) ∈ (if l ∈ S then sets l else univ)} := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_setOf_eq]
      constructor
      · intro hω l _
        split_ifs with hlS
        · exact hω l hlS
        · exact mem_univ _
      · intro hω i hi
        have := hω i (hSK i hi)
        rwa [if_pos hi] at this
    rw [hl, hc]
    rw [← Finset.prod_subset (s₁ := S) (fun i hi => Finset.mem_range.mpr (hSK i hi))]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_pos hi]
      exact (cyc_law h i (hsets i hi)).symm
    · intro l _ hlS
      simp [hlS]
  · rw [hf j, hf1]
    refine ⟨(hmeas (j + 1)).aemeasurable, (hmeas 1).aemeasurable, ?_⟩
    ext A hA
    rw [Measure.map_apply (hmeas (j + 1)) hA, Measure.map_apply (hmeas 1) hA]
    exact cyc_law h j hA

end ReflectedRWLDP.SamplePath

end Sec_RegenE

section Sec_CycleMeans

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Before the first return the chain is positive. -/
lemma chain_pos_before_T1 (U : ℕ → Ω → ℝ) (ω : Ω) {j : ℕ} (hj : 1 ≤ j)
    (hlt : (j : ℕ∞) < retTime (chain U ω) 1) : 0 < chain U ω j := by
  refine lt_of_le_of_ne (chain_nonneg U ω j) fun h0 => ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hz : 1 ≤ zc (chain U ω) (j' + 1) := by
    rw [zc_succ, if_pos h0.symm]; omega
  have := (retTime_le_iff (chain U ω) 1 (j' + 1)).mpr hz
  exact absurd hlt (not_lt.mpr this)

lemma one_le_retTime_one (x : ℕ → ℝ) : 1 ≤ retTime x 1 := by
  by_contra hc
  push Not at hc
  have h0 : retTime x 1 ≤ ((0 : ℕ) : ℕ∞) := by
    have := Order.lt_one_iff.mp hc; rw [this]; simp
  have := (retTime_le_iff x 1 0).mp h0
  simp [zc_zero] at this

/-- On `{T₁ > m}` (`m ≥ 1`), the partial sum `S_m` is positive. -/
lemma sum_pos_of_lt_T1 (U : ℕ → Ω → ℝ) (ω : Ω) {m : ℕ} (hm : 1 ≤ m)
    (hlt : (m : ℕ∞) < retTime (chain U ω) 1) : 0 < ∑ i ∈ Finset.range m, U (0 + i) ω := by
  have hpos : ∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (0 + j) := fun j h1 h2 => by
    rw [zero_add]
    exact chain_pos_before_T1 U ω h1 (lt_of_le_of_lt (by exact_mod_cast h2) hlt)
  have hrun := chain_run U ω (a := 0) (by simp [chain, lindley]) m hpos
  rw [← hrun]; exact hpos m hm le_rfl

/-- For `1 ≤ i ≤ T₁`, `X_i = (S_i)^+`. -/
lemma chain_eq_max_sum (U : ℕ → Ω → ℝ) (ω : Ω) {i : ℕ} (hi : 1 ≤ i)
    (hle : (i : ℕ∞) ≤ retTime (chain U ω) 1) :
    chain U ω i = max (∑ k ∈ Finset.range i, U k ω) 0 := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hpos : ∀ j, 1 ≤ j → j ≤ i' → 0 < chain U ω (0 + j) := fun j h1 h2 => by
    rw [zero_add]
    refine chain_pos_before_T1 U ω h1 (lt_of_lt_of_le ?_ hle)
    exact_mod_cast (show j < i' + 1 by omega)
  have hrun := chain_run U ω (a := 0) (by simp [chain, lindley]) i' hpos
  rw [zero_add] at hrun
  rw [chain_succ, hrun, Finset.sum_range_succ]
  simp

/-- `x^p ≤ (p/θ)^p e^{θ x}` for `x ≥ 0`. -/
lemma rpow_le_exp {x p θ : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hθ : 0 < θ) :
    x ^ p ≤ (p / θ) ^ p * Real.exp (θ * x) := by
  have h1 : x ≤ p / θ * Real.exp (θ * x / p) := by
    have := Real.add_one_le_exp (θ * x / p)
    have h2 : θ * x / p ≤ Real.exp (θ * x / p) := by linarith
    calc x = p / θ * (θ * x / p) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc x ^ p ≤ (p / θ * Real.exp (θ * x / p)) ^ p := Real.rpow_le_rpow hx h1 hp.le
    _ = (p / θ) ^ p * Real.exp (θ * x) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; field_simp

lemma natCast_le_tsum_indicator (x : ℕ∞) :
    ENat.toENNReal x ≤ ∑' m : ℕ, if (m : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
  induction x using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, ENat.coe_lt_top, if_true]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n)]
    · simp only [Nat.cast_lt]
      rw [Finset.sum_ite_of_true (fun m hm => Finset.mem_range.mp hm)]
      simp
    · intro m hm
      simp only [Finset.mem_range, not_lt] at hm
      simp [Nat.cast_lt, not_lt.mpr hm]

theorem cycle_means_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    1 ≤ ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P ∧
      ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P < ⊤ ∧
      ∫⁻ ω, W (chain U ω) p 1 ∂P < ⊤ := by
  haveI := h.isProbability
  have hU := h.measurable
  have hmT : Measurable fun ω => retTime (chain U ω) 1 := by
    have : (fun ω => retTime (chain U ω) 1) = fun ω => retTime (lch (useq U ω)) 1 := by
      funext ω; rw [chain_eq_lch_useq]
    rw [this]; exact (measurable_retTime 1).comp (measurable_useq hU)
  refine ⟨?_, ?_, ?_⟩
  · calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
      _ ≤ _ := lintegral_mono fun ω => by
        have := ENat.toENNReal_le.mpr (one_le_retTime_one (chain U ω))
        simpa using this
  · obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
    have hm : ∀ m : ℕ, Measurable fun ω =>
        if (m : ℕ∞) < retTime (chain U ω) 1 then (1 : ℝ≥0∞) else 0 := fun m =>
      Measurable.ite (hmT (MeasurableSet.of_discrete (s := Ioi (m : ℕ∞)))) measurable_const
        measurable_const
    calc ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P
        ≤ ∫⁻ ω, ∑' m : ℕ, (if (m : ℕ∞) < retTime (chain U ω) 1 then (1 : ℝ≥0∞) else 0) ∂P :=
          lintegral_mono fun ω => natCast_le_tsum_indicator _
      _ = ∑' m : ℕ, P {ω | (m : ℕ∞) < retTime (chain U ω) 1} := by
          rw [lintegral_tsum fun m => (hm m).aemeasurable]
          congr 1; funext m
          have hs : MeasurableSet {ω | (m : ℕ∞) < retTime (chain U ω) 1} :=
            hmT (MeasurableSet.of_discrete (s := Ioi (m : ℕ∞)))
          rw [← lintegral_indicator_one hs]
          congr 1; funext ω
          simp [Set.indicator_apply]
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ρ ^ m) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · simp [prob_le_one]
          · calc P {ω | (m : ℕ∞) < retTime (chain U ω) 1}
                ≤ P {ω | 0 < ∑ i ∈ Finset.range m, U (0 + i) ω} :=
                  measure_mono fun ω hω => sum_pos_of_lt_T1 U ω hm1 hω
              _ ≤ _ := hρ 0 m
      _ = ENNReal.ofReal (∑' m : ℕ, ρ ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
            (summable_geometric_of_lt_one hρ0.le hρ1)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  · obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
    have hp := h.p_pos
    set C : ℝ := (p / θ) ^ p
    have hC : 0 ≤ C := by positivity
    set r : ℝ := mgf (U 0) P θ
    have hr0 : 0 < r := mgf_pos hint
    have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
      intro i
      have hcomp := (h.identDistrib i).comp (Real.measurable_exp.comp (measurable_const_mul θ))
      exact (hcomp.integrable_iff).mpr hint
    have hmgf : ∀ i, mgf (U i) P θ = r := fun i =>
      by rw [mgf_congr_identDistrib (h.identDistrib i)]
    set g : ℕ → Ω → ℝ := fun i ω => C * Real.exp (θ * ∑ k ∈ Finset.range i, U k ω)
    have hgm : ∀ i, Measurable (g i) := fun i =>
      (Real.measurable_exp.comp ((Finset.measurable_sum _ fun k _ => hU k).const_mul θ)).const_mul C
    have hgint : ∀ i, ∫⁻ ω, ENNReal.ofReal (g i ω) ∂P = ENNReal.ofReal (C * r ^ i) := by
      intro i
      have hI := h.indep.integrable_exp_mul_sum h.measurable (s := Finset.range i)
        (fun k _ => hintU k)
      have hsum : ∀ ω, (∑ k ∈ Finset.range i, U k) ω = ∑ k ∈ Finset.range i, U k ω := fun ω =>
        Finset.sum_apply _ _ _
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        simp only [g]
        rw [integral_const_mul]
        congr 1
        have := h.indep.mgf_sum h.measurable (t := θ) (Finset.range i)
        rw [show (∫ ω, Real.exp (θ * ∑ k ∈ Finset.range i, U k ω) ∂P) =
          mgf (∑ k ∈ Finset.range i, U k) P θ by simp only [mgf, hsum]]
        rw [this]
        simp only [hmgf, Finset.prod_const, Finset.card_range]
      · simp only [g]; simp only [hsum] at hI; exact hI.const_mul C
      · exact Eventually.of_forall fun ω => by positivity
    have hW : ∀ ω, W (chain U ω) p 1 ≤ ∑' i : ℕ, ENNReal.ofReal (g i ω) := by
      intro ω
      unfold W
      refine ENNReal.tsum_le_tsum fun i => ?_
      simp only [Set.indicator_apply, mem_setOf_eq]
      split_ifs with hi
      · obtain ⟨hi1, hi2⟩ := hi
        have hi1' : 1 ≤ i := by
          have : (0 : ℕ∞) < i := by simpa [retTime] using hi1
          have : (0 : ℕ) < i := by exact_mod_cast this
          omega
        apply ENNReal.ofReal_le_ofReal
        rw [chain_eq_max_sum U ω hi1' hi2]
        rcases le_total (∑ k ∈ Finset.range i, U k ω) 0 with hs | hs
        · rw [max_eq_right hs, Real.zero_rpow hp.ne']
          simp only [g]; positivity
        · rw [max_eq_left hs]
          exact rpow_le_exp hs hp hθ
      · exact bot_le
    calc ∫⁻ ω, W (chain U ω) p 1 ∂P ≤ ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (g i ω) ∂P :=
          lintegral_mono hW
      _ = ∑' i : ℕ, ENNReal.ofReal (C * r ^ i) := by
          rw [lintegral_tsum fun i => (hgm i).ennreal_ofReal.aemeasurable]
          exact tsum_congr hgint
      _ = ENNReal.ofReal (∑' i : ℕ, C * r ^ i) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
            ((summable_geometric_of_lt_one hr0.le hlt).mul_left C)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

end ReflectedRWLDP.SamplePath

end Sec_CycleMeans

open ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    1 ≤ ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P ∧
      ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P < ⊤ ∧
      ∫⁻ ω, W (chain U ω) p 1 ∂P < ⊤ :=
  cycle_means_proof h
