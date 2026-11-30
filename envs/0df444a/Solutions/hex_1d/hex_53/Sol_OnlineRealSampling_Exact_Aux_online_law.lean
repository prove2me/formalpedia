-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.online_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:47.022219+00:00
-- url     : https://prove2.me/submissions/7c346913-2079-4899-880a-41e7e8cb4036

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_fa.hex_b5.Thm_OnlineRealSampling_Exact_Aux_sample_kernel

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F11

lemma bind_val {α β : Type} (x : Charged α) (f : α → Charged β) : (x >>= f).val = (f x.val).val := rfl
lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
lemma bitLengthZ_val (A : ℤ) : (bitLengthZ A).val = bitLen A := rfl
lemma leZ_val (w : ℕ) (A B : ℤ) : (leZ w A B).val = decide (A ≤ B) := rfl
lemma shlZ_val (w : ℕ) (A : ℤ) (k : ℕ) : (shlZ w A k).val = A * 2 ^ k := rfl

lemma clr_one (w N : ℕ) (hN : 3 ≤ N) : (ceilLog2Ratio w (N : ℤ) 1).val = (Nat.clog 2 N : ℤ) := by
  have h1 : bitLen (1 : ℤ) = 1 := by decide
  have hA : bitLen (N : ℤ) = Nat.size N := by simp [bitLen]
  set a := Nat.size N with ha
  have hlt : N < 2 ^ a := Nat.lt_size_self N
  have ha2 : 2 ≤ a := by
    rw [ha]; exact (Nat.lt_size).2 (by omega)
  have hge : 2 ^ (a - 1) ≤ N := (Nat.lt_size).1 (by omega)
  have et : ((a : ℤ) - 1).toNat = a - 1 := by omega
  simp only [ceilLog2Ratio, bind_val, bitLengthZ_val, h1, hA]
  split
  swap
  · rename_i h0; exfalso; push_cast at h0; omega
  show (if decide ((N:ℤ) ≤ 1 * 2 ^ ((a:ℤ) - 1).toNat) = true then (a:ℤ) - 1 else (a:ℤ) - 1 + 1) = _
  rw [et]
  by_cases hc : N ≤ 2 ^ (a - 1)
  · have : decide ((N : ℤ) ≤ 1 * 2 ^ (a - 1)) = true := by
      simp only [one_mul, decide_eq_true_eq]; exact_mod_cast hc
    rw [this, if_pos rfl]
    have hcl : Nat.clog 2 N = a - 1 := by
      apply le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 hc)
      by_contra hh
      push Not at hh
      have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := N) (y := a - 2)).1 (by omega)
      have : 2 ^ (a - 2) < 2 ^ (a - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [hcl]; omega
  · have : decide ((N : ℤ) ≤ 1 * 2 ^ (a - 1)) = false := by
      simp only [one_mul, decide_eq_false_iff_not, not_le]; exact_mod_cast (not_le.1 hc)
    rw [this]
    simp only [Bool.false_eq_true, if_false]
    have hcl : Nat.clog 2 N = a := by
      apply le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 hlt.le)
      by_contra hh
      push Not at hh
      have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := N) (y := a - 1)).1 (by omega)
      exact hc this
    rw [hcl]; omega

lemma schedule_val (w : ℕ) (ε : ℝ) (p : PState) : (schedule w ε p).val =
    if ε * (p.t : ℝ) < 0.1 then (p.t + 1, Dval (p.t + 1)) else (p.t, p.Δ) := by
  unfold schedule
  split_ifs with h
  · have hc := clr_one w (p.t + 1 + 2) (by omega)
    show ((((p.t : ℤ) + 1).toNat, (5000 * ((p.t : ℤ) + 1) * (ceilLog2Ratio w ((p.t : ℤ) + 1 + 2) 1).val).toNat)) = _
    have : ((p.t : ℤ) + 1 + 2) = ((p.t + 1 + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, hc]
    simp only [Dval, Prod.mk.injEq]
    constructor
    · omega
    · have : (5000 * ((p.t : ℤ) + 1) * (Nat.clog 2 (p.t + 1 + 2) : ℤ)) =
          ((5000 * (p.t + 1) * Nat.clog 2 (p.t + 1 + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
  · rfl


lemma tSched_mono (ε : ℝ) : Monotone (tSched ε) :=
  monotone_nat_of_le_succ (fun n => by simp only [tSched]; split_ifs <;> omega)

lemma Dval_mono : Monotone Dval := fun a b h => by
  unfold Dval
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.clog_mono_right 2 (by omega))

lemma deltaSched_mono (ε : ℝ) : Monotone (deltaSched ε) := Dval_mono.comp (tSched_mono ε)

lemma one_le_deltaSched_one (ε : ℝ) : 1 ≤ deltaSched ε 1 := by
  have h1 : tSched ε 1 = 1 := by norm_num [tSched]
  unfold deltaSched; rw [h1]; unfold Dval
  have := Nat.clog_pos (b := 2) (n := 1 + 2) (by norm_num) (by norm_num)
  nlinarith

lemma sched_n (w : ℕ) (ε : ℝ) (n : ℕ) (p : PState) (ht : p.t = tSched ε n)
    (hΔ : p.Δ = deltaSched ε n) :
    (schedule w ε p).val = (tSched ε (n + 1), deltaSched ε (n + 1)) := by
  rw [schedule_val, ht, hΔ]
  simp only [tSched, deltaSched]
  split_ifs <;> rfl

/-- The record produced by an iteration from a halted Sample call. -/
noncomputable def recOf (w : ℕ) (ε : ℝ) (p : PState) (out : SampleOut) : IterRecord :=
  let pre := schedule w ε p
  let after : PState := ⟨pre.val.1, pre.val.2, out.Z', out.M'⟩
  { X := out.X, sample := out, after := after,
    usage :=
      { bits := out.usage.bits
        time := out.usage.time + pre.led.time + 1
        calls := out.usage.calls
        ops := out.usage.ops + pre.led.ops
        maxBits := max out.usage.maxBits pre.led.maxBits
        space := out.usage.space + bitLen after.t + bitLen after.Δ + pre.led.maxBits } }

lemma iteration_eq (w : ℕ) (ε : ℝ) (O : OracleAccess) (p : PState) (ω : ℕ → Bool) :
    iteration w ε O p ω = (sampleRun w O p.Z p.M (schedule w ε p).val.2 ω).map (recOf w ε p) := by
  unfold iteration
  dsimp only
  split <;> rename_i h <;> rw [h] <;> rfl


section MeasRun
variable {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ)

def readLen : Action σ → ℕ
  | .coin _ => 1
  | .coins m _ => m
  | _ => 0

lemma advance_congr (c : Config σ) (ω ω' : ℕ → Bool)
    (h : ∀ j, j < c.pos + readLen (A.step c.st) → ω j = ω' j) :
    A.advance O w ω c = A.advance O w ω' c := by
  unfold Machine.advance
  generalize hs : A.step c.st = a at h ⊢
  cases a with
  | halt => rfl
  | compute nx => rfl
  | coin nx =>
      simp only [readLen] at h
      rw [h c.pos (by omega)]
  | coins m nx =>
      simp only [readLen] at h
      have : bitsValue ω c.pos m = bitsValue ω' c.pos m := by
        unfold bitsValue
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [h (c.pos + j) (by simp at hj; omega)]
      dsimp only
      rw [this]
  | query x k nx => rfl

def extB (B : ℕ) (u : Fin B → Bool) : ℕ → Bool := fun j => if h : j < B then u ⟨j, h⟩ else false
def resB (B : ℕ) (ω : ℕ → Bool) : Fin B → Bool := fun i => ω i

lemma extB_resB (B : ℕ) (ω : ℕ → Bool) : ∀ j, j < B → ω j = extB B (resB B ω) j := by
  intro j hj; simp [extB, resB, hj]

lemma measurable_resB (B : ℕ) : Measurable (resB B) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply _)

lemma iter_local (s : σ) (N : ℕ) : ∃ B, ∀ ω ω' : ℕ → Bool, (∀ j, j < B → ω j = ω' j) →
    ∀ k ≤ N, A.iter O w ω s k = A.iter O w ω' s k := by
  induction N with
  | zero => exact ⟨0, fun ω ω' _ k hk => by obtain rfl : k = 0 := (by omega); rfl⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    let g : (Fin B → Bool) → Config σ := fun u => A.iter O w (extB B u) s N
    let need : Config σ → ℕ := fun c => c.pos + readLen (A.step c.st)
    refine ⟨max B (Finset.univ.sup (fun u => need (g u))), fun ω ω' h k hk => ?_⟩
    have hBB : ∀ j, j < B → ω j = ω' j := fun j hj => h j (lt_of_lt_of_le hj (le_max_left _ _))
    rcases Nat.lt_or_ge k (N+1) with hk' | hk'
    · exact hB ω ω' hBB k (by omega)
    · obtain rfl : k = N + 1 := by omega
      have e1 := hB ω ω' hBB N le_rfl
      have hg : A.iter O w ω s N = g (resB B ω) :=
        hB ω (extB B (resB B ω)) (extB_resB B ω) N le_rfl
      show (A.advance O w ω)^[N+1] (Config.init A s) = (A.advance O w ω')^[N+1] (Config.init A s)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change A.advance O w ω (A.iter O w ω s N) = A.advance O w ω' (A.iter O w ω' s N)
      rw [← e1]
      apply advance_congr
      intro j hj
      apply h
      rw [hg] at hj
      exact lt_of_lt_of_le hj (le_trans (Finset.le_sup (f := fun u => need (g u))
        (Finset.mem_univ _)) (le_max_right _ _))

lemma run_meas (s : σ) (τ : (ℕ → Bool) → (ℕ → Bool)) (hτ : Measurable τ)
    (H : Config σ → (ℕ → Bool) → ℝ≥0∞) (hH : ∀ c, Measurable (H c)) :
    Measurable (fun ω => (A.run O w (τ ω) s).elim 0 (fun c => H c ω)) := by
  classical
  let T : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun N ω =>
    if A.HaltsBy O w (τ ω) s N ∧ ∀ k < N, ¬ A.HaltsBy O w (τ ω) s k then
      H (A.iter O w (τ ω) s N) ω else 0
  have heq : (fun ω => (A.run O w (τ ω) s).elim 0 (fun c => H c ω)) =
      fun ω => ∑' N, T N ω := by
    funext ω
    unfold Machine.run
    by_cases hh : A.Halts O w (τ ω) s
    · rw [dif_pos hh]
      simp only [Option.elim]
      rw [tsum_eq_single (Nat.find hh)]
      · simp only [T]; rw [if_pos ⟨Nat.find_spec hh, fun k hk => Nat.find_min hh hk⟩]
      · intro N hN; simp only [T]; rw [if_neg]; rintro ⟨h1, h2⟩
        rcases lt_trichotomy N (Nat.find hh) with h | h | h
        · exact Nat.find_min hh h h1
        · exact hN h
        · exact h2 _ h (Nat.find_spec hh)
    · rw [dif_neg hh]
      simp only [Option.elim]
      symm; apply ENNReal.tsum_eq_zero.2; intro N; simp only [T]; rw [if_neg]
      rintro ⟨h1, -⟩; exact hh ⟨N, h1⟩
  rw [heq]
  refine Measurable.ennreal_tsum (fun N => ?_)
  obtain ⟨B, hB⟩ := iter_local A O w s N
  let Φ : (Fin B → Bool) → (ℕ → Bool) → ℝ≥0∞ := fun u ω =>
    if A.HaltsBy O w (extB B u) s N ∧ ∀ k < N, ¬ A.HaltsBy O w (extB B u) s k then
      H (A.iter O w (extB B u) s N) ω else 0
  have hT : T N = fun ω => ∑ u : Fin B → Bool, ({ω | resB B (τ ω) = u}.indicator (Φ u)) ω := by
    funext ω
    rw [Finset.sum_eq_single (resB B (τ ω))]
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | resB B (τ ω') = resB B (τ ω)} from rfl)]
      have hk : ∀ k ≤ N, A.iter O w (extB B (resB B (τ ω))) s k = A.iter O w (τ ω) s k :=
        fun k hk => (hB _ _ (extB_resB B (τ ω)) k hk).symm
      have hcond : (A.HaltsBy O w (extB B (resB B (τ ω))) s N ∧
          ∀ k < N, ¬ A.HaltsBy O w (extB B (resB B (τ ω))) s k) ↔
          (A.HaltsBy O w (τ ω) s N ∧ ∀ k < N, ¬ A.HaltsBy O w (τ ω) s k) := by
        simp only [Machine.HaltsBy]
        rw [hk N le_rfl]
        exact and_congr_right (fun _ => forall₂_congr (fun k hk' => by rw [hk k hk'.le]))
      simp only [T, Φ]
      by_cases hc : A.HaltsBy O w (τ ω) s N ∧ ∀ k < N, ¬ A.HaltsBy O w (τ ω) s k
      · rw [if_pos hc, if_pos (hcond.2 hc), hk N le_rfl]
      · rw [if_neg hc, if_neg (fun h => hc (hcond.1 h))]
    · intro u _ hu
      rw [Set.indicator_of_notMem]
      exact fun h => hu h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hT]
  refine Finset.measurable_sum _ (fun u _ => ?_)
  refine Measurable.indicator ?_ ((measurable_resB B).comp hτ (measurableSet_singleton u))
  simp only [Φ]
  split_ifs
  · exact hH _
  · exact measurable_const

end MeasRun

lemma measurable_shift (k : ℕ) : Measurable (fun ω : ℕ → Bool => fun j => ω (k + j)) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply _)

lemma sample_meas (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (τ : (ℕ → Bool) → (ℕ → Bool))
    (hτ : Measurable τ) (H : SampleOut → (ℕ → Bool) → ℝ≥0∞) (hH : ∀ o, Measurable (H o)) :
    Measurable (fun ω => (sampleRun w O Z M Δ (τ ω)).elim 0 (fun out => H out ω)) := by
  let mk : Config ISState → Config RecState → SampleOut := fun c1 c2 =>
    { X := c1.st.lo, Z' := c2.st.Z', M' := c2.st.M', T := c1.pos + c2.pos, r := c1.st.r,
      tFinal := c1.st.t, sv := c2.st.sv, Um := c2.st.Um, Up := c2.st.Up, V := c2.st.V,
      usage := c1.usage.seq c2.usage }
  have key : ∀ c1 : Config ISState, Measurable (fun ω =>
      ((recycle w).run O w (fun j => τ ω (c1.pos + j))
        (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs)).elim 0 (fun c2 => H (mk c1 c2) ω)) :=
    fun c1 => run_meas (recycle w) O w (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs)
      (fun ω j => τ ω (c1.pos + j))
      (by exact (measurable_shift c1.pos).comp hτ) (fun c2 => H (mk c1 c2)) (fun c2 => hH _)
  have := run_meas (intervalSample w) O w (ISState.init Z M) τ hτ _ key
  convert this using 1
  funext ω
  unfold sampleRun
  rcases (intervalSample w).run O w (τ ω) (ISState.init Z M) with _ | c1
  · rfl
  · simp only [Option.elim]
    rcases (recycle w).run O w (fun j => τ ω (c1.pos + j))
        (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
    · rfl
    · rfl



instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  rw [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

lemma lintegral_stepMeasure (m : ℕ) (F : ℕ × (ℕ → Bool) → ℝ≥0∞)
    (hF : ∀ z, Measurable (fun ω => F (z, ω))) :
    ∫⁻ p, F p ∂(stepMeasure m) = (m : ℝ≥0∞)⁻¹ * ∑ z ∈ Finset.range m, ∫⁻ ω, F (z, ω) ∂coinMeasure := by
  have hFm : Measurable F := measurable_from_prod_countable_right hF
  rw [stepMeasure, lintegral_prod _ hFm.aemeasurable, uniformNat, lintegral_smul_measure,
    lintegral_finset_sum_measure]
  simp only [lintegral_dirac, smul_eq_mul]

lemma lintegral_one_stepMeasure (m : ℕ) (hm : 1 ≤ m) : ∫⁻ _, (1 : ℝ≥0∞) ∂(stepMeasure m) = 1 := by
  rw [lintegral_stepMeasure m (fun _ => 1) (fun _ => measurable_const)]
  simp only [lintegral_const, measure_univ, mul_one, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show m ≠ 0 by omega)) (ENNReal.natCast_ne_top m)

lemma pmf_tsum (F : ℕ → ℝ) (hF : IsCDF F) : ∑' x, ENNReal.ofReal (pmf F x) = 1 := by
  have hnn : ∀ x, 0 ≤ pmf F x := by
    intro x; unfold pmf cdfPrev
    split_ifs with h
    · subst h; simpa using hF.nonneg_zero
    · exact sub_nonneg.2 (hF.mono (by omega))
  have hsum : ∀ N, ∑ x ∈ Finset.range N, pmf F x = cdfPrev F N := by
    intro N; induction N with
    | zero => simp [cdfPrev]
    | succ N ih => rw [Finset.sum_range_succ, ih]; simp [pmf, cdfPrev]
  have hts : HasSum (pmf F) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    simp_rw [hsum]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa [cdfPrev] using hF.tendsto_one
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hts.summable, hts.tsum_eq, ENNReal.ofReal_one]

lemma sampleRun_bits {w : ℕ} {O : OracleAccess} {Z M Δ : ℕ} {ω : ℕ → Bool} {out : SampleOut}
    (h : sampleRun w O Z M Δ ω = some out) : out.usage.bits = out.T := by
  unfold sampleRun at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · cases h; rfl

lemma iter_meas (w : ℕ) (ε : ℝ) (O : OracleAccess) (p : PState) (τ : (ℕ → Bool) → (ℕ → Bool))
    (hτ : Measurable τ) (H : IterRecord → (ℕ → Bool) → ℝ≥0∞) (hH : ∀ r, Measurable (H r)) :
    Measurable (fun ω => (iteration w ε O p (τ ω)).elim 0 (fun r => H r ω)) := by
  have := sample_meas w O p.Z p.M (schedule w ε p).val.2 τ hτ (fun out => H (recOf w ε p out))
    (fun out => hH _)
  convert this using 1
  funext ω
  rw [iteration_eq]
  cases sampleRun w O p.Z p.M (schedule w ε p).val.2 (τ ω) <;> rfl

lemma online_meas (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (n : ℕ)
    (H : OnlineState → (ℕ → Bool) → ℝ≥0∞) (hH : ∀ st, Measurable (H st)) :
    Measurable (fun ω => (onlineRun w ε orc ω n).elim 0 (fun st => H st ω)) := by
  induction n generalizing H with
  | zero => simp only [onlineRun, Option.elim]; exact hH _
  | succ n ih =>
    have := ih (fun st ω => (iteration w ε (orc (st.recs.map (·.X))) st.ps
        (fun j => ω (st.pos + j))).elim 0
          (fun rec => H ⟨rec.after, st.pos + rec.usage.bits, st.recs ++ [rec]⟩ ω))
      (fun st => iter_meas w ε _ _ (fun ω j => ω (st.pos + j)) (measurable_shift _) _
        (fun rec => hH _))
    convert this using 1
    funext ω
    simp only [onlineRun]
    rcases onlineRun w ε orc ω n with _ | st
    · rfl
    · simp only [Option.elim]
      rcases iteration w ε (orc (st.recs.map (·.X))) st.ps (fun j => ω (st.pos + j)) with _ | rec
      · rfl
      · rfl

/-- The integrand of the online law. -/
noncomputable def Ig (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (n : ℕ)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (ω : ℕ → Bool) : ℝ≥0∞ :=
  match onlineRun w ε orc ω n with
  | none => 0
  | some st => G (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j))

lemma Ig_eq_elim (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (n : ℕ)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (ω : ℕ → Bool) :
    Ig w ε orc n G ω = (onlineRun w ε orc ω n).elim 0
      (fun st => G (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j))) := by
  unfold Ig; cases onlineRun w ε orc ω n <;> rfl

lemma Ig_meas (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (n : ℕ)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (hG : ∀ xs ps, Measurable (G xs ps)) :
    Measurable (Ig w ε orc n G) := by
  have := online_meas w ε orc n (fun st ω => G (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j)))
    (fun st => (hG _ _).comp (measurable_shift _))
  convert this using 1
  funext ω; exact Ig_eq_elim w ε orc n G ω

/-- The composed test function: one more iteration, then `G`. -/
noncomputable def Gp (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (xs : List ℕ) (ps : PState) (ω : ℕ → Bool) : ℝ≥0∞ :=
  (iteration w ε (orc xs) ps ω).elim 0
    (fun rec => G (xs ++ [rec.X]) rec.after (fun j => ω (rec.usage.bits + j)))

lemma Gp_meas (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (hG : ∀ xs ps, Measurable (G xs ps))
    (xs : List ℕ) (ps : PState) : Measurable (Gp w ε orc G xs ps) :=
  iter_meas w ε (orc xs) ps (fun ω => ω) measurable_id _ (fun rec => (hG _ _).comp (measurable_shift _))

lemma Ig_succ (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (n : ℕ)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (ω : ℕ → Bool) :
    Ig w ε orc (n + 1) G ω = Ig w ε orc n (Gp w ε orc G) ω := by
  rw [Ig_eq_elim, Ig_eq_elim]
  simp only [onlineRun]
  rcases onlineRun w ε orc ω n with _ | st
  · rfl
  · simp only [Option.elim, Gp]
    rcases iteration w ε (orc (st.recs.map (·.X))) st.ps (fun j => ω (st.pos + j)) with _ | rec
    · rfl
    · simp only [List.map_append, List.map_cons, List.map_nil, add_assoc]

lemma Gp_eval (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (xs : List ℕ) (n z m : ℕ) (ω : ℕ → Bool) :
    Gp w ε (fun h => (orc h).toOracleAccess) G xs ⟨tSched ε n, deltaSched ε n, z, m⟩ ω =
      match sampleOn w (orc xs).toOracleAccess m (deltaSched ε (n + 1)) (z, ω) with
      | none => 0
      | some out => G (xs ++ [out.X]) ⟨tSched ε (n + 1), deltaSched ε (n + 1), out.Z', out.M'⟩
          (fun j => ω (out.T + j)) := by
  have hs := sched_n w ε n ⟨tSched ε n, deltaSched ε n, z, m⟩ rfl rfl
  simp only [Gp]
  rw [iteration_eq]
  simp only [hs, sampleOn]
  rcases h : sampleRun w (orc xs).toOracleAccess z m (deltaSched ε (n + 1)) ω with _ | out
  · rfl
  · simp only [Option.map_some, Option.elim, recOf, hs, sampleRun_bits h]

lemma Gp_eval' (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle)
    (G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞) (xs : List ℕ) (n z m : ℕ) (ω : ℕ → Bool) :
    Gp w ε (fun h => (orc h).toOracleAccess) G xs ⟨tSched ε n, deltaSched ε n, z, m⟩ ω =
      (sampleOn w (orc xs).toOracleAccess m (deltaSched ε (n + 1)) (z, ω)).elim 0
        (fun out => G (xs ++ [out.X]) ⟨tSched ε (n + 1), deltaSched ε (n + 1), out.Z', out.M'⟩
          (fun j => ω (out.T + j))) := by
  rw [Gp_eval]
  cases sampleOn w (orc xs).toOracleAccess m (deltaSched ε (n + 1)) (z, ω) <;> rfl

def LawP (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (n : ℕ) : Prop :=
  ∃ c : List ℕ → ℕ → ℝ≥0∞,
      coinMeasure {ω | onlineRun w ε (fun h => (orc h).toOracleAccess) ω n = none} = 0 ∧
      (∀ xs m, c xs m ≠ 0 → xs.length = n ∧ 1 ≤ m ∧ m ≤ deltaSched ε (n + 1)) ∧
      (∀ xs : List ℕ, xs.length = n → ∑' m, c xs m =
          ∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (orc (xs.take i)).F (xs.getD i 0))) ∧
      (∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
        ∫⁻ ω, Ig w ε (fun h => (orc h).toOracleAccess) n G ω ∂coinMeasure =
          ∑' xs, ∑' m, c xs m * ∫⁻ p, G xs ⟨tSched ε n, deltaSched ε n, p.1, m⟩ p.2 ∂(stepMeasure m))

lemma law_zero (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) : LawP w ε orc 0 := by
  classical
  refine ⟨fun xs m => if xs = [] ∧ m = 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · simp [onlineRun]
  · intro xs m h
    dsimp only at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact ⟨rfl, le_rfl, one_le_deltaSched_one ε⟩
    · exact absurd rfl h
  · intro xs hxs
    rw [List.length_eq_zero_iff.1 hxs]
    simp
  · intro G hG
    have e1 : ∀ ω, Ig w ε (fun h => (orc h).toOracleAccess) 0 G ω = G [] ⟨0, 0, 0, 1⟩ ω := by
      intro ω; simp only [Ig, onlineRun, zero_add]; rfl
    have hd0 : deltaSched ε 0 = 0 := by simp [deltaSched, Dval, tSched]
    have ht0 : tSched ε 0 = 0 := rfl
    have hrw : ∀ (xs : List ℕ) (m : ℕ), (if xs = [] ∧ m = 1 then (1 : ℝ≥0∞) else 0) *
        ∫⁻ p, G xs ⟨tSched ε 0, deltaSched ε 0, p.1, m⟩ p.2 ∂(stepMeasure m) =
        if xs = [] then (if m = 1 then ∫⁻ p, G [] ⟨0, 0, p.1, 1⟩ p.2 ∂(stepMeasure 1) else 0)
          else 0 := by
      intro xs m
      by_cases hx : xs = [] <;> by_cases hm : m = 1 <;> simp [hx, hm, hd0, ht0]
    simp_rw [e1]
    rw [tsum_congr (fun xs => tsum_congr (fun m => hrw xs m))]
    rw [tsum_eq_single [] (fun xs hx => by simp [hx]), tsum_eq_single 1 (fun m hm => by simp [hm])]
    simp only [if_true]
    rw [lintegral_stepMeasure 1 (fun p => G [] ⟨0, 0, p.1, 1⟩ p.2) (fun z => hG [] ⟨0, 0, z, 1⟩)]
    simp

lemma law_succ (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid) (n : ℕ)
    (ih : LawP w ε orc n) : LawP w ε orc (n + 1) := by
  classical
  obtain ⟨c, hA, hB, hC, hD⟩ := ih
  let K : List ℕ → ℕ → ℕ → ℕ → ℝ≥0∞ := fun xs m =>
    if h : 1 ≤ m ∧ m ≤ deltaSched ε (n + 1) then
      Classical.choose (OnlineRealSampling.Exact.Aux.sample_kernel w (orc xs) (hv xs) m
        (deltaSched ε (n + 1)) h.1 h.2)
    else fun _ _ => 0
  have hK : ∀ xs m, 1 ≤ m → m ≤ deltaSched ε (n + 1) →
      (∀ x m', K xs m x m' ≠ 0 → 1 ≤ m' ∧ m' ≤ deltaSched ε (n + 1)) ∧
      (∀ x, ∑' m', K xs m x m' = ENNReal.ofReal (pmf (orc xs).F x)) ∧
      ∀ G : ℕ → ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞, (∀ x m' z', Measurable (G x m' z')) →
        ∫⁻ p, (sampleOn w (orc xs).toOracleAccess m (deltaSched ε (n + 1)) p).elim 0
            (fun out => G out.X out.M' out.Z' (fun j => p.2 (out.T + j))) ∂(stepMeasure m) =
          ∑' x, ∑' m', K xs m x m' * ∫⁻ p, G x m' p.1 p.2 ∂(stepMeasure m') := by
    intro xs m h1 h2
    have := Classical.choose_spec (OnlineRealSampling.Exact.Aux.sample_kernel w (orc xs) (hv xs) m
        (deltaSched ε (n + 1)) h1 h2)
    have hKe : K xs m = Classical.choose (OnlineRealSampling.Exact.Aux.sample_kernel w (orc xs)
        (hv xs) m (deltaSched ε (n + 1)) h1 h2) := by
      simp only [K, dif_pos (And.intro h1 h2)]
    rw [hKe]
    refine ⟨this.1, this.2.1, fun G hG => ?_⟩
    rw [← this.2.2 G hG]
    congr 1
    funext p
    cases sampleOn w (orc xs).toOracleAccess m (deltaSched ε (n + 1)) p <;> rfl
  have hstep : ∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
      ∫⁻ ω, Ig w ε (fun h => (orc h).toOracleAccess) (n + 1) G ω ∂coinMeasure =
        ∑' xs, ∑' m, c xs m * ∑' x, ∑' m', K xs m x m' *
          ∫⁻ p, G (xs ++ [x]) ⟨tSched ε (n + 1), deltaSched ε (n + 1), p.1, m'⟩ p.2
            ∂(stepMeasure m') := by
    intro G hG
    simp_rw [Ig_succ]
    rw [hD (Gp w ε (fun h => (orc h).toOracleAccess) G) (Gp_meas w ε _ G hG)]
    refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
    by_cases hc : c xs m = 0
    · simp [hc]
    obtain ⟨-, h1, h2⟩ := hB xs m hc
    congr 1
    have e : (fun p : ℕ × (ℕ → Bool) =>
        Gp w ε (fun h => (orc h).toOracleAccess) G xs ⟨tSched ε n, deltaSched ε n, p.1, m⟩ p.2) =
        fun p => (sampleOn w (orc xs).toOracleAccess m (deltaSched ε (n + 1)) p).elim 0
          (fun out => G (xs ++ [out.X]) ⟨tSched ε (n + 1), deltaSched ε (n + 1), out.Z', out.M'⟩
            (fun j => p.2 (out.T + j))) := by
      funext p; exact Gp_eval' w ε orc G xs n p.1 m p.2
    rw [e]
    exact (hK xs m h1 h2).2.2
      (fun x m' z' ω => G (xs ++ [x]) ⟨tSched ε (n + 1), deltaSched ε (n + 1), z', m'⟩ ω)
      (fun _ _ _ => hG _ _)
  let S : List ℕ → ℕ → ℕ → ℝ≥0∞ := fun xs x m' => ∑' m, c xs m * K xs m x m'
  let c' : List ℕ → ℕ → ℝ≥0∞ := fun ys m' =>
    ∑' xs, ∑' x, if ys = xs ++ [x] then S xs x m' else 0
  have hcollapse : ∀ (xs0 : List ℕ) (x0 : ℕ) (f : List ℕ → ℕ → ℝ≥0∞),
      ∑' xs, ∑' x, (if xs0 ++ [x0] = xs ++ [x] then f xs x else 0) = f xs0 x0 := by
    intro xs0 x0 f
    have key : ∀ xs x, (xs0 ++ [x0] = xs ++ [x]) ↔ (x = x0 ∧ xs = xs0) := by
      intro xs x; constructor
      · intro h
        obtain ⟨h1, h2⟩ := List.append_inj' h rfl
        simp at h2
        exact ⟨h2.symm, h1.symm⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [key, ite_and]
    simp
  -- total mass at level n
  have tot : ∑' xs, ∑' m, c xs m = 1 := by
    have h1 : ∫⁻ ω, Ig w ε (fun h => (orc h).toOracleAccess) n (fun _ _ _ => 1) ω ∂coinMeasure = 1 := by
      have hae : ∀ᵐ ω ∂coinMeasure, Ig w ε (fun h => (orc h).toOracleAccess) n (fun _ _ _ => 1) ω = 1 := by
        rw [ae_iff]
        refine measure_mono_null (fun ω hω => ?_) hA
        simp only [Set.mem_setOf_eq] at hω ⊢
        revert hω; unfold Ig
        cases onlineRun w ε (fun h => (orc h).toOracleAccess) ω n <;> simp
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    rw [hD _ (fun _ _ => measurable_const)] at h1
    rw [← h1]
    refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
    by_cases hc : c xs m = 0
    · simp [hc]
    · rw [lintegral_one_stepMeasure m (hB xs m hc).2.1, mul_one]
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · -- (A)
    have hfm := Ig_meas w ε (fun h => (orc h).toOracleAccess) (n + 1) (fun _ _ _ => 1)
      (fun _ _ => measurable_const)
    have hset : {ω | onlineRun w ε (fun h => (orc h).toOracleAccess) ω (n + 1) = none} =
        (Ig w ε (fun h => (orc h).toOracleAccess) (n + 1) (fun _ _ _ => 1)) ⁻¹' {0} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, Ig]
      cases onlineRun w ε (fun h => (orc h).toOracleAccess) ω (n + 1) <;> simp
    have hms : MeasurableSet {ω | onlineRun w ε (fun h => (orc h).toOracleAccess) ω (n + 1) = none} := by
      rw [hset]; exact hfm (measurableSet_singleton 0)
    have hint : ∫⁻ ω, Ig w ε (fun h => (orc h).toOracleAccess) (n + 1) (fun _ _ _ => 1) ω
        ∂coinMeasure = 1 := by
      refine (hstep _ (fun _ _ => measurable_const)).trans (Eq.trans ?_ tot)
      refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
      by_cases hc : c xs m = 0
      · simp [hc]
      obtain ⟨-, h1, h2⟩ := hB xs m hc
      obtain ⟨hK1, hK2, -⟩ := hK xs m h1 h2
      have inner : ∑' x, ∑' m', K xs m x m' * ∫⁻ _, (1 : ℝ≥0∞) ∂(stepMeasure m') = 1 := by
        calc _ = ∑' x, ∑' m', K xs m x m' := by
              refine tsum_congr (fun x => tsum_congr (fun m' => ?_))
              by_cases hk : K xs m x m' = 0
              · simp [hk]
              · rw [lintegral_one_stepMeasure m' (hK1 x m' hk).1, mul_one]
          _ = ∑' x, ENNReal.ofReal (pmf (orc xs).F x) := tsum_congr (fun x => hK2 x)
          _ = 1 := pmf_tsum _ (hv xs).cdf
      rw [inner, mul_one]
    have hle : ∀ ω, Ig w ε (fun h => (orc h).toOracleAccess) (n + 1) (fun _ _ _ => 1) ω ≤ 1 := by
      intro ω; unfold Ig
      cases onlineRun w ε (fun h => (orc h).toOracleAccess) ω (n + 1) <;> simp
    have hsub := lintegral_sub (μ := coinMeasure) (f := fun _ => (1 : ℝ≥0∞)) hfm
      (by rw [hint]; exact ENNReal.one_ne_top) (Filter.Eventually.of_forall hle)
    simp only [lintegral_const, measure_univ, mul_one, hint, tsub_self] at hsub
    rw [← lintegral_indicator_one hms, ← hsub]
    refine lintegral_congr (fun ω => ?_)
    simp only [Set.indicator, Set.mem_setOf_eq, Ig, Pi.one_apply]
    cases onlineRun w ε (fun h => (orc h).toOracleAccess) ω (n + 1) <;> simp
  · -- (B)
    intro ys m' hne
    obtain ⟨xs, hxs⟩ : ∃ xs, (∑' x, if ys = xs ++ [x] then S xs x m' else 0) ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hne (ENNReal.tsum_eq_zero.2 hcon)
    obtain ⟨x, hx⟩ : ∃ x, (if ys = xs ++ [x] then S xs x m' else 0) ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hxs (ENNReal.tsum_eq_zero.2 hcon)
    split_ifs at hx with hys
    · obtain ⟨m, hm⟩ : ∃ m, c xs m * K xs m x m' ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hx (ENNReal.tsum_eq_zero.2 hcon)
      obtain ⟨hc, hk⟩ := mul_ne_zero_iff.1 hm
      obtain ⟨hlen, h1, h2⟩ := hB xs m hc
      obtain ⟨h1', h2'⟩ := (hK xs m h1 h2).1 x m' hk
      exact ⟨by simp [hys, hlen], h1', le_trans h2' (deltaSched_mono ε (by omega))⟩
    · exact absurd rfl hx
  · -- (C)
    intro ys hys
    rcases List.eq_nil_or_concat ys with h0 | ⟨xs0, x0, rfl⟩
    · subst h0; simp at hys
    simp only [List.concat_eq_append] at hys ⊢
    have hlen : xs0.length = n := by simpa using hys
    calc ∑' m', c' (xs0 ++ [x0]) m' = ∑' m', S xs0 x0 m' :=
          tsum_congr (fun m' => hcollapse xs0 x0 (fun xs x => S xs x m'))
      _ = ∑' m, c xs0 m * ∑' m', K xs0 m x0 m' := by
          simp only [S]; rw [ENNReal.tsum_comm]
          exact tsum_congr (fun m => ENNReal.tsum_mul_left)
      _ = ∑' m, c xs0 m * ENNReal.ofReal (pmf (orc xs0).F x0) := by
          refine tsum_congr (fun m => ?_)
          by_cases hc : c xs0 m = 0
          · simp [hc]
          · obtain ⟨-, h1, h2⟩ := hB xs0 m hc; rw [(hK xs0 m h1 h2).2.1 x0]
      _ = (∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (orc (xs0.take i)).F (xs0.getD i 0))) *
            ENNReal.ofReal (pmf (orc xs0).F x0) := by
          rw [ENNReal.tsum_mul_right, hC xs0 hlen]
      _ = _ := by
          rw [Finset.prod_range_succ]
          congr 1
          · refine Finset.prod_congr rfl (fun i hi => ?_)
            have hi' : i < xs0.length := by simp at hi; omega
            rw [List.take_append_of_le_length hi'.le, List.getD_append _ _ _ _ hi']
          · rw [← hlen, List.take_left' rfl, List.getD_append_right _ _ _ _ le_rfl]
            simp
  · -- (D)
    intro G hG
    rw [hstep G hG]
    let J : List ℕ → ℕ → ℝ≥0∞ := fun ys m' =>
      ∫⁻ p, G ys ⟨tSched ε (n + 1), deltaSched ε (n + 1), p.1, m'⟩ p.2 ∂(stepMeasure m')
    show ∑' xs, ∑' m, c xs m * ∑' x, ∑' m', K xs m x m' * J (xs ++ [x]) m' =
      ∑' ys, ∑' m', c' ys m' * J ys m'
    calc ∑' xs, ∑' m, c xs m * ∑' x, ∑' m', K xs m x m' * J (xs ++ [x]) m'
        = ∑' xs, ∑' x, ∑' m', S xs x m' * J (xs ++ [x]) m' := by
          refine tsum_congr (fun xs => ?_)
          calc ∑' m, c xs m * ∑' x, ∑' m', K xs m x m' * J (xs ++ [x]) m'
              = ∑' m, ∑' x, ∑' m', c xs m * (K xs m x m' * J (xs ++ [x]) m') := by
                refine tsum_congr (fun m => ?_)
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr (fun x => ?_)
                rw [← ENNReal.tsum_mul_left]
            _ = ∑' x, ∑' m, ∑' m', c xs m * (K xs m x m' * J (xs ++ [x]) m') := ENNReal.tsum_comm
            _ = ∑' x, ∑' m', ∑' m, c xs m * (K xs m x m' * J (xs ++ [x]) m') :=
                tsum_congr (fun x => ENNReal.tsum_comm)
            _ = _ := by
                refine tsum_congr (fun x => tsum_congr (fun m' => ?_))
                simp only [S]
                rw [← ENNReal.tsum_mul_right]
                refine tsum_congr (fun m => ?_)
                ring
      _ = ∑' xs, ∑' m', ∑' x, S xs x m' * J (xs ++ [x]) m' :=
          tsum_congr (fun xs => ENNReal.tsum_comm)
      _ = ∑' m', ∑' xs, ∑' x, S xs x m' * J (xs ++ [x]) m' := ENNReal.tsum_comm
      _ = ∑' m', ∑' ys, c' ys m' * J ys m' := by
          refine tsum_congr (fun m' => ?_)
          symm
          calc ∑' ys, c' ys m' * J ys m'
              = ∑' ys, ∑' xs, ∑' x,
                  (if ys = xs ++ [x] then S xs x m' * J (xs ++ [x]) m' else 0) := by
                refine tsum_congr (fun ys => ?_)
                simp only [c']
                rw [← ENNReal.tsum_mul_right]
                refine tsum_congr (fun xs => ?_)
                rw [← ENNReal.tsum_mul_right]
                refine tsum_congr (fun x => ?_)
                split_ifs with h
                · rw [h]
                · simp
            _ = ∑' xs, ∑' ys, ∑' x,
                  (if ys = xs ++ [x] then S xs x m' * J (xs ++ [x]) m' else 0) := ENNReal.tsum_comm
            _ = ∑' xs, ∑' x, ∑' ys,
                  (if ys = xs ++ [x] then S xs x m' * J (xs ++ [x]) m' else 0) :=
                tsum_congr (fun xs => ENNReal.tsum_comm)
            _ = _ := by simp
      _ = ∑' ys, ∑' m', c' ys m' * J ys m' := ENNReal.tsum_comm

lemma law_all (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid) (n : ℕ) :
    LawP w ε orc n := by
  induction n with
  | zero => exact law_zero w ε orc
  | succ n ih => exact law_succ w ε orc hv n ih

end OnlineRealSampling.Exact.F11

open OnlineRealSampling.Exact OnlineRealSampling.Exact.F11

theorem solution (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid) (n : ℕ) :
    ∃ c : List ℕ → ℕ → ℝ≥0∞,
      coinMeasure {ω | onlineRun w ε (fun h => (orc h).toOracleAccess) ω n = none} = 0 ∧
      (∀ xs m, c xs m ≠ 0 → xs.length = n ∧ 1 ≤ m ∧ m ≤ deltaSched ε (n + 1)) ∧
      (∀ xs : List ℕ, xs.length = n → ∑' m, c xs m =
          ∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (orc (xs.take i)).F (xs.getD i 0))) ∧
      (∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
        ∫⁻ ω, (match onlineRun w ε (fun h => (orc h).toOracleAccess) ω n with
            | none => 0
            | some st => G (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j))) ∂coinMeasure =
          ∑' xs, ∑' m, c xs m *
            ∫⁻ p, G xs ⟨tSched ε n, deltaSched ε n, p.1, m⟩ p.2 ∂(stepMeasure m)) := by
  obtain ⟨c, hA, hB, hC, hD⟩ := law_all w ε orc hv n
  refine ⟨c, hA, hB, hC, fun G hG => ?_⟩
  rw [← hD G hG]
  congr 1
