-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.part4_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:10.242962+00:00
-- url     : https://prove2.me/submissions/2217d891-cf76-4162-a88a-667768cdfaea

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_1d.hex_53.Thm_OnlineRealSampling_Exact_Aux_online_law
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_fa.hex_b5.Thm_OnlineRealSampling_Exact_Aux_sample_kernel
import Theorems.hex_5b.hex_ef.Thm_OnlineRealSampling_Exact_Aux_online_measurable
import Theorems.hex_ee.hex_b8.Thm_OnlineRealSampling_Exact_Aux_online_pointwise
import Theorems.hex_a9.hex_68.Thm_OnlineRealSampling_Exact_theorem_5_9

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F19

theorem bind_val {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).val = (f x.val).val := rfl
theorem bind_led {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).led = x.led.add (f x.val).led := rfl
theorem pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
theorem pure_led {α : Type} (a : α) : (pure a : Charged α).led = Ledger.zero := rfl

theorem bitLen_nat (k : ℕ) : bitLen (k : ℤ) = Nat.size k := by
  simp [bitLen]

theorem bitLen_le (z : ℤ) (N : ℕ) (h : z.natAbs ≤ N) : bitLen z ≤ bitLen (N : ℤ) := by
  rw [bitLen_nat]; exact Nat.size_le_size h

theorem limbs_le (w : ℕ) (z : ℤ) (N : ℕ) (h : z.natAbs ≤ N) : limbs w z ≤ limbs w (N : ℤ) := by
  unfold limbs; have := bitLen_le z N h; have := Nat.div_le_div_right (c := w) this; omega

/-- the value of `ceilLog2Ratio A 1` and its ledger -/
theorem clr (w : ℕ) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hkN : k ≤ N) :
    (ceilLog2Ratio w (k : ℤ) 1).val = (Nat.clog 2 k : ℤ) ∧
    (ceilLog2Ratio w (k : ℤ) 1).led.ops = 4 ∧
    (ceilLog2Ratio w (k : ℤ) 1).led.maxBits ≤ bitLen (N : ℤ) ∧
    (ceilLog2Ratio w (k : ℤ) 1).led.time ≤ 3 * limbs w (N : ℤ) + 3 := by
  set a := Nat.size k with ha
  have ha1 : 1 ≤ a := Nat.size_pos.mpr (by omega)
  have h1 : bitLen (1 : ℤ) = 1 := by simp [bitLen]
  have hak : bitLen (k : ℤ) = a := bitLen_nat k
  have he : (0 : ℤ) ≤ (bitLen (k : ℤ) : ℤ) - (bitLen (1 : ℤ) : ℤ) := by rw [hak, h1]; omega
  have hetn : ((bitLen (k : ℤ) : ℤ) - (bitLen (1 : ℤ) : ℤ)).toNat = a - 1 := by rw [hak, h1]; omega
  have hlow : 2 ^ (a - 1) ≤ k := Nat.lt_size.mp (by omega)
  have hhigh : k < 2 ^ a := Nat.lt_size_self k
  unfold ceilLog2Ratio
  simp only [bind_val, bind_led, pure_val, pure_led, bitLengthZ, bigOp, if_pos he, hetn, shlZ, leZ]
  have hpow : ((2 : ℤ) ^ (a - 1)).natAbs ≤ N := by
    rw [Int.natAbs_pow]; simp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- value
    have hcl_ge : a - 1 ≤ Nat.clog 2 k := by
      have : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hlow.trans this)
    have hcl_le : Nat.clog 2 k ≤ a := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhigh.le
    by_cases hc : (k : ℤ) ≤ 1 * 2 ^ (a - 1)
    · have hc' : k ≤ 2 ^ (a - 1) := by exact_mod_cast (by simpa using hc : (k:ℤ) ≤ 2 ^ (a-1))
      have : Nat.clog 2 k ≤ a - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hc'
      simp only [hc, decide_true, if_true, hak, h1]
      have : Nat.clog 2 k = a - 1 := le_antisymm this hcl_ge
      rw [this]; push_cast [Nat.cast_sub ha1]; ring
    · have hc' : ¬ k ≤ 2 ^ (a - 1) := by intro h; apply hc; simpa using (by exact_mod_cast h : (k:ℤ) ≤ 2 ^ (a-1))
      have : a ≤ Nat.clog 2 k := by
        by_contra hlt
        exact hc' ((Nat.clog_le_iff_le_pow (by norm_num)).mp (by omega))
      simp only [hc, decide_false, Bool.false_eq_true, if_false, hak, h1]
      have : Nat.clog 2 k = a := le_antisymm hcl_le this
      rw [this]; ring
  · simp [Ledger.add, Ledger.zero]
  · simp only [Ledger.add, Ledger.zero, List.foldr_cons, List.foldr_nil, max_le_iff]
    have b1 : bitLen (k : ℤ) ≤ bitLen (N : ℤ) := bitLen_le _ _ (by simpa using hkN)
    have b2 : bitLen (1 : ℤ) ≤ bitLen (N : ℤ) := bitLen_le _ _ (by simp; omega)
    have b3 : bitLen (1 * 2 ^ (a - 1) : ℤ) ≤ bitLen (N : ℤ) := bitLen_le _ _ (by simpa using hpow)
    omega
  · simp only [Ledger.add, Ledger.zero]
    have l1 : limbs w (k : ℤ) ≤ limbs w (N : ℤ) := limbs_le _ _ _ (by simpa using hkN)
    have l3 : limbs w (1 * 2 ^ (a - 1) : ℤ) ≤ limbs w (N : ℤ) := limbs_le _ _ _ (by simpa using hpow)
    omega


theorem bitLen_le' (z : ℤ) (N : ℕ) (h0 : 0 ≤ z) (h : z ≤ N) : bitLen z ≤ bitLen (N : ℤ) :=
  bitLen_le z N (by have := Int.natAbs_of_nonneg h0; omega)

theorem limbs_le' (w : ℕ) (z : ℤ) (N : ℕ) (h0 : 0 ≤ z) (h : z ≤ N) : limbs w z ≤ limbs w (N : ℤ) :=
  limbs_le w z N (by have := Int.natAbs_of_nonneg h0; omega)

theorem clog_le (n : ℕ) : Nat.clog 2 (n + 3) ≤ n + 3 :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_two_pow_self).le

theorem sched (w n : ℕ) (p : PState) (hp : p.t = n) :
    (schedule w 0 p).val = (n + 1, Dval (n + 1)) ∧ (schedule w 0 p).led.ops = 7 ∧
    (schedule w 0 p).led.maxBits ≤ bitLen ((15000 * (n + 1) ^ 2 : ℕ) : ℤ) ∧
    (schedule w 0 p).led.time ≤ 20 * (limbs w ((15000 * (n + 1) ^ 2 : ℕ) : ℤ) + 1) ^ 2 := by
  obtain ⟨t, Δ, Z, M⟩ := p
  simp only at hp; subst hp
  have h0 : (0:ℝ) * (t : ℝ) < 0.1 := by norm_num
  unfold schedule
  rw [if_pos h0]
  simp only [bind_val, bind_led, pure_val, pure_led, addZ, mulZ, bigOp]
  have hA : ((t : ℤ) + 1 + 2) = ((t + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [hA]
  obtain ⟨NN, hNN⟩ : ∃ NN, NN = 15000 * (t + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hNN]
  have hsqn : t + 1 ≤ (t + 1) ^ 2 := by nlinarith
  have hNN3 : t + 3 ≤ NN := by omega
  obtain ⟨cv, cops, cbits, ctime⟩ := clr w (t + 3) (by omega) NN hNN3
  rw [cv]
  have hc := clog_le t
  generalize hcdef : Nat.clog 2 (t + 3) = c at *
  have hcz : (c : ℤ) ≤ t + 3 := by exact_mod_cast hc
  have hNz : ((NN : ℕ) : ℤ) = 15000 * ((t:ℤ) + 1) ^ 2 := by rw [hNN]; push_cast; ring
  have tz : (0:ℤ) ≤ t := by positivity
  have cz : (0:ℤ) ≤ c := by positivity
  have hsq : (t:ℤ) + 1 ≤ ((t:ℤ) + 1) ^ 2 := by nlinarith
  have hprod : 5000 * ((t:ℤ) + 1) * c ≤ 15000 * ((t:ℤ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcz (by positivity : (0:ℤ) ≤ 5000 * ((t:ℤ) + 1))
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : ((t : ℤ) + 1).toNat = t + 1 := by omega
    have e2 : (5000 * ((t : ℤ) + 1) * (c : ℤ)) = ((5000 * (t + 1) * c : ℕ) : ℤ) := by push_cast; ring
    simp only [e1, e2, Int.toNat_natCast, Dval, show t + 1 + 2 = t + 3 by ring, hcdef]
  · simp only [Ledger.add, Ledger.zero, cops]
  · simp only [Ledger.add, Ledger.zero, List.foldr_cons, List.foldr_nil, max_le_iff]
    have b1 := bitLen_le' (t : ℤ) NN tz (by rw [hNz]; linarith)
    have b2 := bitLen_le' (1 : ℤ) NN (by norm_num) (by rw [hNz]; linarith)
    have b3 := bitLen_le' ((t:ℤ) + 1) NN (by omega) (by rw [hNz]; linarith)
    have b4 := bitLen_le' (5000 : ℤ) NN (by norm_num) (by rw [hNz]; linarith)
    have b5 := bitLen_le' (5000 * ((t:ℤ) + 1)) NN (by positivity) (by rw [hNz]; linarith)
    have b6 := bitLen_le' (c : ℤ) NN cz (by rw [hNz]; linarith)
    have b7 := bitLen_le' (5000 * ((t:ℤ) + 1) * c) NN (by positivity) (by rw [hNz]; linarith)
    omega
  · simp only [Ledger.add, Ledger.zero]
    have b1 := limbs_le' w (t : ℤ) NN tz (by rw [hNz]; linarith)
    have b2 := limbs_le' w (1 : ℤ) NN (by norm_num) (by rw [hNz]; linarith)
    have b3 := limbs_le' w ((t:ℤ) + 1) NN (by omega) (by rw [hNz]; linarith)
    have b4 := limbs_le' w (5000 : ℤ) NN (by norm_num) (by rw [hNz]; linarith)
    have b5 := limbs_le' w (5000 * ((t:ℤ) + 1)) NN (by positivity) (by rw [hNz]; linarith)
    have b6 := limbs_le' w (c : ℤ) NN cz (by rw [hNz]; linarith)
    set L := limbs w (NN : ℤ)
    have m1 := Nat.mul_le_mul b4 b3
    have m2 := Nat.mul_le_mul b5 b6
    nlinarith

instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

theorem uniform_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (uniformNat m) := by
  constructor
  simp only [uniformNat, Measure.smul_apply, smul_eq_mul, Measure.coe_finset_sum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : m ≠ 0)) (ENNReal.natCast_ne_top m)

theorem step_univ (m : ℕ) (hm : 1 ≤ m) : stepMeasure m Set.univ = 1 := by
  have := uniform_prob m hm
  unfold stepMeasure; simp

instance : Countable Usage := by
  have : Function.Injective
      (fun u : Usage => (u.bits, u.time, u.calls, u.ops, u.maxBits, u.space)) := by
    intro a b h; cases a; cases b; simp_all
  exact this.countable

instance : Countable SampleOut := by
  have : Function.Injective (fun o : SampleOut =>
      (o.X, o.Z', o.M', o.T, o.r, o.tFinal, o.sv, o.Um, o.Up, o.V, o.usage)) := by
    intro a b h; cases a; cases b; simp_all
  exact this.countable

/-! ## measurability of machine runs without locality -/

def Good {γ : Type} (f : (ℕ → Bool) → γ) : Prop :=
  (Set.range f).Countable ∧ ∀ c, MeasurableSet {ω | f ω = c}

theorem Good.meas_pre {γ : Type} {f : (ℕ → Bool) → γ} (hf : Good f) (T : Set γ) :
    MeasurableSet (f ⁻¹' T) := by
  have : f ⁻¹' T = ⋃ c ∈ (Set.range f ∩ T), {ω | f ω = c} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro h; exact ⟨f ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
    · rintro ⟨c, ⟨_, hc⟩, rfl⟩; exact hc
  rw [this]
  exact MeasurableSet.biUnion (hf.1.mono Set.inter_subset_left) (fun c _ => hf.2 c)

theorem Good.measurable {γ β : Type} [MeasurableSpace β] {f : (ℕ → Bool) → γ} (hf : Good f)
    (g : γ → β) : Measurable (fun ω => g (f ω)) :=
  fun T _ => hf.meas_pre (g ⁻¹' T)

theorem Good.comp {γ δ : Type} {f : (ℕ → Bool) → γ} (hf : Good f) (g : γ → δ) :
    Good (fun ω => g (f ω)) := by
  refine ⟨(hf.1.image g).mono ?_, fun c => hf.meas_pre (g ⁻¹' {c})⟩
  rintro _ ⟨ω, rfl⟩; exact ⟨f ω, ⟨ω, rfl⟩, rfl⟩

theorem good_const {γ : Type} (c : γ) : Good (fun _ : ℕ → Bool => c) := by
  refine ⟨(Set.countable_singleton c).mono ?_, fun d => MeasurableSet.const _⟩
  rintro _ ⟨ω, rfl⟩; rfl

theorem good_of_meas {γ : Type} [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {f : (ℕ → Bool) → γ} (hf : Measurable f) : Good f :=
  ⟨Set.to_countable _, fun c => hf (measurableSet_singleton c)⟩

theorem good_bind {γ δ : Type} {f : (ℕ → Bool) → γ} (hf : Good f) (g : γ → (ℕ → Bool) → δ)
    (hg : ∀ c, Good (g c)) : Good (fun ω => g (f ω) ω) := by
  constructor
  · have : Set.range (fun ω => g (f ω) ω) ⊆ ⋃ c ∈ Set.range f, Set.range (g c) := by
      rintro _ ⟨ω, rfl⟩; exact Set.mem_biUnion ⟨ω, rfl⟩ ⟨ω, rfl⟩
    exact (hf.1.biUnion (fun c _ => (hg c).1)).mono this
  · intro d
    have : {ω | g (f ω) ω = d} = ⋃ c ∈ Set.range f, ({ω | f ω = c} ∩ {ω | g c ω = d}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h; exact ⟨f ω, ⟨ω, rfl⟩, rfl, h⟩
      · rintro ⟨c, _, hc, h⟩; rw [hc]; exact h
    rw [this]
    exact MeasurableSet.biUnion hf.1 (fun c _ => (hf.2 c).inter ((hg c).2 d))

theorem good_shift {γ : Type} {f : (ℕ → Bool) → γ} (hf : Good f) (p : ℕ) :
    Good (fun ω => f (fun j => ω (p + j))) := by
  have hm : Measurable (fun ω : ℕ → Bool => fun j => ω (p + j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  refine ⟨hf.1.mono ?_, fun c => hm (hf.2 c)⟩
  rintro _ ⟨ω, rfl⟩; exact ⟨_, rfl⟩

theorem bitsValue_meas (start m : ℕ) : Measurable (fun ω : ℕ → Bool => bitsValue ω start m) := by
  unfold bitsValue
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (measurable_of_countable (fun b : Bool => if b then 2 ^ (m - 1 - j) else 0)).comp
    (measurable_pi_apply (start + j))

theorem adv_good {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (c : Config σ) :
    Good (fun ω => A.advance O w ω c) := by
  unfold Machine.advance
  cases A.step c.st with
  | halt => exact good_const c
  | compute nx => exact good_const _
  | coin nx => exact (good_of_meas (measurable_pi_apply c.pos)).comp (fun b => c.apply A (nx b) 1 1 0)
  | coins m nx => exact (good_of_meas (bitsValue_meas c.pos m)).comp (fun v => c.apply A (nx v) m (m / w + 1) 0)
  | query x k nx => exact good_const _

theorem good_iter {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (s : σ) (k : ℕ) :
    Good (fun ω => A.iter O w ω s k) := by
  induction k with
  | zero => exact good_const _
  | succ k ih =>
    simp only [Machine.iter, Function.iterate_succ_apply'] at ih ⊢
    exact good_bind ih (fun c ω => A.advance O w ω c) (adv_good A O w)

open Classical in
theorem run_eq_some {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ)
    (c : Config σ) : A.run O w ω s = some c ↔ ∃ k, A.HaltsBy O w ω s k ∧
      (∀ j < k, ¬ A.HaltsBy O w ω s j) ∧ A.iter O w ω s k = c := by
  unfold Machine.run
  split_ifs with h
  · constructor
    · intro hc; obtain rfl := Option.some.inj hc
      exact ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min h hj, rfl⟩
    · rintro ⟨k, hk, hmin, rfl⟩
      have : Nat.find h = k := (Nat.find_eq_iff h).mpr ⟨hk, hmin⟩
      rw [this]
  · constructor
    · intro hc; cases hc
    · rintro ⟨k, hk, -, -⟩; exact absurd ⟨k, hk⟩ h

theorem run_eq_none {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ) :
    A.run O w ω s = none ↔ ∀ k, ¬ A.HaltsBy O w ω s k := by
  unfold Machine.run
  split_ifs with h
  · constructor
    · intro hc; cases hc
    · intro hk; obtain ⟨k, hk'⟩ := h; exact absurd hk' (hk k)
  · constructor
    · intro _ k hk; exact h ⟨k, hk⟩
    · intro _; rfl

theorem halts_meas {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (s : σ) (k : ℕ) :
    MeasurableSet {ω | A.HaltsBy O w ω s k} :=
  (good_iter A O w s k).meas_pre {c | (A.step c.st).isHalt = true}

theorem good_run {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (s : σ) :
    Good (fun ω => A.run O w ω s) := by
  constructor
  · have : Set.range (fun ω => A.run O w ω s) ⊆
        insert none (⋃ k, Option.some '' Set.range (fun ω => A.iter O w ω s k)) := by
      rintro _ ⟨ω, rfl⟩
      show A.run O w ω s ∈ _
      cases h : A.run O w ω s with
      | none => exact Set.mem_insert _ _
      | some c =>
        obtain ⟨k, -, -, hk⟩ := (run_eq_some A O w ω s c).mp h
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, ⟨c, ⟨ω, hk⟩, rfl⟩⟩)
    exact ((Set.countable_iUnion (fun k => ((good_iter A O w s k).1.image _))).insert none).mono
      this
  · intro o
    cases o with
    | none =>
      have : {ω | A.run O w ω s = none} = ⋂ k, {ω | A.HaltsBy O w ω s k}ᶜ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
        exact run_eq_none A O w ω s
      rw [this]; exact MeasurableSet.iInter (fun k => (halts_meas A O w s k).compl)
    | some c =>
      have : {ω | A.run O w ω s = some c} = ⋃ k, ({ω | A.HaltsBy O w ω s k} ∩
          (⋂ j, {ω | j < k → ¬ A.HaltsBy O w ω s j}) ∩ {ω | A.iter O w ω s k = c}) := by
        ext ω
        rw [Set.mem_setOf_eq, run_eq_some]
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, and_assoc]
      rw [this]
      refine MeasurableSet.iUnion (fun k => ((halts_meas A O w s k).inter
        (MeasurableSet.iInter (fun j => ?_))).inter ((good_iter A O w s k).2 c))
      by_cases hj : j < k
      · simp only [hj, true_implies]; exact (halts_meas A O w s j).compl
      · simp only [hj, false_implies, Set.setOf_true, MeasurableSet.univ]

def sampH (Z M : ℕ) (c1 : Config ISState) (o2 : Option (Config RecState)) : Option SampleOut :=
  match o2 with
  | none => none
  | some c2 => some
      { X := c1.st.lo, Z' := c2.st.Z', M' := c2.st.M', T := c1.pos + c2.pos, r := c1.st.r,
        tFinal := c1.st.t, sv := c2.st.sv, Um := c2.st.Um, Up := c2.st.Up, V := c2.st.V,
        usage := c1.usage.seq c2.usage }

noncomputable def sampG (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (o : Option (Config ISState))
    (ω : ℕ → Bool) : Option SampleOut :=
  match o with
  | none => none
  | some c1 => sampH Z M c1 ((recycle w).run O w (fun j => ω (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs))

theorem sampleRun_eq (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω : ℕ → Bool) :
    sampleRun w O Z M Δ ω = sampG w O Z M Δ ((intervalSample w).run O w ω (ISState.init Z M)) ω := by
  unfold sampleRun sampG
  cases (intervalSample w).run O w ω (ISState.init Z M) with
  | none => rfl
  | some c1 =>
    dsimp only
    unfold sampH
    cases (recycle w).run O w (fun j => ω (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) <;> rfl

theorem good_sample (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) :
    Good (fun ω => sampleRun w O Z M Δ ω) := by
  simp_rw [sampleRun_eq]
  refine good_bind (good_run (intervalSample w) O w (ISState.init Z M)) (sampG w O Z M Δ) ?_
  intro o
  cases o with
  | none => exact good_const none
  | some c1 =>
    exact (good_shift (good_run (recycle w) O w
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs)) c1.pos).comp (sampH Z M c1)

theorem sampleRun_meas {β : Type} [MeasurableSpace β] (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ)
    (g : Option SampleOut → β) : Measurable (fun ω => g (sampleRun w O Z M Δ ω)) :=
  (good_sample w O Z M Δ).measurable g

/-- the record built by one iteration from the Sample output -/
def mkRec (pre : Charged (ℕ × ℕ)) (out : SampleOut) : IterRecord :=
  { X := out.X, sample := out, after := ⟨pre.val.1, pre.val.2, out.Z', out.M'⟩,
    usage :=
      { bits := out.usage.bits
        time := out.usage.time + pre.led.time + 1
        calls := out.usage.calls
        ops := out.usage.ops + pre.led.ops
        maxBits := max out.usage.maxBits pre.led.maxBits
        space := out.usage.space + bitLen (pre.val.1 : ℤ) + bitLen (pre.val.2 : ℤ) +
          pre.led.maxBits } }

theorem iteration_eq (w : ℕ) (ε : ℝ) (O : OracleAccess) (ps : PState) (ω : ℕ → Bool) :
    iteration w ε O ps ω =
      (sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω).map (mkRec (schedule w ε ps)) := by
  unfold iteration
  dsimp only
  cases sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω <;> rfl

theorem iteration_meas {β : Type} [MeasurableSpace β] (w : ℕ) (ε : ℝ) (O : OracleAccess)
    (ps : PState) (g : Option IterRecord → β) : Measurable (fun ω => g (iteration w ε O ps ω)) := by
  simp_rw [iteration_eq]
  exact sampleRun_meas w O ps.Z ps.M _ (fun o => g (o.map (mkRec (schedule w ε ps))))

theorem tSched0 (n : ℕ) : tSched 0 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tSched, ih, zero_mul]; norm_num

theorem iter_step (w : ℕ) (O : OracleAccess) (n m : ℕ) (p : ℕ × (ℕ → Bool)) :
    iteration w 0 O ⟨n, Dval n, p.1, m⟩ p.2 =
      (sampleOn w O m (Dval (n + 1)) p).map (mkRec (schedule w 0 ⟨n, Dval n, 0, 1⟩)) := by
  rw [iteration_eq]
  have h1 : schedule w 0 ⟨n, Dval n, p.1, m⟩ = schedule w 0 ⟨n, Dval n, 0, 1⟩ := rfl
  rw [h1, (sched w n ⟨n, Dval n, 0, 1⟩ rfl).1]
  rfl

theorem record_succ {Ξ : Type} (w : ℕ) (ε : ℝ) (env : Ξ → List ℕ → CDFOracle) (n : ℕ)
    (p : Ξ × (ℕ → Bool)) :
    record w ε env (n + 1) p =
      match onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n with
      | none => none
      | some st => iteration w ε (env p.1 (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess st.ps
          (fun j => p.2 (st.pos + j)) := by
  unfold record
  simp only [onlineRun]
  cases onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n with
  | none => rfl
  | some st =>
    dsimp only
    cases iteration w ε (env p.1 (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess st.ps
        (fun j => p.2 (st.pos + j)) with
    | none => rfl
    | some r => simp

/-- per-seed decomposition of a functional of iteration `n+1` -/
theorem perxi (w n : ℕ) (orc : List ℕ → CDFOracle) (c : List ℕ → ℕ → ℝ≥0∞)
    (hnone : coinMeasure {ω | onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n = none} = 0)
    (hG : ∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
        ∫⁻ ω, (match onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
            | none => 0
            | some st => G (st.recs.map (fun r : IterRecord => r.X)) st.ps (fun j => ω (st.pos + j))) ∂coinMeasure =
          ∑' xs, ∑' m, c xs m *
            ∫⁻ p, G xs ⟨tSched 0 n, deltaSched 0 n, p.1, m⟩ p.2 ∂(stepMeasure m))
    (Φ : List ℕ → Option IterRecord → ℝ≥0∞) (d : ℝ≥0∞) :
    ∫⁻ ω, (match onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
        | none => d
        | some st => Φ (st.recs.map (fun r : IterRecord => r.X)) (iteration w 0 (orc (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess
            st.ps (fun j => ω (st.pos + j)))) ∂coinMeasure =
      ∑' xs, ∑' m, c xs m * ∫⁻ p, Φ xs ((sampleOn w (orc xs).toOracleAccess m (Dval (n + 1)) p).map
        (mkRec (schedule w 0 ⟨n, Dval n, 0, 1⟩))) ∂(stepMeasure m) := by
  have h2 := hG (fun xs ps ω => Φ xs (iteration w 0 (orc xs).toOracleAccess ps ω))
    (fun xs ps => iteration_meas w 0 _ ps (Φ xs))
  beta_reduce at h2
  have hae : (fun ω => match onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
        | none => d
        | some st => Φ (st.recs.map (fun r : IterRecord => r.X)) (iteration w 0 (orc (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess
            st.ps (fun j => ω (st.pos + j)))) =ᵐ[coinMeasure]
      (fun ω => match onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
        | none => 0
        | some st => Φ (st.recs.map (fun r : IterRecord => r.X)) (iteration w 0 (orc (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess
            st.ps (fun j => ω (st.pos + j)))) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnone] with ω hω
    cases h : onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
    | none => exact absurd h hω
    | some st => rfl
  refine (lintegral_congr_ae hae).trans (h2.trans ?_)
  refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
  congr 1
  refine lintegral_congr (fun p => ?_)
  rw [tSched0, deltaSched, tSched0, iter_step]

theorem perxi_sum (w n : ℕ) (orc : List ℕ → CDFOracle) (c : List ℕ → ℕ → ℝ≥0∞)
    (hnone : coinMeasure {ω | onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n = none} = 0)
    (hsupp : ∀ xs m, c xs m ≠ 0 → xs.length = n ∧ 1 ≤ m ∧ m ≤ deltaSched 0 (n + 1))
    (hG : ∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
        ∫⁻ ω, (match onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
            | none => 0
            | some st => G (st.recs.map (fun r : IterRecord => r.X)) st.ps (fun j => ω (st.pos + j))) ∂coinMeasure =
          ∑' xs, ∑' m, c xs m *
            ∫⁻ p, G xs ⟨tSched 0 n, deltaSched 0 n, p.1, m⟩ p.2 ∂(stepMeasure m)) :
    ∑' xs, ∑' m, c xs m = 1 := by
  have h := perxi w n orc c hnone hG (fun _ _ => 1) 1
  have h1 : (fun ω => match onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n with
        | none => (1 : ℝ≥0∞)
        | some st => (fun (_ : List ℕ) (_ : Option IterRecord) => (1 : ℝ≥0∞)) (st.recs.map (fun r : IterRecord => r.X))
            (iteration w 0 (orc (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess
            st.ps (fun j => ω (st.pos + j)))) = fun _ => 1 := by
    funext ω; cases onlineRun w 0 (fun h => (orc h).toOracleAccess) ω n <;> rfl
  rw [h1] at h
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [h]
  refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
  by_cases hc : c xs m = 0
  · simp [hc]
  · simp [step_univ m (hsupp xs m hc).2.1]

theorem pmf_nonneg (O : CDFOracle) (hO : O.Valid) (x : ℕ) : 0 ≤ pmf O.F x := by
  unfold pmf cdfPrev
  cases x with
  | zero => simpa using hO.cdf.nonneg_zero
  | succ k => simpa using hO.cdf.mono (Nat.le_succ k)

theorem kernelX (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) (hMΔ : M ≤ Δ)
    (a : ℝ≥0∞) (h : ℕ → ℝ≥0∞) :
    ∫⁻ p, (match sampleOn w O.toOracleAccess M Δ p with
        | none => a | some out => h out.X) ∂(stepMeasure M) =
      ∑' x, ENNReal.ofReal (pmf O.F x) * h x := by
  obtain ⟨q, hq1, hq2, hq3⟩ := Aux.sample_kernel w O hO M Δ hM hMΔ
  have hnone := (Aux.sample_law w O hO M Δ hM).1
  have h3 := hq3 (fun x _ _ _ => h x) (fun _ _ _ => measurable_const)
  beta_reduce at h3
  have hae : (fun p => match sampleOn w O.toOracleAccess M Δ p with
        | none => a | some out => h out.X) =ᵐ[stepMeasure M]
      (fun p => match sampleOn w O.toOracleAccess M Δ p with
        | none => 0 | some out => h out.X) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnone] with p hp
    cases hs : sampleOn w O.toOracleAccess M Δ p with
    | none => exact absurd hs hp
    | some out => rfl
  refine (lintegral_congr_ae hae).trans (h3.trans ?_)
  refine tsum_congr (fun x => ?_)
  simp only [lintegral_const]
  calc ∑' m', q x m' * (h x * stepMeasure m' Set.univ) = ∑' m', q x m' * h x := by
        refine tsum_congr (fun m' => ?_)
        by_cases hq : q x m' = 0
        · simp [hq]
        · rw [step_univ m' (hq1 x m' hq).1, mul_one]
    _ = ENNReal.ofReal (pmf O.F x) * h x := by rw [ENNReal.tsum_mul_right, hq2]

theorem sum_pmf (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) (hMΔ : M ≤ Δ) :
    ∑' x, ENNReal.ofReal (pmf O.F x) = 1 := by
  have h := kernelX w O hO M Δ hM hMΔ 1 (fun _ => 1)
  have h1 : (fun p => match sampleOn w O.toOracleAccess M Δ p with
      | none => (1 : ℝ≥0∞) | some out => (fun _ => (1:ℝ≥0∞)) out.X) = fun _ => 1 := by
    funext p; cases sampleOn w O.toOracleAccess M Δ p <;> rfl
  rw [h1, lintegral_const, step_univ M hM] at h
  simpa using h.symm


/-! ## maxBits ≤ space -/

theorem mb_apply {σ : Type} (A : Machine σ) (c : Config σ) (r : Charged σ) (b e k : ℕ)
    (h : c.maxBits ≤ c.space) : (c.apply A r b e k).maxBits ≤ (c.apply A r b e k).space := by
  simp only [Config.apply]
  exact max_le (le_max_of_le_left h) (le_max_of_le_right (Nat.le_add_left _ _))

theorem mb_iter {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ)
    (n : ℕ) : (A.iter O w ω s n).maxBits ≤ (A.iter O w ω s n).space := by
  induction n with
  | zero => simp [Machine.iter, Config.init]
  | succ n ih =>
    rw [Machine.iter, Function.iterate_succ_apply']
    rw [Machine.iter] at ih
    generalize (A.advance O w ω)^[n] (Config.init A s) = c at ih ⊢
    unfold Machine.advance
    split
    · exact ih
    all_goals exact mb_apply _ _ _ _ _ _ ih

theorem mb_run {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ)
    (c : Config σ) (h : A.run O w ω s = some c) : c.maxBits ≤ c.space := by
  unfold Machine.run at h
  split_ifs at h with hh
  obtain rfl := Option.some.inj h
  exact mb_iter _ _ _ _ _ _

theorem mb_sample (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω : ℕ → Bool) (out : SampleOut)
    (h : sampleRun w O Z M Δ ω = some out) : out.usage.maxBits ≤ out.usage.space := by
  unfold sampleRun at h
  split at h
  · cases h
  · rename_i c1 h1
    split at h
    · cases h
    · rename_i c2 h2
      obtain rfl := Option.some.inj h
      simp only [Usage.seq, Config.usage]
      have a := mb_run _ _ _ _ _ _ h1
      have b := mb_run _ _ _ _ _ _ h2
      exact max_le (le_max_of_le_left a) (le_max_of_le_right b)

theorem mb_rec {Ξ : Type} (w : ℕ) (ε : ℝ) (env : Ξ → List ℕ → CDFOracle) (n : ℕ)
    (p : Ξ × (ℕ → Bool)) (r : IterRecord) (h : record w ε env (n + 1) p = some r) :
    r.usage.maxBits ≤ r.usage.space := by
  rw [record_succ] at h
  split at h
  · cases h
  · rw [iteration_eq] at h
    obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp h
    have := mb_sample _ _ _ _ _ _ _ hout
    simp only [mkRec]
    exact max_le (by omega) (by omega)

/-! ## generic tsum / Fubini -/

theorem sumc (c : List ℕ → ℕ → ℝ≥0∞) (hc : ∑' xs, ∑' m, c xs m = 1) (I : List ℕ → ℕ → ℝ≥0∞)
    (S : List ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (hb : ∀ xs m, c xs m ≠ 0 → I xs m ≤ a + b * S xs) :
    ∑' xs, ∑' m, c xs m * I xs m ≤ a + b * ∑' xs, ∑' m, c xs m * S xs := by
  calc ∑' xs, ∑' m, c xs m * I xs m ≤ ∑' xs, ∑' m, (c xs m * a + b * (c xs m * S xs)) := by
        refine ENNReal.tsum_le_tsum (fun xs => ENNReal.tsum_le_tsum (fun m => ?_))
        by_cases h : c xs m = 0
        · simp [h]
        · calc c xs m * I xs m ≤ c xs m * (a + b * S xs) := mul_le_mul_right (hb xs m h) _
            _ = _ := by ring
    _ = (∑' xs, ∑' m, c xs m) * a + b * ∑' xs, ∑' m, c xs m * S xs := by
        simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = a + b * ∑' xs, ∑' m, c xs m * S xs := by rw [hc, one_mul]

theorem fub {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F L : Ξ × (ℕ → Bool) → ℝ≥0∞) (hF : Measurable F) (hL : Measurable L) (a b : ℝ≥0∞)
    (h : ∀ ξ, ∫⁻ ω, F (ξ, ω) ∂coinMeasure ≤ a + b * ∫⁻ ω, L (ξ, ω) ∂coinMeasure) :
    ∫⁻ p, F p ∂(onlineMeasure μ) ≤ a + b * ∫⁻ p, L p ∂(onlineMeasure μ) := by
  unfold onlineMeasure
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hL.aemeasurable]
  calc ∫⁻ ξ, ∫⁻ ω, F (ξ, ω) ∂coinMeasure ∂μ
      ≤ ∫⁻ ξ, (a + b * ∫⁻ ω, L (ξ, ω) ∂coinMeasure) ∂μ := lintegral_mono h
    _ = a + b * ∫⁻ ξ, ∫⁻ ω, L (ξ, ω) ∂coinMeasure ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const_mul _ hL.lintegral_prod_right',
        lintegral_const, measure_univ, mul_one]

/-! ## real bounds -/

theorem slog_ge_one (x : ℝ) : 1 ≤ slog x := by
  unfold slog
  calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (max x (Real.exp 1)) :=
      Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)

theorem slog_mono {x y : ℝ} (h : x ≤ y) : slog x ≤ slog y := by
  unfold slog
  exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)) (max_le_max h le_rfl)

theorem slogN (i : ℕ) (hi : 1 ≤ i) : slog ((15000 * i ^ 2 : ℕ) : ℝ) ≤ 12 * slog i := by
  have hN : ((15000 * i ^ 2 : ℕ) : ℝ) = 15000 * (i:ℝ) ^ 2 := by push_cast; ring
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have he := Real.exp_one_lt_d9
  have hmax : max ((15000 * i ^ 2 : ℕ) : ℝ) (Real.exp 1) = 15000 * (i:ℝ) ^ 2 := by
    rw [hN]; apply max_eq_left; nlinarith
  have hlog : Real.log (15000 * (i:ℝ) ^ 2) = Real.log 15000 + 2 * Real.log i := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h15 : Real.log 15000 < 10 := by
    have h2 := Real.log_two_lt_d9
    have : Real.log 15000 < Real.log ((2:ℝ) ^ 14) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hli : Real.log i ≤ slog i := by
    unfold slog
    exact Real.log_le_log (by linarith) (le_max_left _ _)
  have h1 := slog_ge_one (i:ℝ)
  unfold slog at *
  rw [hmax, hlog]
  linarith

theorem sizeN (i : ℕ) (hi : 1 ≤ i) : (Nat.size (15000 * i ^ 2) : ℝ) ≤ 20 * slog i := by
  set s := Nat.size (15000 * i ^ 2) with hs
  have hpos : 0 < 15000 * i ^ 2 := by positivity
  have hs1 : 1 ≤ s := Nat.size_pos.mpr hpos
  have h2 : 2 ^ (s - 1) ≤ 15000 * i ^ 2 := Nat.lt_size.mp (by omega)
  have h2r : ((2:ℝ) ^ (s - 1)) ≤ ((15000 * i ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
  have hl := Real.log_le_log (by positivity) h2r
  rw [Real.log_pow] at hl
  have hsl : Real.log ((15000 * i ^ 2 : ℕ) : ℝ) ≤ slog ((15000 * i ^ 2 : ℕ) : ℝ) := by
    unfold slog
    exact Real.log_le_log (by exact_mod_cast hpos) (le_max_left _ _)
  have h12 := slogN i hi
  have hl2 := Real.log_two_gt_d9
  have hc : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1]; simp
  rw [hc] at hl
  have hs0 : (0:ℝ) ≤ (s:ℝ) - 1 := by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  have h1 := slog_ge_one (i:ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hl2.le hs0]

theorem dval_le (n : ℕ) : Dval (n + 1) ≤ 15000 * (n + 1) ^ 2 := by
  unfold Dval
  have h := clog_le n
  rw [show n + 1 + 2 = n + 3 by ring]
  have : 5000 * (n + 1) * Nat.clog 2 (n + 3) ≤ 5000 * (n + 1) * (n + 3) :=
    Nat.mul_le_mul_left _ h
  nlinarith

theorem dval_gt (n : ℕ) : n + 1 < Dval (n + 1) := by
  unfold Dval
  have : 0 < Nat.clog 2 (n + 1 + 2) := Nat.clog_pos (by norm_num) (by omega)
  nlinarith

theorem bitLen_mono (a b : ℕ) (h : a ≤ b) : bitLen (a : ℤ) ≤ bitLen (b : ℤ) := by
  rw [bitLen_nat, bitLen_nat]; exact Nat.size_le_size h

theorem one_le_log {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (w : ℕ) (env : Ξ → List ℕ → CDFOracle) (i : ℕ) :
    1 ≤ ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ) := by
  have : IsProbabilityMeasure (onlineMeasure μ) := by unfold onlineMeasure; infer_instance
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(onlineMeasure μ) := by simp
    _ ≤ _ := lintegral_mono (fun p => ENNReal.one_le_ofReal.mpr (slog_ge_one _))


/-! ## per-seed formulas -/

section PerSeed
variable {Ξ : Type} (w n : ℕ) (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ) (c : List ℕ → ℕ → ℝ≥0∞)
  (hnone : coinMeasure {ω | onlineRun w 0 (fun h => (env ξ h).toOracleAccess) ω n = none} = 0)
  (hG : ∀ G : List ℕ → PState → (ℕ → Bool) → ℝ≥0∞, (∀ xs ps, Measurable (G xs ps)) →
        ∫⁻ ω, (match onlineRun w 0 (fun h => (env ξ h).toOracleAccess) ω n with
            | none => 0
            | some st => G (st.recs.map (fun r : IterRecord => r.X)) st.ps
                (fun j => ω (st.pos + j))) ∂coinMeasure =
          ∑' xs, ∑' m, c xs m *
            ∫⁻ p, G xs ⟨tSched 0 n, deltaSched 0 n, p.1, m⟩ p.2 ∂(stepMeasure m))
include hnone hG

theorem res_xi (f : IterRecord → ℕ) :
    ∫⁻ ω, iterResource w 0 env f (n + 1) (ξ, ω) ∂coinMeasure =
      ∑' xs, ∑' m, c xs m * ∫⁻ p, (match sampleOn w (env ξ xs).toOracleAccess m (Dval (n + 1)) p with
        | some out => (f (mkRec (schedule w 0 ⟨n, Dval n, 0, 1⟩) out) : ℝ≥0∞)
        | none => ⊤) ∂(stepMeasure m) := by
  have := perxi w n (env ξ) c hnone hG
    (fun _ o => match o with | some r => (f r : ℝ≥0∞) | none => ⊤) ⊤
  refine Eq.trans ?_ (this.trans ?_)
  · refine lintegral_congr (fun ω => ?_)
    unfold iterResource
    rw [record_succ]
    dsimp only
    cases onlineRun w 0 (fun h => (env ξ h).toOracleAccess) ω n with
    | none => rfl
    | some st =>
      try dsimp only
      try (cases iteration w 0 (env ξ (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess st.ps (fun j => ω (st.pos + j)) <;> rfl)
  · refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
    congr 1
    refine lintegral_congr (fun p => ?_)
    cases sampleOn w (env ξ xs).toOracleAccess m (Dval (n + 1)) p <;> rfl

theorem log_xi (hv : ∀ h, (env ξ h).Valid)
    (hsupp : ∀ xs m, c xs m ≠ 0 → xs.length = n ∧ 1 ≤ m ∧ m ≤ deltaSched 0 (n + 1)) :
    ∫⁻ ω, logOutput w 0 env (n + 1) (ξ, ω) ∂coinMeasure =
      ∑' xs, ∑' m, c xs m * ∑' x : ℕ, ENNReal.ofReal (pmf (env ξ xs).F x * slog x) := by
  have := perxi w n (env ξ) c hnone hG
    (fun _ o => ENNReal.ofReal (slog (((o.map (fun r : IterRecord => r.X)).getD 0 : ℕ) : ℝ)))
    (ENNReal.ofReal (slog ((0 : ℕ) : ℝ)))
  refine Eq.trans ?_ (this.trans ?_)
  · refine lintegral_congr (fun ω => ?_)
    unfold logOutput iterOutput
    rw [record_succ]
    dsimp only
    cases onlineRun w 0 (fun h => (env ξ h).toOracleAccess) ω n with
    | none => rfl
    | some st =>
      try dsimp only
      try (cases iteration w 0 (env ξ (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess st.ps (fun j => ω (st.pos + j)) <;> rfl)
  · refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
    by_cases hc0 : c xs m = 0
    · simp [hc0]
    obtain ⟨_, hm1, hm2⟩ := hsupp xs m hc0
    rw [deltaSched, tSched0] at hm2
    congr 1
    have hk := kernelX w (env ξ xs) (hv xs) m (Dval (n + 1)) hm1 hm2
      (ENNReal.ofReal (slog ((0 : ℕ) : ℝ))) (fun x => ENNReal.ofReal (slog (x : ℝ)))
    refine Eq.trans ?_ (hk.trans ?_)
    · refine lintegral_congr (fun p => ?_)
      cases sampleOn w (env ξ xs).toOracleAccess m (Dval (n + 1)) p <;> rfl
    · refine tsum_congr (fun x => ?_)
      rw [ENNReal.ofReal_mul (pmf_nonneg _ (hv xs) x)]

theorem cost_xi (hv : ∀ h, (env ξ h).Valid)
    (hsupp : ∀ xs m, c xs m ≠ 0 → xs.length = n ∧ 1 ≤ m ∧ m ≤ deltaSched 0 (n + 1))
    (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ) :
    ∫⁻ ω, iterCostTerm w 0 env Cb (n + 1) (ξ, ω) ∂coinMeasure =
      ∑' xs, ∑' m, c xs m * ∑' x : ℕ, ENNReal.ofReal (pmf (env ξ xs).F x) *
        ENNReal.ofReal (Cb ξ xs x ((n + 1 : ℕ) : ℝ) + slog x * Cb ξ xs x x) := by
  have := perxi w n (env ξ) c hnone hG
    (fun xs o => match o with
      | some r => ENNReal.ofReal (Cb ξ xs (r.X : ℝ) ((n + 1 : ℕ) : ℝ) +
          slog (r.X : ℝ) * Cb ξ xs (r.X : ℝ) (r.X : ℝ))
      | none => 0) 0
  refine Eq.trans ?_ (this.trans ?_)
  · refine lintegral_congr (fun ω => ?_)
    unfold iterCostTerm iterOutput history outputs
    rw [record_succ, Nat.add_sub_cancel]
    dsimp only
    cases onlineRun w 0 (fun h => (env ξ h).toOracleAccess) ω n with
    | none => rfl
    | some st =>
      try dsimp only
      try (cases iteration w 0 (env ξ (st.recs.map (fun r : IterRecord => r.X))).toOracleAccess st.ps (fun j => ω (st.pos + j)) <;> rfl)
  · refine tsum_congr (fun xs => tsum_congr (fun m => ?_))
    by_cases hc0 : c xs m = 0
    · simp [hc0]
    obtain ⟨_, hm1, hm2⟩ := hsupp xs m hc0
    rw [deltaSched, tSched0] at hm2
    congr 1
    have hk := kernelX w (env ξ xs) (hv xs) m (Dval (n + 1)) hm1 hm2 0
      (fun x => ENNReal.ofReal (Cb ξ xs (x : ℝ) ((n + 1 : ℕ) : ℝ) + slog (x : ℝ) * Cb ξ xs x x))
    refine Eq.trans ?_ hk
    refine lintegral_congr (fun p => ?_)
    cases sampleOn w (env ξ xs).toOracleAccess m (Dval (n + 1)) p <;> rfl

end PerSeed

/-! ## measurability -/

theorem res_meas {Ξ : Type} [MeasurableSpace Ξ] (w : ℕ) (env : Ξ → List ℕ → CDFOracle)
    (henv : AdmissibleEnv env) (f : IterRecord → ℕ) (i : ℕ) :
    Measurable (fun p => iterResource w 0 env f i p) := by
  have := Aux.online_measurable w 0 env henv i
    (fun _ o => match o.bind (fun st => st.recs.getLast?) with
      | some r => (f r : ℝ≥0∞) | none => ⊤) (fun _ => measurable_const)
  exact this

theorem log_meas {Ξ : Type} [MeasurableSpace Ξ] (w : ℕ) (env : Ξ → List ℕ → CDFOracle)
    (henv : AdmissibleEnv env) (i : ℕ) :
    Measurable (fun p => logOutput w 0 env i p) := by
  have := Aux.online_measurable w 0 env henv i
    (fun _ o => ENNReal.ofReal (slog ((((o.bind (fun st => st.recs.getLast?)).map
      (fun r : IterRecord => r.X)).getD 0 : ℕ) : ℝ))) (fun _ => measurable_const)
  exact this

theorem run_succ_some (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (ω : ℕ → Bool) (n : ℕ)
    (st : OnlineState) (h : onlineRun w ε orc ω (n + 1) = some st) :
    ∃ st0 r, onlineRun w ε orc ω n = some st0 ∧ st.recs = st0.recs ++ [r] := by
  simp only [onlineRun] at h
  split at h
  · cases h
  · rename_i st0 h0
    split at h
    · cases h
    · rename_i r hr
      obtain rfl := Option.some.inj h
      exact ⟨st0, r, h0, rfl⟩

noncomputable def costΨ {Ξ : Type} (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ) (i : ℕ) (ξ : Ξ) (o : Option OnlineState) :
    ℝ≥0∞ :=
  match o.bind (fun st => st.recs.getLast?) with
  | some r => ENNReal.ofReal
      (Cb ξ ((o.map (fun st => st.recs.dropLast.map (fun r : IterRecord => r.X))).getD [])
          (r.X : ℝ) (i : ℝ) +
        slog (r.X : ℝ) * Cb ξ ((o.map (fun st => st.recs.dropLast.map
          (fun r : IterRecord => r.X))).getD []) (r.X : ℝ) (r.X : ℝ))
  | none => 0

theorem cost_eq {Ξ : Type} (w : ℕ) (env : Ξ → List ℕ → CDFOracle)
    (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ) (n : ℕ) (p : Ξ × (ℕ → Bool)) :
    iterCostTerm w 0 env Cb (n + 1) p =
      costΨ Cb (n + 1) p.1 (onlineRun w 0 (fun h => (env p.1 h).toOracleAccess) p.2 (n + 1)) := by
  unfold iterCostTerm iterOutput history outputs record costΨ
  rw [Nat.add_sub_cancel]
  cases h : onlineRun w 0 (fun h => (env p.1 h).toOracleAccess) p.2 (n + 1) with
  | none => rfl
  | some st =>
    obtain ⟨st0, r, h0, hr⟩ := run_succ_some w 0 _ p.2 n st h
    simp [h0, hr]

theorem cost_meas {Ξ : Type} [MeasurableSpace Ξ] (w : ℕ) (env : Ξ → List ℕ → CDFOracle)
    (henv : AdmissibleEnv env) (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ)
    (hCb : ∀ h x ν, Measurable (fun ξ => Cb ξ h x ν)) (n : ℕ) :
    Measurable (fun p => iterCostTerm w 0 env Cb (n + 1) p) := by
  simp_rw [cost_eq]
  refine Aux.online_measurable w 0 env henv (n + 1) (costΨ Cb (n + 1)) (fun o => ?_)
  unfold costΨ
  split
  · exact ((hCb _ _ _).add (measurable_const.mul (hCb _ _ _))).ennreal_ofReal
  · exact measurable_const


/-! ## part 3 assembly -/

theorem inner_le (w : ℕ) (O : OracleAccess) (m D : ℕ) (hm : 1 ≤ m) (pre : Charged (ℕ × ℕ))
    (f : IterRecord → ℕ) (g : Usage → ℕ) (B : ℕ) (hb : ∀ out, f (mkRec pre out) ≤ g out.usage + B) :
    ∫⁻ p, (match sampleOn w O m D p with
        | some out => (f (mkRec pre out) : ℝ≥0∞)
        | none => ⊤) ∂(stepMeasure m) ≤
      ∫⁻ p, sampleRes w O m D g p ∂(stepMeasure m) + B := by
  calc _ ≤ ∫⁻ p, (sampleRes w O m D g p + B) ∂(stepMeasure m) := by
        refine lintegral_mono (fun p => ?_)
        unfold sampleRes
        cases sampleOn w O m D p with
        | none => simp
        | some out =>
          show ((f (mkRec pre out) : ℕ) : ℝ≥0∞) ≤ ((g out.usage : ℕ) : ℝ≥0∞) + (B : ℝ≥0∞)
          exact_mod_cast hb out
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, step_univ m hm, mul_one]

theorem final_sp (K1 : ℝ) (hK1 : 0 ≤ K1) (sD si : ℝ) (B : ℕ) (L : ℝ≥0∞) (h1 : sD ≤ 12 * si)
    (h2 : (B : ℝ) ≤ 60 * si) (hsD : 0 ≤ sD) (hsi : 1 ≤ si) :
    ENNReal.ofReal K1 * ENNReal.ofReal sD + (B : ℝ≥0∞) + ENNReal.ofReal K1 * L ≤
      ENNReal.ofReal (13 * K1 + 200) * (ENNReal.ofReal si + L) := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← ENNReal.ofReal_mul hK1, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_left h1 hK1]
  · gcongr; linarith

theorem final_ops (K1 K : ℝ) (hK1 : 0 ≤ K1) (B : ℕ) (hK : K1 + B ≤ K) (L : ℝ≥0∞) (hL : 1 ≤ L) :
    (B : ℝ≥0∞) + ENNReal.ofReal K1 * L ≤ ENNReal.ofReal K * L := by
  calc (B : ℝ≥0∞) + ENNReal.ofReal K1 * L ≤ (B : ℝ≥0∞) * L + ENNReal.ofReal K1 * L := by
        gcongr; exact le_mul_of_one_le_right (by positivity) hL
    _ = ENNReal.ofReal (B + K1) * L := by
        rw [ENNReal.ofReal_add (by positivity) hK1, ENNReal.ofReal_natCast]; ring
    _ ≤ ENNReal.ofReal K * L := by gcongr; linarith

theorem bitN_real (n : ℕ) : (bitLen (((15000 * (n + 1) ^ 2 : ℕ)) : ℤ) : ℝ) ≤ 20 * slog ((n + 1 : ℕ) : ℝ) := by
  rw [bitLen_nat]; exact sizeN (n + 1) (by omega)

theorem slogD (n : ℕ) : slog ((Dval (n + 1) : ℕ) : ℝ) ≤ 12 * slog ((n + 1 : ℕ) : ℝ) :=
  (slog_mono (by exact_mod_cast dval_le n)).trans (slogN (n + 1) (by omega))

/-! ## part 4 assembly -/

theorem evalb (g : Polynomial ℝ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 12) :
    g.eval r ≤ ∑ j ∈ Finset.range (g.natDegree + 1), |g.coeff j| * 12 ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum (fun j _ => ?_)
  calc g.coeff j * r ^ j ≤ |g.coeff j| * r ^ j :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |g.coeff j| * 12 ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 j) (abs_nonneg _)

theorem limbsNN (w n : ℕ) (hw : 1 ≤ w) :
    limbs w ((15000 * (n + 1) ^ 2 : ℕ) : ℤ) ≤ 17 * limbs w ((n + 1 : ℕ) : ℤ) := by
  unfold limbs
  rw [bitLen_nat, bitLen_nat]
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.size (n + 1) := ⟨_, rfl⟩
  rw [← hs]
  have h1 : n + 1 < 2 ^ s := by rw [hs]; exact Nat.lt_size_self _
  have h2 : (n + 1) ^ 2 < (2 ^ s) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 15000 * (n + 1) ^ 2 < 2 ^ (14 + 2 * s) := by
    have e : 2 ^ (14 + 2 * s) = 16384 * (2 ^ s) ^ 2 := by rw [pow_add, pow_mul']; norm_num
    rw [e]; omega
  have hsz : Nat.size (15000 * (n + 1) ^ 2) ≤ 14 + 2 * s := Nat.size_le.mpr h3
  have hd1 : Nat.size (15000 * (n + 1) ^ 2) / w ≤ (14 + 2 * s) / w := Nat.div_le_div_right hsz
  have hq := Nat.div_add_mod s w
  have hr := Nat.mod_lt s (by omega : 0 < w)
  obtain ⟨q, hqd⟩ : ∃ q, q = s / w := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = s % w := ⟨_, rfl⟩
  rw [← hqd, ← hrd] at hq
  rw [← hrd] at hr
  have hd2 : (14 + 2 * s) / w < 2 * q + 16 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  rw [← hqd]
  omega

theorem time_xs (g : Polynomial ℝ) (K59 : ℝ) (hK : 0 ≤ K59) (w n : ℕ) (hw : 1 ≤ w)
    (O : CDFOracle) (hO : O.Valid) (C : ℝ → ℝ → ℝ) (hCB : CostBound w O.toOracleAccess C)
    (hE : Efficient g C) (T0 : ℕ)
    (hT0 : (T0 : ℝ) ≤ 6000 * ((limbs w ((n + 1 : ℕ) : ℤ) : ℝ) + 1) ^ 2)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : M ≤ Dval (n + 1)) :
    ENNReal.ofReal K59 * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x *
        (C x ((Dval (n + 1) : ℕ) : ℝ) + slog x * C x x)) + (T0 : ℝ≥0∞) ≤
      ENNReal.ofReal (K59 * ((∑ j ∈ Finset.range (g.natDegree + 1), |g.coeff j| * 12 ^ j) + 1)
          + 6000) *
        ∑' x : ℕ, ENNReal.ofReal (pmf O.F x) *
          ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x) := by
  obtain ⟨G0, hG0⟩ : ∃ G0, G0 = ∑ j ∈ Finset.range (g.natDegree + 1), |g.coeff j| * 12 ^ j :=
    ⟨_, rfl⟩
  rw [← hG0]
  have hG0n : 0 ≤ G0 := by rw [hG0]; exact Finset.sum_nonneg (fun j _ => by positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = limbs w ((n + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hL] at hT0
  have hi1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hCi : ∀ x : ℕ, ((L : ℝ) + 1) ^ 2 ≤ C x ((n + 1 : ℕ) : ℝ) := by
    intro x
    have h := hCB.arith_le x ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) hi1
    rw [Nat.ceil_natCast, Nat.ceil_natCast] at h
    unfold arithCost at h
    have hl : L ≤ limbs w ((max x (n + 1) : ℕ) : ℤ) := by
      rw [hL]; exact limbs_le w _ _ (by rw [Int.natAbs_natCast]; exact le_max_right _ _)
    have h2 : (L + 1) ^ 2 ≤ (limbs w ((max x (n + 1) : ℕ) : ℤ) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : (((L + 1) ^ 2 : ℕ) : ℝ) ≤ C x ((n + 1 : ℕ) : ℝ) := le_trans (by exact_mod_cast h2) h
    have e : (((L + 1) ^ 2 : ℕ) : ℝ) = ((L : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [e] at h3
    exact h3
  have hCi0 : ∀ x : ℕ, 0 ≤ C x ((n + 1 : ℕ) : ℝ) := fun x => le_trans (by positivity) (hCi x)
  have hCxx : ∀ x : ℕ, 0 ≤ C x x := by
    intro x
    by_cases hx : (x : ℝ) < 1
    · rw [hCB.below_one _ _ hx]
      exact le_trans (Nat.cast_nonneg _) (hCB.arith_le x 1 (Nat.cast_nonneg _) le_rfl)
    · exact le_trans (Nat.cast_nonneg _) (hCB.arith_le x x (Nat.cast_nonneg _) (not_lt.mp hx))
  have hsi := slog_ge_one ((n + 1 : ℕ) : ℝ)
  have hCD : ∀ x : ℕ, C x ((Dval (n + 1) : ℕ) : ℝ) ≤ G0 * C x ((n + 1 : ℕ) : ℝ) := by
    intro x
    have hlt : ((n + 1 : ℕ) : ℝ) < ((Dval (n + 1) : ℕ) : ℝ) := by exact_mod_cast dval_gt n
    have h := hE.1 x _ _ (Nat.cast_nonneg _) hi1 hlt
    have hsD0 := slog_ge_one ((Dval (n + 1) : ℕ) : ℝ)
    have hr0 : 0 ≤ slog ((Dval (n + 1) : ℕ) : ℝ) / slog ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (by linarith)
    have hr1 : slog ((Dval (n + 1) : ℕ) : ℝ) / slog ((n + 1 : ℕ) : ℝ) ≤ 12 :=
      (div_le_iff₀ (by linarith)).mpr (slogD n)
    have hev := evalb g _ hr0 hr1
    rw [← hG0] at hev
    exact h.trans (mul_le_mul_of_nonneg_right hev (hCi0 x))
  have hA : ∑' x : ℕ, ENNReal.ofReal (pmf O.F x *
        (C x ((Dval (n + 1) : ℕ) : ℝ) + slog x * C x x)) ≤
      ENNReal.ofReal (G0 + 1) * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x) *
          ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum (fun x => ?_)
    have hp := pmf_nonneg O hO x
    have h1 := hCD x
    have h2 := hCxx x
    have h3 := hCi0 x
    have hsl : 0 ≤ slog x * C x x := mul_nonneg (by linarith [slog_ge_one (x : ℝ)]) h2
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    have : C x ((Dval (n + 1) : ℕ) : ℝ) + slog x * C x x ≤
        (G0 + 1) * (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x) := by nlinarith
    calc pmf O.F x * (C x ((Dval (n + 1) : ℕ) : ℝ) + slog x * C x x)
        ≤ pmf O.F x * ((G0 + 1) * (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x)) :=
          mul_le_mul_of_nonneg_left this hp
      _ = _ := by ring
  have hT : (T0 : ℝ≥0∞) ≤ ENNReal.ofReal 6000 * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x) *
          ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x) := by
    have hsum := sum_pmf w O hO M (Dval (n + 1)) hM1 hM
    calc (T0 : ℝ≥0∞) = (∑' x : ℕ, ENNReal.ofReal (pmf O.F x)) * T0 := by rw [hsum, one_mul]
      _ = ∑' x : ℕ, ENNReal.ofReal (pmf O.F x) * T0 := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' x : ℕ, ENNReal.ofReal 6000 * (ENNReal.ofReal (pmf O.F x) *
            ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x)) := by
          refine ENNReal.tsum_le_tsum (fun x => ?_)
          have hsl : 0 ≤ slog x * C x x :=
            mul_nonneg (by linarith [slog_ge_one (x : ℝ)]) (hCxx x)
          have : (T0 : ℝ≥0∞) ≤ ENNReal.ofReal 6000 *
              ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast]
            apply ENNReal.ofReal_le_ofReal
            nlinarith [hCi x]
          calc ENNReal.ofReal (pmf O.F x) * T0 ≤ ENNReal.ofReal (pmf O.F x) * (ENNReal.ofReal 6000 *
                ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x)) := by gcongr
            _ = _ := by ring
      _ = _ := ENNReal.tsum_mul_left
  calc _ ≤ ENNReal.ofReal K59 * (ENNReal.ofReal (G0 + 1) * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x) *
          ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x)) +
        ENNReal.ofReal 6000 * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x) *
          ENNReal.ofReal (C x ((n + 1 : ℕ) : ℝ) + slog x * C x x) := add_le_add (by gcongr) hT
    _ = _ := by
      rw [ENNReal.ofReal_add (p := K59 * (G0 + 1)) (by positivity) (by norm_num),
        ENNReal.ofReal_mul hK]; ring

theorem part4 :
∀ g : Polynomial ℝ, ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (Ξ : Type) [MeasurableSpace Ξ]
        (μ : Measure Ξ) [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle)
        (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ), AdmissibleEnv env →
        (∀ h x ν, Measurable (fun ξ => Cb ξ h x ν)) → ∀ i : ℕ, 1 ≤ i →
        (∀ ξ h, h.length = i - 1 →
          CostBound w (env ξ h).toOracleAccess (Cb ξ h) ∧ Efficient g (Cb ξ h)) →
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.time) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, iterCostTerm w 0 env Cb i p ∂(onlineMeasure μ) := by
  intro g
  obtain ⟨K59, hK59⟩ := theorem_5_9 g
  refine ⟨max K59 0 * ((∑ j ∈ Finset.range (g.natDegree + 1), |g.coeff j| * 12 ^ j) + 1) + 6000, ?_⟩
  intro w hw Ξ _ μ _ env Cb henv hCb i hi hcost
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨-, -, -, htime⟩ := sched w n ⟨n, Dval n, 0, 1⟩ rfl
  obtain ⟨NN, hNN⟩ : ∃ NN : ℕ, NN = 15000 * (n + 1) ^ 2 := ⟨_, rfl⟩
  have htime' : (schedule w 0 ⟨n, Dval n, 0, 1⟩).led.time ≤ 20 * (limbs w (NN : ℤ) + 1) ^ 2 := by
    rw [hNN]; exact htime
  have hl := limbsNN w n hw
  rw [← hNN] at hl
  have hT0n : 20 * (limbs w (NN : ℤ) + 1) ^ 2 + 1 ≤ 6000 * (limbs w ((n + 1 : ℕ) : ℤ) + 1) ^ 2 := by
    have : (limbs w (NN : ℤ) + 1) ^ 2 ≤ (17 * (limbs w ((n + 1 : ℕ) : ℤ) + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hT0 : ((20 * (limbs w (NN : ℤ) + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
      6000 * ((limbs w ((n + 1 : ℕ) : ℤ) : ℝ) + 1) ^ 2 := by exact_mod_cast hT0n
  have hK' : 0 ≤ max K59 0 := le_max_right _ _
  have key := fub μ _ _ (res_meas w env henv (fun r => r.usage.time) (n + 1))
    (cost_meas w env henv Cb hCb n) 0
    (ENNReal.ofReal (max K59 0 * ((∑ j ∈ Finset.range (g.natDegree + 1), |g.coeff j| * 12 ^ j) + 1)
      + 6000)) (fun ξ => ?_)
  · simpa using key
  have hv : ∀ h, (env ξ h).Valid := fun h => henv.valid ξ h
  obtain ⟨c, hnone, hsupp, -, hG⟩ := Aux.online_law w 0 (env ξ) hv n
  have hc := perxi_sum w n (env ξ) c hnone hsupp hG
  rw [res_xi w n env ξ c hnone hG, cost_xi w n env ξ c hnone hG hv hsupp Cb]
  refine sumc c hc _ _ 0 _ (fun xs m hc0 => ?_)
  obtain ⟨hlen, hm1, hm2⟩ := hsupp xs m hc0
  rw [deltaSched, tSched0] at hm2
  obtain ⟨hCB, hE⟩ := hcost ξ xs (by rw [hlen]; omega)
  rw [zero_add]
  refine (inner_le w _ m _ hm1 _ (fun r => r.usage.time) Usage.time
    (20 * (limbs w (NN : ℤ) + 1) ^ 2 + 1) ?_).trans ?_
  · intro out
    simp only [mkRec]
    generalize (limbs w (NN : ℤ) + 1) ^ 2 = Q at htime' ⊢
    omega
  · have h1 := hK59 w hw (env ξ xs) (Cb ξ xs) (hv xs) hCB hE m (Dval (n + 1)) hm1 hm2
    have hle : ENNReal.ofReal K59 ≤ ENNReal.ofReal (max K59 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine (add_le_add (h1.trans (mul_le_mul' hle le_rfl)) le_rfl).trans ?_
    exact time_xs g (max K59 0) hK' w n hw (env ξ xs) (hv xs) (Cb ξ xs) hCB hE _ hT0 m hm1 hm2

end F19

theorem solution :
∀ g : Polynomial ℝ, ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (Ξ : Type) [MeasurableSpace Ξ]
        (μ : Measure Ξ) [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle)
        (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ), AdmissibleEnv env →
        (∀ h x ν, Measurable (fun ξ => Cb ξ h x ν)) → ∀ i : ℕ, 1 ≤ i →
        (∀ ξ h, h.length = i - 1 →
          CostBound w (env ξ h).toOracleAccess (Cb ξ h) ∧ Efficient g (Cb ξ h)) →
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.time) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, iterCostTerm w 0 env Cb i p ∂(onlineMeasure μ) := F19.part4
