-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.gapKernel_correct_of_depth
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:41:08.91498+00:00
-- url     : https://prove2.me/submissions/a1f88ec9-15d1-4a82-959e-1925beea9359

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem pow_le_one_of_unit (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    q ^ i ≤ 1 := pow_le_one₀ hq.1 hq.2

private theorem pow_le_pow_of_index (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hij : i ≤ j) : q ^ j ≤ q ^ i := by
  rw [show j = i + (j - i) by omega, pow_add]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one_of_unit q hq (j-i)) (pow_nonneg hq.1 i)

private theorem geometricGap_eq_iff (q u : ℝ) (length j : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hj : j < length) :
    geometricGap q u length = j ↔ u ∈ Set.Ico (q ^ (j + 1)) (q ^ j) := by
  classical
  constructor
  · intro he
    unfold geometricGap at he
    split at he
    · rename_i h
      have hlower := (Nat.find_spec h).2
      rw [he] at hlower
      refine ⟨hlower, ?_⟩
      cases j with
      | zero => simpa using hu.2
      | succ j =>
        by_contra hge
        have hprev : j < length ∧ q ^ (j + 1) ≤ u := ⟨by omega, le_of_not_gt hge⟩
        have hmin := Nat.find_min' h hprev
        omega
    · omega
  · intro hu'
    have h : ∃ i, i < length ∧ q ^ (i + 1) ≤ u := ⟨j, hj, hu'.1⟩
    unfold geometricGap
    rw [dif_pos h]
    apply Nat.le_antisymm (Nat.find_min' h ⟨hj, hu'.1⟩)
    by_contra hlt
    have hpow := pow_le_pow_of_index q hq (show Nat.find h + 1 ≤ j by omega)
    exact (not_le_of_gt hu'.2) (hpow.trans (Nat.find_spec h).2)

private theorem geometricGap_all_fail_iff (q u : ℝ) (length : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u < 1) :
    geometricGap q u length = length ↔ u < q ^ length := by
  classical
  constructor
  · intro he
    by_contra hn
    cases length with
    | zero =>
      exact hn (by simpa using hu)
    | succ length =>
      have hh : ∃ j, j < length + 1 ∧ q ^ (j + 1) ≤ u :=
        ⟨length, Nat.lt_succ_self _, le_of_not_gt hn⟩
      unfold geometricGap at he
      rw [dif_pos hh] at he
      have hlt := (Nat.find_spec hh).1
      omega
  · intro hu
    have hn : ¬ ∃ j, j < length ∧ q ^ (j + 1) ≤ u := by
      rintro ⟨j, hj, hju⟩
      exact (not_le_of_gt hu) ((pow_le_pow_of_index q hq (show j+1 ≤ length by omega)).trans hju)
    unfold geometricGap
    rw [dif_neg hn]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem geometricGap_le_length (q u : ℝ) (length : ℕ) :
    geometricGap q u length ≤ length := by
  unfold geometricGap
  split
  · rename_i h
    exact (Nat.find_spec h).1.le
  · rfl

/-- A positive prefix contains only failures exactly when it fits before the gap. -/
private theorem geometricGap_prefix (q u : ℝ) (length k : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    k ≤ geometricGap q u length ↔ k ≤ length ∧ u < q ^ k := by
  have mono {i j : ℕ} (h : i ≤ j) : q ^ j ≤ q ^ i := by
    rw [show j = i + (j - i) by omega, pow_add]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq.1 hq.2 : q ^ (j-i) ≤ 1)
      (pow_nonneg hq.1 i)
  have hb := geometricGap_le_length q u length
  rcases hb.lt_or_eq with hlt | heq
  · have hu' := (geometricGap_eq_iff q u length _ hq hu hlt).mp rfl
    constructor
    · intro h
      exact ⟨h.trans hb, hu'.2.trans_le (mono h)⟩
    · rintro ⟨_, hu''⟩
      by_contra h
      exact (not_lt_of_ge ((mono (show geometricGap q u length + 1 ≤ k by omega)).trans hu'.1)) hu''
  · rw [heq]
    exact ⟨fun h => ⟨h, ((geometricGap_all_fail_iff q u length hq hu.2).mp heq).trans_le (mono h)⟩,
      And.left⟩

/-- The prefix of the doubling table stored from its base address. -/
private structure GapTable (s : ArithmeticState) (q : ℝ) (base depth : ℕ) : Prop where
  natural : ∀ i < depth, s.nm (base + i) = 2 ^ i
  real : ∀ i < depth, s.rm (base + i) = q ^ (2 ^ i)

private theorem GapFrame.trans {base : ℕ} {s a b : ArithmeticState}
    (h₁ : GapFrame base b a) (h₂ : GapFrame base a s) : GapFrame base b s :=
  ⟨fun r hr => (h₁.natural_reg r hr).trans (h₂.natural_reg r hr),
    fun r hr => (h₁.real_reg r hr).trans (h₂.real_reg r hr),
    fun a ha => (h₁.natural_mem a ha).trans (h₂.natural_mem a ha),
    fun a ha => (h₁.real_mem a ha).trans (h₂.real_mem a ha)⟩

private theorem gap_setup (s : ArithmeticState) (length base : ℕ) (q u : ℝ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 40 = length) (hb : s.nr 41 = base) (hq : s.rr 40 = q) (hu : s.rr 41 = u) :
    let a := (arithmeticStep gapKernel)^[7] s
    GapInputs a length base q u ∧
    a.pc = 7 ∧ a.nr 42 = 0 ∧ a.rr 42 = 1 ∧ a.nr 47 = base ∧
    a.nr 45 = 1 ∧ a.rr 43 = q ∧ GapFrame base a s := by
  simp [Function.iterate_succ_apply', arithmeticStep, gapKernel, hpc, hh, hb, hq]
  constructor
  · constructor <;> simp [hl, hb, hq, hu]
  · constructor
    · intro r hr
      simp [Function.update_apply, show r ≠ 43 by omega, show r ≠ 44 by omega,
        show r ≠ 42 by omega, show r ≠ 45 by omega, show r ≠ 47 by omega]
    · intro r hr
      simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 43 by omega]
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl

private structure GapBuild (s : ArithmeticState) (q : ℝ) (base depth : ℕ) : Prop where
  pc : s.pc = 7
  result : s.nr 42 = 0
  power : s.rr 42 = 1
  pointer : s.nr 47 = base + depth
  stride : s.nr 45 = 2 ^ depth
  square : s.rr 43 = q ^ (2 ^ depth)
  table : GapTable s q base depth

private theorem gap_build_instruction_block (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hi : GapInputs s length base q u) (hb : GapBuild s q base depth)
    (hsize : 2 ^ depth ≤ length) :
    (arithmeticStep gapKernel)^[7] s =
      {s with
        nr := Function.update (Function.update s.nr 47 (base + depth + 1)) 45 (2 ^ (depth + 1))
        rr := Function.update s.rr 43 (q ^ (2 ^ (depth + 1)))
        nm := Function.update s.nm (base + depth) (2 ^ depth)
        rm := Function.update s.rm (base + depth) (q ^ (2 ^ depth))} := by
  have h2 : (2 : ℕ) ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
    rw [pow_succ, Nat.mul_two]
  simp [Function.iterate_succ_apply', arithmeticStep, gapKernel, hi.running, hb.pc,
    hb.pointer, hb.stride, hb.square, hi.one_reg, hi.length_reg, hsize, h2, pow_add]

private theorem gap_build_continue (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hi : GapInputs s length base q u) (hb : GapBuild s q base depth)
    (hsize : 2 ^ depth ≤ length) :
    let a := (arithmeticStep gapKernel)^[7] s
    GapInputs a length base q u ∧ GapBuild a q base (depth + 1) ∧ GapFrame base a s := by
  rw [gap_build_instruction_block s length base depth q u hi hb hsize]
  constructor
  · exact ⟨by simpa using hi.length_reg, by simpa using hi.base_reg,
      by simpa using hi.q_reg, by simpa using hi.u_reg,
      by simpa using hi.zero_reg, by simpa using hi.one_reg, hi.running⟩
  · refine ⟨⟨hb.pc, by simpa using hb.result, by simpa using hb.power,
      by simp [Nat.add_assoc], by simp, by simp, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i h
      by_cases he : i = depth
      · simp [he]
      · have hne : base + i ≠ base + depth := by omega
        simp [Function.update_of_ne hne, hb.table.natural i (by omega)]
    · intro i h
      by_cases he : i = depth
      · simp [he]
      · have hne : base + i ≠ base + depth := by omega
        simp [Function.update_of_ne hne, hb.table.real i (by omega)]
    · intro r hr
      simp [Function.update_apply, show r ≠ 45 by omega, show r ≠ 47 by omega]
    · intro r hr
      simp [Function.update_apply, show r ≠ 43 by omega]
    · intro a ha
      simp [Function.update_apply, show a ≠ base + depth by omega]
    · intro a ha
      simp [Function.update_apply, show a ≠ base + depth by omega]

private theorem gap_build_steps (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 40 = length) (hb : s.nr 41 = base) (hq : s.rr 40 = q) (hu : s.rr 41 = u)
    (hsize : ∀ i < depth, 2 ^ i ≤ length) :
    let a := (arithmeticStep gapKernel)^[7 + 7 * depth] s
    GapInputs a length base q u ∧ GapBuild a q base depth ∧ GapFrame base a s := by
  induction depth with
  | zero =>
    obtain ⟨hi, hpc', hr, hp, ptr, hx, hy, hf⟩ := gap_setup s length base q u hpc hh hl hb hq hu
    simpa using (show GapInputs ((arithmeticStep gapKernel)^[7] s) length base q u ∧
      GapBuild ((arithmeticStep gapKernel)^[7] s) q base 0 ∧
      GapFrame base ((arithmeticStep gapKernel)^[7] s) s from
      ⟨hi, ⟨hpc', hr, hp, by simpa using ptr, by simpa using hx, by simpa using hy,
        ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩, hf⟩)
  | succ depth ih =>
    obtain ⟨hi, hb', hf⟩ := ih fun i h => hsize i (h.trans (Nat.lt_succ_self _))
    rw [show 7 + 7 * (depth + 1) = 7 + (7 + 7 * depth) by omega, Function.iterate_add_apply]
    obtain ⟨hi', hb'', hf'⟩ := gap_build_continue _ _ _ _ _ _ hi hb' (hsize depth (Nat.lt_succ_self _))
    exact ⟨hi', hb'', hf'.trans hf⟩

private theorem gap_build_exit (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hi : GapInputs s length base q u) (hb : GapBuild s q base depth)
    (hsize : length < 2 ^ depth) :
    arithmeticStep gapKernel s = {s with pc := 14} := by
  simp [arithmeticStep, gapKernel, hi.running, hb.pc, hb.stride, hi.length_reg, hsize.not_ge]

private structure GapScan (s : ArithmeticState) (q : ℝ) (base depth target : ℕ) : Prop where
  pc : s.pc = 14
  pointer : s.nr 47 = base + depth
  result_le : s.nr 42 ≤ target
  remaining : target - s.nr 42 < 2 ^ depth
  power : s.rr 42 = q ^ (s.nr 42)
  table : GapTable s q base depth

set_option maxHeartbeats 1000000 in
private theorem gap_scan_block (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hi : GapInputs s length base q u)
    (hs : GapScan s q base (depth + 1) (geometricGap q u length))
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    let c := s.nr 42 + 2 ^ depth
    ∃ t ≤ 11, let a := (arithmeticStep gapKernel)^[t] s
      GapInputs a length base q u ∧ a.pc = 14 ∧ a.nr 47 = base + depth ∧
        a.nm = s.nm ∧ a.rm = s.rm ∧
        (a.nr 42, a.rr 42) =
          (if c ≤ geometricGap q u length then (c, q ^ c) else (s.nr 42, q ^ (s.nr 42))) ∧
        GapFrame base a s := by
  let c := s.nr 42 + 2 ^ depth
  change ∃ t ≤ 11, let a := (arithmeticStep gapKernel)^[t] s
      GapInputs a length base q u ∧ a.pc = 14 ∧ a.nr 47 = base + depth ∧
        a.nm = s.nm ∧ a.rm = s.rm ∧
        (a.nr 42, a.rr 42) =
          (if c ≤ geometricGap q u length then (c, q ^ c) else (s.nr 42, q ^ (s.nr 42))) ∧
        GapFrame base a s
  have hp : ¬ base + (depth + 1) ≤ base := by omega
  have hptr : base + (depth + 1) - 1 = base + depth := by omega
  have hn := hs.table.natural depth (Nat.lt_succ_self _)
  have hr := hs.table.real depth (Nat.lt_succ_self _)
  have hc : s.nr 42 + 2 ^ depth = c := rfl
  have hrel := geometricGap_prefix q u length c hq hu
  have hfactor : q ^ (s.nr 42) * q ^ (2 ^ depth) = q ^ c := (pow_add ..).symm
  by_cases hlen : c ≤ length
  · by_cases hq' : q ^ c ≤ u
    · have hno : ¬ c ≤ geometricGap q u length := fun h => (not_lt_of_ge hq') (hrel.mp h).2
      refine ⟨8, by decide, ?_⟩
      simp [Function.iterate_succ_apply', arithmeticStep, gapKernel, hs.pc, hs.pointer,
        hi.running, hi.length_reg, hi.base_reg, hi.u_reg, hi.one_reg, hp, hptr, hn, hr, hc,
        hlen, hs.power, hfactor, hq', hno]
      constructor
      · constructor <;> simp [hi.length_reg, hi.base_reg, hi.q_reg, hi.u_reg, hi.zero_reg, hi.one_reg]
      · constructor
        · intro r hr
          simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 45 by omega,
            show r ≠ 46 by omega, show r ≠ 47 by omega]
        · intro r hr
          simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 43 by omega,
            show r ≠ 44 by omega]
        · exact fun _ _ => rfl
        · exact fun _ _ => rfl
    · have hyes := hrel.mpr ⟨hlen, lt_of_not_ge hq'⟩
      refine ⟨11, by decide, ?_⟩
      simp [Function.iterate_succ_apply', arithmeticStep, gapKernel, hs.pc, hs.pointer,
        hi.running, hi.length_reg, hi.base_reg, hi.u_reg, hi.zero_reg, hi.one_reg, hp, hptr, hn, hr,
        hc, hlen, hs.power, hfactor, hq', hyes]
      constructor
      · constructor <;> simp [hi.length_reg, hi.base_reg, hi.q_reg, hi.u_reg, hi.zero_reg, hi.one_reg]
      · constructor
        · intro r hr
          simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 45 by omega,
            show r ≠ 46 by omega, show r ≠ 47 by omega]
        · intro r hr
          simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 43 by omega,
            show r ≠ 44 by omega]
        · exact fun _ _ => rfl
        · exact fun _ _ => rfl
  · have hno : ¬ c ≤ geometricGap q u length := fun h => hlen (hrel.mp h).1
    refine ⟨5, by decide, ?_⟩
    simp [Function.iterate_succ_apply', arithmeticStep, gapKernel, hs.pc, hs.pointer,
      hi.running, hi.length_reg, hi.base_reg, hi.one_reg, hp, hptr, hn, hc, hlen, hs.power, hno]
    constructor
    · constructor <;> simp [hi.length_reg, hi.base_reg, hi.q_reg, hi.u_reg, hi.zero_reg, hi.one_reg]
    · constructor
      · intro r hr
        simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 45 by omega,
          show r ≠ 46 by omega, show r ≠ 47 by omega]
      · intro r hr
        simp [Function.update_apply, show r ≠ 42 by omega, show r ≠ 43 by omega,
          show r ≠ 44 by omega]
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl

private theorem gap_scan_continue (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hi : GapInputs s length base q u)
    (hs : GapScan s q base (depth + 1) (geometricGap q u length))
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ t ≤ 11, let a := (arithmeticStep gapKernel)^[t] s
      GapInputs a length base q u ∧ GapScan a q base depth (geometricGap q u length) ∧
        GapFrame base a s := by
  obtain ⟨t, ht, ha, hpc, hp, hn, hr, hpair, hf⟩ := gap_scan_block s length base depth q u hi hs hq hu
  let a := (arithmeticStep gapKernel)^[t] s
  let target := geometricGap q u length
  let c := s.nr 42 + 2 ^ depth
  change (a.nr 42, a.rr 42) = (if c ≤ target then (c, q ^ c) else (s.nr 42, q ^ (s.nr 42))) at hpair
  have hold : target - s.nr 42 < 2 * 2 ^ depth := by
    simpa [target, pow_succ, mul_comm] using hs.remaining
  have hle : s.nr 42 ≤ target := hs.result_le
  have hb : a.nr 42 ≤ target ∧ target - a.nr 42 < 2 ^ depth ∧ a.rr 42 = q ^ (a.nr 42) := by
    by_cases hc : c ≤ target
    · rw [if_pos hc, Prod.mk.injEq] at hpair
      rw [hpair.1, hpair.2]
      exact ⟨hc, by unfold c; omega, rfl⟩
    · rw [if_neg hc, Prod.mk.injEq] at hpair
      rw [hpair.1, hpair.2]
      exact ⟨hle, by unfold c at hc; omega, rfl⟩
  refine ⟨t, ht, ha, ⟨hpc, hp, hb.1, hb.2.1, hb.2.2, ⟨?_, ?_⟩⟩, hf⟩
  · intro i h
    rw [hn]
    exact hs.table.natural i (h.trans (Nat.lt_succ_self _))
  · intro i h
    rw [hr]
    exact hs.table.real i (h.trans (Nat.lt_succ_self _))

private theorem gap_scan_steps (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hi : GapInputs s length base q u)
    (hs : GapScan s q base depth (geometricGap q u length))
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ t ≤ 11 * depth + 1, let a := (arithmeticStep gapKernel)^[t] s
      GapInputs a length base q u ∧ a.pc = 25 ∧ a.nr 42 = geometricGap q u length ∧
        GapFrame base a s := by
  induction depth generalizing s with
  | zero =>
    have hp : s.nr 47 = base := by simpa using hs.pointer
    have he : arithmeticStep gapKernel s = {s with pc := 25} := by
      simp [arithmeticStep, gapKernel, hi.running, hs.pc, hp, hi.base_reg]
    refine ⟨1, by decide, ?_⟩
    rw [Function.iterate_one, he]
    have hl := hs.result_le
    have hr := hs.remaining
    simp only [pow_zero] at hr
    exact ⟨⟨hi.length_reg, hi.base_reg, hi.q_reg, hi.u_reg, hi.zero_reg, hi.one_reg, hi.running⟩,
      rfl, by change s.nr 42 = _; omega, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ depth ih =>
    obtain ⟨k,hk,hi',hs',hf⟩ := gap_scan_continue s length base depth q u hi hs hq hu
    obtain ⟨t,ht,ha,hpc,hout,hf'⟩ := ih _ hi' hs'
    refine ⟨t+k, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    exact ⟨ha, hpc, hout, hf'.trans hf⟩

theorem _root_.solution (s : ArithmeticState) (length base depth : ℕ) (q u : ℝ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 40 = length) (hb : s.nr 41 = base) (hq' : s.rr 40 = q) (hu' : s.rr 41 = u)
    (hsize : ∀ i < depth, 2 ^ i ≤ length) (hbound : length < 2 ^ depth)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ t ≤ 9 + 18 * depth, let a := (arithmeticStep gapKernel)^[t] s
      GapInputs a length base q u ∧ a.pc = 25 ∧ a.nr 42 = geometricGap q u length ∧
        GapFrame base a s := by
  let z := (arithmeticStep gapKernel)^[7 + 7 * depth] s
  obtain ⟨hi, hz, hf⟩ := gap_build_steps s length base depth q u hpc hh hl hb hq' hu' hsize
  have he : arithmeticStep gapKernel z = {z with pc := 14} :=
    gap_build_exit z length base depth q u hi hz hbound
  let a := {z with pc := 14}
  have hai : GapInputs a length base q u :=
    ⟨hi.length_reg, hi.base_reg, hi.q_reg, hi.u_reg, hi.zero_reg, hi.one_reg, hi.running⟩
  have hready : GapScan a q base depth (geometricGap q u length) := by
    refine ⟨rfl, hz.pointer, ?_, ?_, ?_, ⟨hz.table.natural, hz.table.real⟩⟩
    · change z.nr 42 ≤ _
      rw [hz.result]
      exact Nat.zero_le _
    · change geometricGap q u length - z.nr 42 < _
      rw [hz.result, Nat.sub_zero]
      exact (geometricGap_le_length q u length).trans_lt hbound
    · change z.rr 42 = q ^ (z.nr 42)
      rw [hz.power, hz.result, pow_zero]
  obtain ⟨t, ht, ha, haPC, hout, hf'⟩ := gap_scan_steps a length base depth q u hai hready hq hu
  refine ⟨t + (1 + (7 + 7 * depth)), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, he]
  exact ⟨ha, haPC, hout, hf'.trans
    (show GapFrame base a s from ⟨hf.natural_reg, hf.real_reg, hf.natural_mem, hf.real_mem⟩)⟩

end AdaptiveRefresh.Main.RAMImplementation

end


