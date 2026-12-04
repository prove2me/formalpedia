-- Prove2me | Definitions.hex_08.hex_ea.Def_OAI_HighLevelBridge
-- name    : OAI_HighLevelBridge
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T15:29:48.925267+00:00
-- url     : https://prove2.me/theorems/08ea69d6-d227-5e94-b26f-e4c9239a5778
-- title:
--   OAI near-square-root high-level specifications and worst-case equivalence
-- statement:
--   Ported from OpenAI's `NearSquareRoot/{Specification,Asymptotic,VisitedCells,UniformWorstCase}.lean`. Defines `UniformMultiplicationSpec` (one finite machine, one time majorant and one linear space bound uniform over all input lengths, with an arbitrary positive excess exponent), the equivalence between all-exponents bounds and a vanishing-exponent bound, uniqueness of halting traces, the finite set of visited tape cells, and the theorem `uniformMultiplicationSpec_iff_worstCase` converting the high-level spec to `UniformWorstCaseSpec` with the attained worst-case time.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, Theorem 1.1; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean, Apache 2.0

import Mathlib
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Filter
open scoped Topology
set_option maxHeartbeats 0

/-- One machine, uniform over input lengths and exponents. On two arbitrary positive-length
`n`-bit strings, its real tape execution halts with the full `2*n`-bit product. A single
time majorant covers all inputs and a single linear space bound covers every tape. -/
def UniformMultiplicationSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (T : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (T n : ℝ) ≤ C * (n : ℝ) * (1 + Real.log n) ^ ((1 : ℝ) / 2 + ε)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧
        z.length = 2 * n ∧ bitValue z = bitValue x * bitValue y ∧
        t ≤ T n ∧ VisitsAtMost m init t (S * n)

theorem tendsto_logScale : Tendsto logScale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- An eventual upper bound for each fixed positive excess exponent. -/
def AllEpsilonBounds (T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε)

/-- The upper bound with one excess exponent tending to zero. -/
def VanishingExponentBound (T : ℕ → ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (T n : ℝ) ≤ n * logScale n ^ ((1 : ℝ) / 2 + δ n)

/-- Half the available excess exponent absorbs the multiplicative constant. -/
theorem AllEpsilonBounds.eventually_le {T : ℕ → ℕ} (h : AllEpsilonBounds T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (T n : ℝ) ≤ n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨C, _, hC⟩ := h (ε / 2) hp
  have hpow : Tendsto (fun n => logScale n ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_logScale
  filter_upwards [hC, hpow.eventually_ge_atTop C,
    tendsto_logScale.eventually_gt_atTop 0] with n hn hCn hpos
  calc
    (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε / 2) := hn
    _ ≤ logScale n ^ (ε / 2) * n * logScale n ^ ((1 : ℝ) / 2 + ε / 2) := by
      gcongr
    _ = n * (logScale n ^ (ε / 2) * logScale n ^ ((1 : ℝ) / 2 + ε / 2)) := by ring
    _ = n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hpos]
      congr 2
      ring

theorem allEpsilonBounds_iff_vanishingExponentBound (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ VanishingExponentBound T := by
  constructor
  · intro h
    -- The positive part also works when the actual time is smaller than the
    -- leading square-root bound or even zero.
    let ratio (n : ℕ) : ℝ := max 1 ((T n : ℝ) / n)
    let δ (n : ℕ) : ℝ := max 0 (Real.logb (logScale n) (ratio n) - 1 / 2)
    have hratio (n : ℕ) : 0 < ratio n := zero_lt_one.trans_le (le_max_left ..)
    refine ⟨δ, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      exact .of_forall fun n => ha.trans_le (le_max_left ..)
    · intro ε hε
      have hp := half_pos hε
      filter_upwards [h.eventually_le hp, tendsto_logScale.eventually_gt_atTop 1,
        eventually_gt_atTop (0 : ℕ)] with n hT hb hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : Real.logb (logScale n) (ratio n) ≤ 1 / 2 + ε / 2 := by
        apply (Real.logb_le_iff_le_rpow hb (hratio n)).mpr
        refine max_le (Real.one_le_rpow hb.le (by linarith)) ?_
        exact (div_le_iff₀ hn').mpr (by simpa [mul_comm] using hT)
      change max 0 (Real.logb (logScale n) (ratio n) - 1 / 2) < ε
      exact max_lt hε (by linarith)
    · filter_upwards [tendsto_logScale.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℕ)]
        with n hb hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : Real.logb (logScale n) (ratio n) ≤ 1 / 2 + δ n := by
        have := le_max_right 0 (Real.logb (logScale n) (ratio n) - 1 / 2)
        dsimp only [δ]
        linarith
      have hquot := (le_max_right 1 ((T n : ℝ) / n)).trans
        ((Real.logb_le_iff_le_rpow hb (hratio n)).mp hlog)
      simpa [mul_comm] using (div_le_iff₀ hn').mp hquot
  · rintro ⟨δ, hδ, hT⟩ ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hT, hδ.eventually_le_const hε, tendsto_logScale.eventually_ge_atTop 1]
      with n hn hδn hb
    rw [one_mul]
    exact hn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (Nat.cast_nonneg _))

/-- Candidate index `j` gives excess exponent `1/(j+2)` for the same step count. -/
theorem allEpsilonBounds_of_indexed {T : ℕ → ℕ}
    (h : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + 1 / (j + 2 : ℝ))) :
    AllEpsilonBounds T := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hpos, hC⟩ := h j
  refine ⟨C, hpos, ?_⟩
  have hsmall : 1 / (j + 2 : ℝ) ≤ 1 / (j + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  filter_upwards [hC, tendsto_logScale.eventually_ge_atTop 1] with n hn hb
  exact hn.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity))

/-- Compare the binary ceiling logarithm used in the P192 machine accounting
with the positive logarithmic scale in the asymptotic statement. -/
theorem clog_le_logScale {n : ℕ} (hn : 0 < n) :
    (max 1 (Nat.clog 2 n) : ℕ) ≤ (1 + (Real.log 2)⁻¹) * logScale n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  have h2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := (2 : ℝ)) (by norm_num) hn')).le
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · unfold logScale
    nlinarith [mul_nonneg h2 hlog]
  · rw [← Real.natCeil_logb_natCast]
    norm_num only [Nat.cast_ofNat] at *
    refine hceil.trans ?_
    unfold logScale Real.logb
    rw [div_eq_mul_inv]
    nlinarith

/-- Upper bounds proved with a binary ceiling logarithm imply the real-log
bounds, with the change of base included in each exponent's constant. -/
theorem allEpsilonBounds_of_clog {T : ℕ → ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (T n : ℝ) ≤ C * n * (max 1 (Nat.clog 2 n) : ℕ) ^ ((1 : ℝ) / 2 + ε)) :
    AllEpsilonBounds T := by
  intro ε hε
  obtain ⟨C, hC, hT⟩ := h ε hε
  let K := 1 + (Real.log 2)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  let a := (1 : ℝ) / 2 + ε
  have ha : 0 ≤ a := by dsimp [a]; linarith
  refine ⟨C * K ^ a, by positivity, ?_⟩
  filter_upwards [hT, eventually_gt_atTop (0 : ℕ), tendsto_logScale.eventually_ge_atTop 0]
      with n hn hnpos hb
  calc
    (T n : ℝ) ≤ C * n * (max 1 (Nat.clog 2 n) : ℕ) ^ a := hn
    _ ≤ C * n * (K * logScale n) ^ a :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (clog_le_logScale hnpos) ha) (by positivity)
    _ = C * K ^ a * n * logScale n ^ a := by rw [Real.mul_rpow hK.le hb]; ring

/-- At a fixed nonnegative exponent, one larger constant covers every positive
width. The original natural clock is kept for the finitely many short inputs. -/
theorem fixedExponentBound_forall_pos {T : ℕ → ℕ} {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ K * n * logScale n ^ γ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hT
  let M : ℕ := ∑ i ∈ Finset.range N, T i
  refine ⟨max C M, hC.trans_le (le_max_left ..), ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ logScale n := by
    unfold logScale
    linarith [Real.log_nonneg hn']
  have hpow : 1 ≤ logScale n ^ γ :=
    Real.one_le_rpow hb hγ
  by_cases hl : N ≤ n
  · exact (hN n hl).trans (by gcongr; exact le_max_left ..)
  · have hm : T n ≤ M := Finset.single_le_sum (f := T)
        (fun i _ => Nat.zero_le (T i)) (Finset.mem_range.mpr (by omega : n < N))
    have hbound : (T n : ℝ) ≤ max C (M : ℝ) :=
      (show (T n : ℝ) ≤ M by exact_mod_cast hm).trans (le_max_right ..)
    calc
      (T n : ℝ) ≤ max C (M : ℝ) := hbound
      _ = max C (M : ℝ) * 1 * 1 := by ring
      _ ≤ max C (M : ℝ) * n * logScale n ^ γ := by gcongr

/-- For natural step counts, the constant can cover every positive input length. -/
theorem allEpsilonBounds_iff_forall_pos (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact fixedExponentBound_forall_pos (by linarith) hC hT
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact ⟨C, hC, (eventually_gt_atTop 0).mono hT⟩

theorem trace_endpoint_unique {X : Type*} {step : X → Option X}
    {x y z : X} {n : ℕ} (hy : Trace step x n y) (hz : Trace step x n z) : y = z := by
  suffices h : ∀ m w, Trace step x m w → n = m → y = w from h n z hz rfl
  clear hz z
  induction hy with
  | nil x =>
    intro m w hw he
    cases hw with
    | nil => rfl
    | cons => omega
  | @cons x a y n hxa _ ih =>
    intro m w hw he
    cases hw with
    | nil => omega
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      exact ih k w hb (by omega)

/-- Two halting traces from the same start must take the same time and have the same endpoint. -/
theorem halting_trace_unique {X : Type*} {step : X → Option X} {x y z : X}
    {n m : ℕ} (hy : Trace step x n y) (halt_y : step y = none)
    (hz : Trace step x m z) (halt_z : step z = none) : n = m ∧ y = z := by
  induction hy generalizing m z with
  | nil x =>
    cases hz with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ => rw [halt_y] at h; contradiction
  | @cons x a y n hxa _ ih =>
    cases hz with
    | nil => rw [halt_z] at hxa; contradiction
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      obtain ⟨rfl, rfl⟩ := ih halt_y hb halt_z
      exact ⟨rfl, rfl⟩

variable {A Q I : Type}

/-- The set of physical cells reached by any head in the first `steps` transitions,
including the positions before the first transition and after the last. -/
def visitedCells (m : TM.Rule A Q I) (init : TM.Config A Q I) (steps : ℕ) : Set (I × ℤ) :=
  {p | ∃ u ≤ steps, ∃ c, Trace (TM.advance m) init u c ∧ (c.tape p.1).pos = p.2}

theorem visitedCells_finite [Finite I] (m : TM.Rule A Q I) (init : TM.Config A Q I)
    (steps : ℕ) : (visitedCells m init steps).Finite := by
  classical
  let endpoint (u : Fin (steps + 1)) : TM.Config A Q I :=
    if h : ∃ c, Trace (TM.advance m) init u.val c then h.choose else init
  let position (p : Fin (steps + 1) × I) : I × ℤ := (p.2, ((endpoint p.1).tape p.2).pos)
  apply (Set.finite_range position).subset
  rintro ⟨i, address⟩ ⟨u, hu, c, hc, hp⟩
  let v : Fin (steps + 1) := ⟨u, by omega⟩
  have h : ∃ d, Trace (TM.advance m) init v.val d := ⟨c, hc⟩
  have he : endpoint v = c := by
    dsimp only [endpoint]
    rw [dif_pos h]
    exact trace_endpoint_unique h.choose_spec hc
  exact ⟨(v, i), by simpa [position, he] using hp⟩

/-- The finite-cover specification is exactly a bound on the cardinality of the
set of visited tape/address pairs. -/
theorem visitsAtMost_iff_ncard [Finite I] (m : TM.Rule A Q I) (init : TM.Config A Q I)
    (steps cells : ℕ) : VisitsAtMost m init steps cells ↔
      (visitedCells m init steps).ncard ≤ cells := by
  classical
  constructor
  · rintro ⟨cover, hcard, h⟩
    have hsub : visitedCells m init steps ⊆ ↑cover := by
      rintro ⟨i, address⟩ ⟨u, hu, c, hc, hp⟩
      change (c.tape i).pos = address at hp
      subst address
      exact h u hu c hc i
    exact (Set.ncard_le_ncard hsub cover.finite_toSet).trans
      (by simpa only [Set.ncard_coe_finset] using hcard)
  · intro h
    have hf := visitedCells_finite m init steps
    refine ⟨hf.toFinset, ?_, ?_⟩
    · rwa [← Set.ncard_eq_toFinset_card _ hf]
    · intro u hu c hc i
      exact hf.mem_toFinset.mpr ⟨u, hu, c, hc, rfl⟩

variable [Fintype I] {m : TM.Rule A Q I} {init : TM.Config A Q I}
  {steps : ℕ}

/-- A separate interval on each tape suffices. The space charge is the sum of the
interval lengths, including both endpoints, regardless of how often a head moves. -/
theorem visitsAtMost_of_tape_fences (lo hi : I → ℤ)
    (hpos : ∀ u ≤ steps, ∀ c : TM.Config A Q I, Trace (TM.advance m) init u c →
      ∀ i : I, lo i ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ hi i) :
    VisitsAtMost m init steps (∑ i : I, (hi i + 1 - lo i).toNat) := by
  classical
  let cells (i : I) := (Finset.Icc (lo i) (hi i)).map (Function.Embedding.sectR i ℤ)
  refine ⟨Finset.univ.biUnion cells, ?_, ?_⟩
  · simpa [cells, Int.card_Icc] using
      (Finset.card_biUnion_le (s := Finset.univ) (t := cells))
  · intro u hu c hc i
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_map.mpr ⟨(c.tape i).pos, Finset.mem_Icc.mpr (hpos u hu c hc i), rfl⟩⟩

/-- Common endmarks give a tape-count times interval-length bound. -/
theorem visitsAtMost_of_common_fence (lo hi : ℤ)
    (hpos : ∀ u ≤ steps, ∀ c : TM.Config A Q I, Trace (TM.advance m) init u c →
      ∀ i : I, lo ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ hi) :
    VisitsAtMost m init steps (Fintype.card I * (hi + 1 - lo).toNat) := by
  simpa using visitsAtMost_of_tape_fences (fun _ => lo) (fun _ => hi) hpos

/-- For positive input length, symmetric fences of radius `R * n` have an absolute
space constant depending only on the fixed tape count and `R`. -/
theorem visitsAtMost_of_linear_fence (R n : ℕ) (hn : 0 < n)
    (hpos : ∀ u ≤ steps, ∀ c : TM.Config A Q I, Trace (TM.advance m) init u c →
      ∀ i : I, -((R * n : ℕ) : ℤ) ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ (R * n : ℕ)) :
    VisitsAtMost m init steps ((Fintype.card I * (2 * R + 1)) * n) := by
  obtain ⟨s, hs, hc⟩ := visitsAtMost_of_common_fence _ _ hpos
  refine ⟨s, hs.trans ?_, hc⟩
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

private theorem attained {E : ℕ → Set ℕ} {T : ℕ → ℕ}
    (someTime : ∀ n, 0 < n → (E n).Nonempty)
    (bound : ∀ n, 0 < n → ∀ t ∈ E n, t ≤ T n) :
    ∃ W : ℕ → ℕ, (∀ n, W n ≤ T n) ∧ ∀ n, 0 < n → IsGreatest (E n) (W n) := by
  classical
  let L n := (Finset.range (T n+1)).filter (fun t => t ∈ E n)
  let W n := if h : (L n).Nonempty then (L n).max' h else 0
  have mem {t n : ℕ} (hn : 0 < n) : t ∈ L n ↔ t ∈ E n := by
    simp only [L,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun ht => ⟨Nat.lt_succ_of_le (bound n hn t ht),ht⟩⟩
  have top {n : ℕ} (hn : 0 < n) : IsGreatest (E n) (W n) := by
    obtain ⟨t,ht⟩ := someTime n hn
    have pos : (L n).Nonempty := ⟨t,(mem hn).2 ht⟩
    simp only [W,pos,↓reduceDIte]
    exact ⟨(mem hn).1 (Finset.max'_mem _ _),fun t ht => Finset.le_max' _ _ ((mem hn).2 ht)⟩
  refine ⟨W,?_,fun _ hn => top hn⟩
  intro n
  by_cases h : (L n).Nonempty
  · have m := Finset.max'_mem (L n) h
    simp only [L,Finset.mem_filter,Finset.mem_range] at m
    simp only [W,h,↓reduceDIte]
    exact Nat.le_of_lt_succ m.1
  · simp [W,h]

/-- Manuscript form of `thm:uniform-main`: equivalence of the all-exponents
and attained-worst-case specifications. -/
theorem uniformMultiplicationSpec_iff_worstCase : UniformMultiplicationSpec ↔ UniformWorstCaseSpec := by
  constructor
  · rintro ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,T,S,hinj,hs,hsep,ht,run⟩
    let E := haltingTimes m (initialConfig start inp bit sep blank)
    have inhabited (n : ℕ) (hn : 0 < n) : (E n).Nonempty := by
      let x := List.replicate n false
      have hx : x.length = n := List.length_replicate
      obtain ⟨t,c,_,r,h,_⟩ := run n hn x x hx hx
      exact ⟨t,x,x,hx,hx,c,r,h⟩
    have bound n (hn : 0 < n) : ∀ t ∈ E n, t ≤ T n := by
      rintro t ⟨x,y,hx,hy,c,r,hc⟩
      obtain ⟨t',c',_,r',hc',_,_,_,le,_⟩ := run n hn x y hx hy
      exact (halting_trace_unique r hc r' hc').1 ▸ le
    obtain ⟨W,le,top⟩ := attained inhabited bound
    obtain ⟨δ,lim,eq⟩ := (allEpsilonBounds_iff_vanishingExponentBound T).mp
      ((allEpsilonBounds_iff_forall_pos T).mpr ht)
    refine ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,W,S,hinj,hs,hsep,⟨δ,lim,?_⟩,top,?_⟩
    · filter_upwards [eq] with n h
      exact (Nat.cast_le.mpr (le n)).trans h
    · intro n hn x y hx hy
      obtain ⟨t,c,z,r,h,word,len,value,_,space⟩ := run n hn x y hx hy
      exact ⟨t,c,z,r,h,word,len,value,space⟩
  · rintro ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,W,S,hinj,hs,hsep,hδ,top,run⟩
    refine ⟨A,Q,I,hA,hQ,hI,bit,sep,blank,inp,out,start,m,W,S,hinj,hs,hsep,
      (allEpsilonBounds_iff_forall_pos W).mp ((allEpsilonBounds_iff_vanishingExponentBound W).mpr hδ),?_⟩
    intro n hn x y hx hy
    obtain ⟨t,c,z,r,h,word,len,value,space⟩ := run n hn x y hx hy
    exact ⟨t,c,z,r,h,word,len,value,(top n hn).2 ⟨x,y,hx,hy,c,r,h⟩,space⟩

end NearSquareRoot
end Computability
end OAI


