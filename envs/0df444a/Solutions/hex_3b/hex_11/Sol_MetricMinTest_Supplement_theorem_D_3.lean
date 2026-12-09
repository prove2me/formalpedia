-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_D_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T23:03:13.996666+00:00
-- url     : https://prove2.me/submissions/e69d9eef-1374-4609-ba93-121bfaf25a9d

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Theorems.hex_7b.hex_47.Thm_MetricMinTest_Supplement_theorem_D_2
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_b4.hex_be.Def_MetricMinTest_Supplement_twoPhase
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Order.Monotone.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_3d.hex_9a.Def_MetricMinTest_Supplement_randBall
import Mathlib.Probability.Independence.Integration

/- ExactStopProof -/
section
namespace MetricMinTest.Supplement

abbrev Test (ι : Type) := ι × ℝ × ℝ × ℝ × ℕ
def testBudget {ι : Type} (tests : List (Test ι)) : ℕ :=
  (tests.map (fun q => q.2.2.2.2)).sum

theorem seqStatus_terminal_of_budget {ι : Type} (tests : List (Test ι)) (xs : List ℝ)
    (hlen : testBudget tests ≤ xs.length) :
    ∃ b, seqStatus tests xs = Sum.inr b := by
  induction tests generalizing xs with
  | nil => exact ⟨true, rfl⟩
  | cons q qs ih =>
    rcases q with ⟨j,a,eta,beta,N⟩
    change N + testBudget qs ≤ xs.length at hlen
    rw [seqStatus]
    split
    · rename_i n hn
      have hm := List.mem_of_find?_eq_some hn
      have hnN : n ≤ N := by
        have h := List.mem_range'_1.mp hm
        omega
      exact ih (xs.drop n) (by simp only [List.length_drop]; omega)
    · rw [if_pos (by omega : N ≤ xs.length)]
      exact ⟨false,rfl⟩

/-- If no history up to time n has stopped, a query is appended at every step. -/
theorem hist_length_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (n : ℕ) :
    (T.hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tester.hist]
    split
    · rename_i h
      exact (alive n h).elim
    · simp [ih]

theorem hist_take_if_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (alive : ∀ n, T.next ξ (T.hist ξ ω n) ≠ none) (k b : ℕ) :
    (T.hist ξ ω (k+b)).take k = T.hist ξ ω k := by
  induction b with
  | zero => simp [hist_length_if_no_stop T ξ ω alive k]
  | succ b ih =>
    rw [Nat.add_succ, Tester.hist]
    split
    · exact ih
    · rw [List.take_append_of_le_length (by rw [hist_length_if_no_stop T ξ ω alive]; omega)]
      exact ih

/-- Any exact tester with a fixed screening prefix and then a finite sequence of
bounded one-stream clean-up tests stops on every table, regardless of observation law. -/
theorem screening_then_cleanup_stops {ι : Type} [DecidableEq ι] (T : Tester ι)
    (T1 : ℕ) (tests : List (ι × ℝ) → List (Test ι))
    (rule : ∀ ξ h, T1 ≤ h.length →
      T.next ξ h =
        (seqStatus (tests (h.take T1)) ((h.drop T1).map Prod.snd)).elim some (fun _ => none))
    (ξ : T.Ξ) (ω : ι → ℕ → ℝ) :
    T.stopTime ξ ω ≠ ⊤ := by
  intro ht
  have alive (n : ℕ) : T.next ξ (T.hist ξ ω n) ≠ none := by
    intro hn
    have hh : T.stopTime ξ ω ≤ (n : ℕ∞) :=
      iInf_le_of_le n (iInf_le_of_le hn le_rfl)
    rw [ht] at hh
    exact (ENat.natCast_lt_top n).not_ge hh
  let B := testBudget (tests (T.hist ξ ω T1))
  let h := T.hist ξ ω (T1+B)
  have hlen : h.length = T1+B := hist_length_if_no_stop T ξ ω alive _
  have hp : h.take T1 = T.hist ξ ω T1 := hist_take_if_no_stop T ξ ω alive T1 B
  have hB : testBudget (tests (h.take T1)) ≤ ((h.drop T1).map Prod.snd).length := by
    rw [hp, List.length_map, List.length_drop, hlen]
    change B ≤ T1 + B - T1
    omega
  obtain ⟨b,hb⟩ := seqStatus_terminal_of_budget _ _ hB
  have hn := rule ξ h (by omega)
  rw [hb] at hn
  exact alive (T1+B) hn

end MetricMinTest.Supplement
end

/- ExactBlockIndependence -/
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- Two measurable events computed from disjoint coordinate sets of a family of
independent coordinates have exactly the product probability. The sets need not
be finite, which accommodates an entire, not-yet-consumed stream suffix. -/
theorem coordinate_blocks_event_product {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : I → Type} [∀ i, MeasurableSpace (Y i)] (X : ∀ i, Ω → Y i)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S R : Set I) (hd : Disjoint S R)
    (A : Set (∀ i : S, Y i.1)) (B : Set (∀ i : R, Y i.1)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let E := (fun o (i : S) => X i.1 o) ⁻¹' A
    let F := (fun o (i : R) => X i.1 o) ⁻¹' B
    μ (E ∩ F) = μ E * μ F := by
  let m (i : I) := MeasurableSpace.comap (X i) inferInstance
  have hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) :=
    fun i => measurable_iff_comap_le.mp (hX i)
  have hind := indep_iSup_of_disjoint hm hi hd
  have hcoord (U : Set I) :
      @Measurable Ω (∀ i : U, Y i.1) (⨆ i ∈ U, m i) inferInstance (fun o i => X i.1 o) := by
    let : MeasurableSpace Ω := ⨆ i ∈ U, m i
    exact measurable_pi_lambda _ (fun i => measurable_iff_comap_le.mpr
      (le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)))
  exact (hind.indepSet_of_measurableSet ((hcoord S) hA) ((hcoord R) hB)).measure_inter_eq_mul

end MetricMinTest.Supplement
end

/- ExactIIDTail -/
section
open MeasureTheory MeasurableEquiv

namespace MetricMinTest.Supplement

/-- Deleting any deterministic number of coordinates from an iid stream leaves
its law unchanged. Combined with the separate gate lemma this avoids treating an
arbitrary data-dependent shift as independent. -/
theorem iid_tail_map {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun xs (t : ℕ) => xs (m+t)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  let f : ℕ → ℕ := fun t => m+t
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    omega
  let S := Set.range f
  let e : ℕ ≃ S := Equiv.ofInjective f hf
  let g : (S → E) → (ℕ → E) := piCongrLeft (fun _ : ℕ => E) e.symm
  have hfun : (fun (xs : ℕ → E) (t : ℕ) => xs (m+t)) = g ∘ (S.domRestrict : (ℕ → E) → (S → E)) := by
    funext xs t
    change xs (m+t) = piCongrLeft (fun _ : ℕ => E) e.symm (S.domRestrict xs) t
    have hh := piCongrLeft_apply_apply (β := fun _ : ℕ => E) e.symm (S.domRestrict xs) (e t)
    rw [e.symm_apply_apply] at hh
    exact hh.symm
  rw [hfun, ← Measure.map_map (piCongrLeft (fun _ : ℕ => E) e.symm).measurable (by fun_prop),
    Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) e.symm

/-- Hitting a fixed statistical boundary at some finite observation count is a
measurable event of that stream. -/
theorem stream_crossing_measurable (η a β : ℝ) :
    MeasurableSet {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  classical
  have he : {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} =
      ⋃ n : ℕ, {xs : ℕ → ℝ | 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by ext; simp
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : 1 ≤ n
  · have hm : Measurable (fun xs => oneStreamStat η a xs n) := by
      unfold oneStreamStat
      fun_prop
    simpa only [hn, true_and] using measurableSet_le measurable_const hm
  · simp [hn]

/-- The probability of crossing the bound at a fixed offset is exactly the same
as at offset zero, including the event of ever crossing. -/
theorem iid_tail_crossing_measure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) (η a β : ℝ) :
    Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a (fun t => xs (m+t)) n} =
      Measure.infinitePi (fun _ : ℕ => ν)
        {xs : ℕ → ℝ | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n} := by
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun xs t => xs (m+t)
  let A : Set (ℕ → ℝ) := {xs | ∃ n : ℕ, 1 ≤ n ∧ β ≤ oneStreamStat η a xs n}
  change Measure.infinitePi (fun _ : ℕ => ν) (f ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun t => measurable_pi_apply (m+t)))
    (stream_crossing_measurable η a β), iid_tail_map]

end MetricMinTest.Supplement
end

/- ExactFreshStream -/
section
namespace MetricMinTest

/-- At each recorded query, the returned observation uses precisely the next
coordinate of the stream with that query's label. Stopped runs may be padded in
the recursion but do not append any further observations. -/
theorem hist_coordinate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    let j := h[k].1
    h[k].2 = ω j ((h.take k).countP (fun p => decide (p.1 = j))) := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simp
        rfl

end MetricMinTest
end

/- ExactStreamMask -/
section
namespace MetricMinTest

/-- Changing a stream at or after coordinate m cannot change a history that has
consumed only its first m entries. This identifies the consumed prefix on which an
adaptive selection is allowed to depend. -/
theorem hist_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      have hpre : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m := by
        simpa only [Tester.hist, hq] using hbudget
      have hh := ih hpre
      simp only [Tester.hist, ← hh, hq]
    | some i =>
      have hcount :
          (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) + (if i = j then 1 else 0) ≤ m := by
        simpa only [Tester.hist, hq, List.countP_append, List.countP_cons, List.countP_nil,
          zero_add, decide_eq_true_eq] using hbudget
      have hh := ih (by omega)
      have hi : i ≠ j ∨ (T.hist ξ ω n).countP (fun p => decide (p.1 = i)) < m := by
        by_cases hij : i = j
        · subst i
          right
          simpa using hcount
        · exact Or.inl hij
      simp only [Tester.hist, ← hh, hq, agree i _ hi]

/-- At the instant before querying a stream's coordinate m, both the history and
the action are fixed without looking at coordinate m or later in that stream. -/
theorem next_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.next ξ (T.hist ξ ω n) = T.next ξ (T.hist ξ ω' n) :=
  congrArg (T.next ξ) (hist_eq_of_masked_stream T ξ ω ω' j m n agree hbudget)

end MetricMinTest
end

/- ExactCleanupGate -/
section
namespace MetricMinTest

/-- Raw count of observations consumed from a named stream. -/
def streamCount {ι : Type} [DecidableEq ι] (j : ι) (h : List (ι × ℝ)) : ℕ :=
  h.countP (fun p => decide (p.1 = j))

theorem hist_streamCount_mono {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) :
    Monotone (fun n => streamCount j (T.hist ξ ω n)) := by
  apply monotone_nat_of_le_succ
  intro n
  cases hq : T.next ξ (T.hist ξ ω n) with
  | none => simp [Tester.hist, hq]
  | some i => simp [Tester.hist, hq, streamCount, List.countP_cons]

/-- First query of j after the screening phase starts cleanup of j. The gate
records how much of stream j was already consumed before making that query. -/
def cleanupGate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) : Prop :=
  ∃ n, start ≤ n ∧ T.next ξ (T.hist ξ ω n) = some j ∧
    streamCount j (T.hist ξ ω n) = m ∧
    ∀ k, start ≤ k → k < n → T.next ξ (T.hist ξ ω k) ≠ some j

theorem cleanupGate_offset_unique {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m m' : ℕ)
    (h : cleanupGate T ξ ω j start m) (h' : cleanupGate T ξ ω j start m') :
    m = m' := by
  obtain ⟨n,hs,hq,hc,hfirst⟩ := h
  obtain ⟨n',hs',hq',hc',hfirst'⟩ := h'
  have hn : n = n' := by
    rcases lt_trichotomy n n' with hlt | he | hgt
    · exact (hfirst' _ hs hlt hq).elim
    · exact he
    · exact (hfirst _ hs' hgt hq').elim
  subst n'
  exact hc.symm.trans hc'

theorem cleanupGate_congr_mask {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (start m : ℕ)
    (hagree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c) :
    cleanupGate T ξ ω j start m ↔ cleanupGate T ξ ω' j start m := by
  have move (v v' : ι → ℕ → ℝ)
      (ha : ∀ i c, i ≠ j ∨ c < m → v i c = v' i c)
      (h : cleanupGate T ξ v j start m) : cleanupGate T ξ v' j start m := by
    obtain ⟨n,hs,hq,hc,hfirst⟩ := h
    have hh (k : ℕ) (hk : k ≤ n) : T.hist ξ v k = T.hist ξ v' k := by
      apply hist_eq_of_masked_stream T ξ v v' j m k ha
      change streamCount j (T.hist ξ v k) ≤ m
      rw [← hc]
      exact hist_streamCount_mono T ξ v j hk
    refine ⟨n,hs,?_,?_,?_⟩
    · rwa [← hh n le_rfl]
    · rwa [← hh n le_rfl]
    · intro k hsk hk
      rw [← hh k hk.le]
      exact hfirst k hsk hk
  exact ⟨move ω ω' hagree, move ω' ω (fun i c hc => (hagree i c hc).symm)⟩

/-- The gate can be computed with the unconsumed suffix overwritten, a direct
factorization through the coordinates outside that suffix. -/
theorem cleanupGate_erase_suffix {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (j : ι) (start m : ℕ) :
    cleanupGate T ξ ω j start m ↔
      cleanupGate T ξ (fun i c => if i = j ∧ m ≤ c then 0 else ω i c) j start m := by
  apply cleanupGate_congr_mask
  intro i c hi
  rw [if_neg]
  rintro ⟨hij,hmc⟩
  rcases hi with hne | hlt
  · exact hne hij
  · omega

end MetricMinTest
end

/- ExactFixedPaths -/
section
namespace MetricMinTest

/-- Replay an already specified path of actions, newest first. A stop action
leaves the recorded history unchanged. -/
def fixedHistory {ι : Type} [DecidableEq ι] (ω : ι → ℕ → ℝ) :
    List (Option ι) → List (ι × ℝ)
  | [] => []
  | none :: qs => fixedHistory ω qs
  | some j :: qs =>
    let h := fixedHistory ω qs
    h ++ [(j, ω j (streamCount j h))]

def conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) : List (Option ι) → Prop
  | [] => True
  | q :: qs => T.next ξ (fixedHistory ω qs) = q ∧ conforms T ξ ω qs

theorem hist_of_conforms {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (qs : List (Option ι)) (hc : conforms T ξ ω qs) :
    T.hist ξ ω qs.length = fixedHistory ω qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,hr⟩ := hc
    rw [List.length_cons, Tester.hist, ih hr, hq]
    cases q <;> rfl

theorem conforms_exists {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ∃ qs : List (Option ι), qs.length = n ∧ conforms T ξ ω qs := by
  induction n with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    obtain ⟨qs,hq,hc⟩ := ih
    refine ⟨T.next ξ (fixedHistory ω qs) :: qs, by simp [hq], rfl,hc⟩

abbrev Tape (ι : Type) := ι → ℕ → ℝ

/-- It is enough to check measurability on each deterministic path; the list of
length-n paths of countable labels is countable. -/
theorem hist_event_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (P : T.Ξ → Tape ι → List (ι × ℝ) → Prop)
    (hP : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | P p.1 p.2 (fixedHistory p.2 qs)})
    (n : ℕ) : MeasurableSet {p : T.Ξ × Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} := by
  have hc : ∀ qs : List (Option ι), MeasurableSet {p : T.Ξ × Tape ι | conforms T p.1 p.2 qs} := by
    intro qs
    induction qs with
    | nil => simp [conforms]
    | cons q qs ih => exact (hnext qs q).inter ih
  have he : {p : T.Ξ × Tape ι | P p.1 p.2 (T.hist p.1 p.2 n)} =
      ⋃ qs : List (Option ι), {p : T.Ξ × Tape ι |
        qs.length = n ∧ conforms T p.1 p.2 qs ∧ P p.1 p.2 (fixedHistory p.2 qs)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨qs,hl,hc'⟩ := conforms_exists T p.1 p.2 n
      refine ⟨qs,hl,hc',?_⟩
      rwa [← hist_of_conforms T p.1 p.2 qs hc', hl]
    · rintro ⟨qs,hl,hc',hp⟩
      rwa [← hl, hist_of_conforms T p.1 p.2 qs hc']
  rw [he]
  refine MeasurableSet.iUnion (fun qs => ?_)
  exact ((MeasurableSet.const _)).inter ((hc qs).inter (hP qs))

theorem fixedHistory_labels {ι : Type} [DecidableEq ι] (ω ω' : Tape ι)
    (qs : List (Option ι)) :
    (fixedHistory ω qs).map Prod.fst = (fixedHistory ω' qs).map Prod.fst := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j => simpa [fixedHistory] using congrArg (· ++ [j]) ih

theorem fixedHistory_count_const {ι : Type} [DecidableEq ι] (j : ι)
    (ω ω' : Tape ι) (qs : List (Option ι)) :
    streamCount j (fixedHistory ω qs) = streamCount j (fixedHistory ω' qs) := by
  simpa [streamCount, List.countP_map, Function.comp_def] using
    congrArg (List.countP (fun i => decide (i = j))) (fixedHistory_labels ω ω' qs)

end MetricMinTest
end

/- ExactMeasurableGates -/
section
namespace MetricMinTest

theorem cleanupGate_measurable_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (j : ι) (start m : ℕ) :
    MeasurableSet {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} := by
  have hn (k : ℕ) : MeasurableSet {p : T.Ξ × Tape ι |
      T.next p.1 (T.hist p.1 p.2 k) = some j} :=
    hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = some j)
      (fun qs => hnext qs (some j)) k
  have hc (k : ℕ) : MeasurableSet {p : T.Ξ × Tape ι |
      streamCount j (T.hist p.1 p.2 k) = m} := by
    apply hist_event_measurable_of_fixed_paths T hnext (fun _ _ h => streamCount j h = m) _ k
    intro qs
    have he : {p : T.Ξ × Tape ι | streamCount j (fixedHistory p.2 qs) = m} =
        { _p : T.Ξ × Tape ι | streamCount j (fixedHistory (fun _ _ => 0) qs) = m} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [fixedHistory_count_const j p.2 (fun _ _ => 0) qs]
    rw [he]
    exact (MeasurableSet.const _)
  have he : {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} =
      ⋃ n : ℕ, { _p : T.Ξ × Tape ι | start ≤ n} ∩
        {p | T.next p.1 (T.hist p.1 p.2 n) = some j} ∩
        {p | streamCount j (T.hist p.1 p.2 n) = m} ∩
        (⋂ k : ℕ, {p : T.Ξ × Tape ι |
          start ≤ k → k < n → T.next p.1 (T.hist p.1 p.2 k) ≠ some j}) := by
    ext p
    simp only [cleanupGate, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨n,hs,hq,hc',hf⟩
      exact ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
    · rintro ⟨n,⟨⟨hs,hq⟩,hc'⟩,hf⟩
      exact ⟨n,hs,hq,hc',hf⟩
  rw [he]
  refine MeasurableSet.iUnion (fun n => (((MeasurableSet.const _).inter (hn n)).inter (hc n)).inter ?_)
  apply MeasurableSet.iInter
  intro k
  by_cases hb : start ≤ k ∧ k < n
  · simp only [hb.1, hb.2, true_implies]
    exact (hn k).compl
  · have hh : {p : T.Ξ × Tape ι | start ≤ k → k < n →
        T.next p.1 (T.hist p.1 p.2 k) ≠ some j} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun ha hb' => (hb ⟨ha,hb'⟩).elim
    rw [hh]
    exact MeasurableSet.univ

theorem measurable_terminal_decision_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q})
    (haccept : ∀ qs : List (Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true}) :
    MeasurableSet {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  have he : {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι | T.next p.1 (T.hist p.1 p.2 n) = none ∧
         T.accept p.1 (T.hist p.1 p.2 n) = true} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion (fun n => hist_event_measurable_of_fixed_paths T hnext
    (fun ξ _ h => T.next ξ h = none ∧ T.accept ξ h = true)
    (fun qs => (hnext qs none).inter (haccept qs)) n)

end MetricMinTest
end

/- ExactFixedSlotMeasurable -/
section
namespace MetricMinTest

/-- All sample addresses in a fixed path are constants, regardless of data. -/
def fixedSlots {ι : Type} [DecidableEq ι] : List (Option ι) → List (ι × ℕ)
  | [] => []
  | none :: qs => fixedSlots qs
  | some j :: qs =>
    fixedSlots qs ++ [(j, streamCount j (fixedHistory (fun _ _ => 0) qs))]

theorem fixedHistory_slots {ι : Type} [DecidableEq ι] (ω : Tape ι) (qs : List (Option ι)) :
    fixedHistory ω qs = (fixedSlots qs).map (fun p => (p.1, ω p.1 p.2)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | none => exact ih
    | some j =>
      simp only [fixedHistory, fixedSlots, List.map_append, List.map_cons, List.map_nil]
      rw [fixedHistory_count_const j ω (fun _ _ => 0) qs]
      rw [← ih]

theorem fixedHistory_length {ι : Type} [DecidableEq ι] (ω : Tape ι) (qs : List (Option ι)) :
    (fixedHistory ω qs).length = (fixedSlots qs).length := by simp [fixedHistory_slots]

theorem measurable_slot {ι Ω : Type} [MeasurableSpace Ω] (ω : Ω → Tape ι)
    (hw : Measurable ω) (j : ι) (k : ℕ) :
    Measurable (fun x => ω x j k) := hw.eval.eval

theorem fixedHistory_tail_getD_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (start t : ℕ) :
    Measurable (fun x => (((fixedHistory (ω x) qs).drop start).map Prod.snd).getD t 0) := by
  simp only [fixedHistory_slots, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : (fixedSlots qs)[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using measurable_slot ω hw p.1 p.2

theorem fixedSlot_sum_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ))
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (slots.map (fun p => score p.1 (ω x p.1 p.2))).sum) := by
  induction slots with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact ((hscore p.1).comp (measurable_slot ω hw p.1 p.2)).add ih

theorem fixedHistory_score_measurable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (qs : List (Option ι)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((fixedHistory (ω x) qs).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [fixedHistory_slots, ← List.map_take, List.map_map, Function.comp_def] using
    fixedSlot_sum_measurable ω hw ((fixedSlots qs).take t) score hscore

end MetricMinTest
end

/- ExactFixedCleanupMeasurable -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

/-- Finite search with measurable tests has measurable result fibres. -/
theorem find_fibre_measurable {Ω : Type} [MeasurableSpace Ω] {α : Type}
    (xs : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (q : Option α) :
    MeasurableSet {x | xs.find? (test x) = q} := by
  induction xs with
  | nil =>
    change MeasurableSet { _x : Ω | none = q}
    exact (MeasurableSet.const _)
  | cons i xs ih =>
    have he : {x | (i :: xs).find? (test x) = q} =
        ({x | test x i = true} ∩ {_x : Ω | some i = q}) ∪
        ({x | test x i = true}ᶜ ∩ {x | xs.find? (test x) = q}) := by
      ext x
      cases h : test x i <;> simp [List.find?_cons,h]
    rw [he]
    exact ((ht i).inter (MeasurableSet.const _)).union ((ht i).compl.inter ih)

/-- A list-valued observation process need not be given a measurable-space instance.
For a fixed trace it suffices to measure each observed coordinate. -/
theorem seqStatus_fibre_measurable {Ω ι : Type} [MeasurableSpace Ω]
    (tests : List (ι × ℝ × ℝ × ℝ × ℕ)) (xs : Ω → List ℝ) (L : ℕ)
    (hlen : ∀ x, (xs x).length = L)
    (hxs : ∀ t, Measurable (fun x => (xs x).getD t 0)) (target : ι ⊕ Bool) :
    MeasurableSet {x | seqStatus tests (xs x) = target} := by
  classical
  induction tests generalizing xs L with
  | nil =>
    change MeasurableSet {_x : Ω | Sum.inr true = target}
    exact (MeasurableSet.const _)
  | cons q qs ih =>
    rcases q with ⟨j,a,η,β,N⟩
    let pass (x : Ω) (n : ℕ) :=
      decide (n ≤ (xs x).length ∧ β ≤ oneStreamStat η a (fun t => (xs x).getD t 0) n)
    let hit (x : Ω) := (List.range' 1 N).find? (pass x)
    have hhit (q : Option ℕ) : MeasurableSet {x | hit x = q} := by
      apply find_fibre_measurable _ pass
      intro n
      have hm : Measurable (fun x => oneStreamStat η a (fun t => (xs x).getD t 0) n) := by
        unfold oneStreamStat
        fun_prop
      simp only [pass, decide_eq_true_eq, hlen]
      exact (MeasurableSet.const (n ≤ L)).inter (measurableSet_le measurable_const hm)
    let event : Option ℕ → Set Ω := fun q =>
      {x | q = hit x} ∩
        match q with
        | some m => {x | seqStatus qs ((xs x).drop m) = target}
        | none => { _x | (if N ≤ L then Sum.inr false else Sum.inl j) = target}
    have he : {x | seqStatus ((j,a,η,β,N) :: qs) (xs x) = target} = ⋃ q, event q := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, event, Set.mem_inter_iff]
      constructor
      · intro hx
        refine ⟨hit x, rfl, ?_⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target at hx
        rw [hlen] at hx
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hx
      · rintro ⟨q,rfl,hq⟩
        change (match hit x with
          | some m => seqStatus qs ((xs x).drop m)
          | none => if N ≤ (xs x).length then Sum.inr false else Sum.inl j) = target
        rw [hlen]
        cases hh : hit x <;> simpa only [hh, Set.mem_ofPred_eq] using hq
    rw [he]
    refine MeasurableSet.iUnion (fun q => ?_)
    apply (show MeasurableSet {x | q = hit x} by simpa only [eq_comm] using hhit q).inter
    cases q with
    | none => exact (MeasurableSet.const _)
    | some m =>
      apply ih _ (L-m) (fun x => by simp [hlen])
      intro t
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using hxs (m+t)

end MetricMinTest.Supplement
end

/- ExactFixedFilterMeasurable -/
section
namespace MetricMinTest.Supplement

theorem filter_fibre_measurable {Ω α : Type} [MeasurableSpace Ω]
    (ord : List α) (test : Ω → α → Bool)
    (ht : ∀ i, MeasurableSet {x | test x i = true}) (ys : List α) :
    MeasurableSet {x | ord.filter (test x) = ys} := by
  induction ord generalizing ys with
  | nil =>
    change MeasurableSet {_x : Ω | [] = ys}
    exact (MeasurableSet.const _)
  | cons j js ih =>
    have hcons : MeasurableSet {x | j :: js.filter (test x) = ys} := by
      cases ys with
      | nil =>
        have he : {x | j :: js.filter (test x) = []} = (∅ : Set Ω) := by ext; simp
        rw [he]
        exact MeasurableSet.empty
      | cons i is =>
        have he : {x | j :: js.filter (test x) = i :: is} =
            { _x : Ω | j = i} ∩ {x | js.filter (test x) = is} := by ext; simp
        rw [he]
        exact (MeasurableSet.const _).inter (ih is)
    have he : {x | (j :: js).filter (test x) = ys} =
        ({x | test x j = true} ∩ {x | j :: js.filter (test x) = ys}) ∪
        ({x | test x j = true}ᶜ ∩ {x | js.filter (test x) = ys}) := by
      ext x
      cases hh : test x j <;> simp [List.filter_cons,hh]
    rw [he]
    exact ((ht j).inter hcons).union ((ht j).compl.inter (ih ys))

/-- If every fibre of a countable-valued parameter is measurable, replacing a
deterministic parameter of a computation by that selector preserves measurable
output fibres. -/
theorem fibre_measurable_bind {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (result : I → Ω → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i})
    (hresult : ∀ i y, MeasurableSet {x | result i x = y}) (y : Y) :
    MeasurableSet {x | result (choice x) x = y} := by
  have he : {x | result (choice x) x = y} =
      ⋃ i, {x | choice x = i} ∩ {x | result i x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨choice x,rfl,h⟩, fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hchoice i).inter (hresult i y))

theorem fibre_measurable_comp {Ω I Y : Type} [MeasurableSpace Ω] [Countable I]
    (choice : Ω → I) (f : I → Y)
    (hchoice : ∀ i, MeasurableSet {x | choice x = i}) (y : Y) :
    MeasurableSet {x | f (choice x) = y} :=
  fibre_measurable_bind choice (fun i _ => f i) hchoice (fun _ _ => (MeasurableSet.const _)) y

end MetricMinTest.Supplement
end

/- ExactTwoPhaseMeasurable -/
section
namespace MetricMinTest.Supplement

/-- On each fixed path the exact test's next action and decision are Borel
functions of the seed and observation coordinates. -/
theorem twoPhase_fixed_path_fibres {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (qs : List (Option ι)) :
    let T := twoPhase d γ δ Z r w ord
    (∀ q : Option ι, MeasurableSet {p : T.Ξ × Tape ι |
       T.next p.1 (fixedHistory p.2 qs) = q}) ∧
    MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true} := by
  classical
  intro T
  let Ω := (ℕ → ι) × Tape ι
  let h (p : Ω) := fixedHistory p.2 qs
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := (fixedSlots qs).length
  let score (z j : ι) (x : ℝ) :=
    max (γ - r - d z j) 0 * (x - r - d z j) - (max (γ - r - d z j) 0)^2 / 2
  let stat (z : ι) (h : List (ι × ℝ)) (t : ℕ) :=
    ((h.take t).map (fun p => score z p.1 p.2)).sum
  let pass (p : Ω) (z : ι) := decide (z ∈ Z ∧ ∀ t ≤ T1, stat z ((h p).take T1) t < L')
  let survivors (p : Ω) := ord.filter (pass p)
  let testsFor (xs : List ι) : List (ι × ℝ × ℝ × ℝ × ℕ) :=
    xs.map (fun z => (z, r, γ - r, L',
      ⌈32 * ((γ - r) ^ 2)⁻¹ * (L' + Real.log (xs.length : ℝ))⌉₊))
  let obs (p : Ω) := ((h p).drop T1).map Prod.snd
  have hh (p : Ω) : (h p).length = H := fixedHistory_length p.2 qs
  have ht (z : ι) : MeasurableSet {p : Ω | pass p z = true} := by
    have he : {p : Ω | pass p z = true} =
        {_p : Ω | z ∈ Z} ∩ (⋂ t : ℕ, {p : Ω |
          t ≤ T1 → stat z ((h p).take T1) t < L'}) := by
      ext p
      simp [pass]
    rw [he]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter (fun t => ?_))
    by_cases hT : t ≤ T1
    · have hM : Measurable (fun p : Ω => stat z ((h p).take T1) t) := by
        change Measurable (fun p : Ω => ((((h p).take T1).take t).map
          (fun p => score z p.1 p.2)).sum)
        simp only [List.take_take]
        exact fixedHistory_score_measurable Prod.snd measurable_snd qs (min t T1) (score z)
          (fun j => by unfold score; fun_prop)
      simpa only [hT, true_implies] using measurableSet_lt hM measurable_const
    · simp [hT]
  have hstatus (s : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (testsFor (survivors p)) (obs p) = s} := by
    apply fibre_measurable_bind survivors (fun xs p => seqStatus (testsFor xs) (obs p))
    · exact filter_fibre_measurable ord pass ht
    · intro xs v
      exact seqStatus_fibre_measurable (testsFor xs) obs (H-T1)
        (fun p => by simp only [obs, List.length_map, List.length_drop, hh])
        (fixedHistory_tail_getD_measurable Prod.snd measurable_snd qs T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (p.1 (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply fibre_measurable_comp (fun p : Ω => p.1 H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => p.1 H) := measurable_fst.eval
      change MeasurableSet ((fun p : Ω => p.1 H) ⁻¹' {j})
      exact hm (measurableSet_singleton j)
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none))
        hstatus q
  · change MeasurableSet {p : Ω | (if (h p).length < T1 then false
       else (seqStatus (testsFor (survivors p)) (obs p)).elim (fun _ => false) id) = true}
    simp only [hh]
    by_cases hshort : H < T1
    · simp [hshort]
    · simp only [hshort, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id)
        hstatus true

theorem twoPhase_cleanupGate_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) (j : ι) (start m : ℕ) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × Tape ι | cleanupGate T p.1 p.2 j start m} := by
  intro T
  exact cleanupGate_measurable_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1) j start m

theorem twoPhase_terminal_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    MeasurableSet {p : T.Ξ × Tape ι | ∃ n : ℕ, T.next p.1 (T.hist p.1 p.2 n) = none ∧
      T.accept p.1 (T.hist p.1 p.2 n) = true} := by
  intro T
  exact measurable_terminal_decision_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).2)

end MetricMinTest.Supplement
end

/- ExactReplay -/
section
namespace MetricMinTest

/-- Each position in a recorded history was requested by the tester at its
corresponding earlier prefix. -/
theorem hist_replay_label {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) (hk : k < (T.hist ξ ω n).length) :
    let h := T.hist ξ ω n
    T.next ξ (h.take k) = some h[k].1 := by
  induction n with
  | zero => simp [Tester.hist] at hk
  | succ n ih =>
    generalize heq : T.hist ξ ω (n + 1) = hnext at hk ⊢
    cases hj : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [Tester.hist, hj] at heq
      subst hnext
      exact ih hk
    | some j =>
      rw [Tester.hist, hj] at heq
      subst hnext
      let h := T.hist ξ ω n
      let q := (j, ω j (h.countP (fun p => decide (p.1 = j))))
      change k < (h ++ [q]).length at hk
      by_cases hh : k < h.length
      · dsimp only
        rw [List.getElem_append_left hh, List.take_append_of_le_length hh.le]
        exact ih hh
      · have he : k = h.length := by
          simp [List.length_append] at hk
          omega
        subst k
        dsimp only
        rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (Nat.le_refl _)]
        simpa using hj

end MetricMinTest
end

/- ExactHistPrefixes -/
section
namespace MetricMinTest

theorem hist_length_le_or_stopped {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    (T.hist ξ ω n).length ≤ n ∧
      ((T.hist ξ ω n).length < n → T.next ξ (T.hist ξ ω n) = none) := by
  induction n with
  | zero => simp [Tester.hist]
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simpa [Tester.hist, hq] using ih.1.trans (Nat.le_succ n)
    | some j =>
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := ih.2 (by omega)
        rw [hq] at hstop
        cases hstop
      simp [Tester.hist, hq, hlen]

/-- Every prefix up to the number of observations recorded is the actual history
at that many steps, even if an accepted run was later padded with no-ops. -/
theorem hist_take_eq_hist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (N k : ℕ) (hk : k ≤ (T.hist ξ ω N).length) :
    (T.hist ξ ω N).take k = T.hist ξ ω k := by
  induction N with
  | zero =>
    have : k = 0 := by simpa [Tester.hist] using hk
    subst k
    rfl
  | succ n ih =>
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      simp only [Tester.hist, hq] at hk ⊢
      exact ih hk
    | some j =>
      have hh := hist_length_le_or_stopped T ξ ω n
      have hlen : (T.hist ξ ω n).length = n := by
        by_contra hn
        have hstop := hh.2 (by omega)
        rw [hq] at hstop
        cases hstop
      by_cases hpre : k ≤ (T.hist ξ ω n).length
      · rw [Tester.hist, hq, List.take_append_of_le_length hpre]
        exact ih hpre
      · have : k = n+1 := by
          simp [Tester.hist, hq, hlen] at hk
          omega
        subst k
        exact List.take_of_length_le (hist_length_le_or_stopped T ξ ω (n+1)).1

end MetricMinTest
end

/- ExactStoppingTimeMeasurable -/
section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

theorem measurable_stopTime_of_fixed_paths {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι)
    (hnext : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q}) :
    Measurable (fun p : T.Ξ × Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  classical
  simp only [Tester.stopTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  let Ω := T.Ξ × Tape ι
  have he : (fun p : Ω => ⨅ (_ : T.next p.1 (T.hist p.1 p.2 n) = none),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun p : Ω => if T.next p.1 (T.hist p.1 p.2 n) = none then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext p
    by_cases h : T.next p.1 (T.hist p.1 p.2 n) = none <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  exact hist_event_measurable_of_fixed_paths T hnext (fun ξ _ h => T.next ξ h = none)
    (fun qs => hnext qs none) n

theorem twoPhase_stopTime_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    let T := twoPhase d γ δ Z r w ord
    Measurable (fun p : T.Ξ × Tape ι => (T.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro T
  exact measurable_stopTime_of_fixed_paths T
    (fun qs => (twoPhase_fixed_path_fibres d γ δ Z r w ord qs).1)

end MetricMinTest.Supplement
end

section
open MeasureTheory

namespace MetricMinTest

/-- A trace with deterministic labels and sample addresses, supplied with
possibly random measurable observations. -/
def slottedTrace {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) : List (ι × ℝ) :=
  slots.map (fun p => (p.1,ω p.1 p.2))

theorem slottedTrace_length {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) :
    (slottedTrace ω slots).length = slots.length := by simp [slottedTrace]

theorem slottedTrace_take {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) (n : ℕ) :
    (slottedTrace ω slots).take n = slottedTrace ω (slots.take n) := by
  simp [slottedTrace, List.map_take]

theorem slottedTrace_drop {ι : Type} (ω : Tape ι) (slots : List (ι × ℕ)) (n : ℕ) :
    (slottedTrace ω slots).drop n = slottedTrace ω (slots.drop n) := by
  simp [slottedTrace, List.map_drop]

/-- Next and accept are Borel when evaluated on a deterministic sequence of
sample addresses with arbitrary measurable inputs. This stronger property
also holds on the cropped histories visited by a padded repeated tester. -/
def Tester.HasBorelTrace {ι : Type} (T : Tester ι) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : Ω → T.Ξ) (ω : Ω → Tape ι),
    Measurable ξ → Measurable ω → ∀ slots : List (ι × ℕ),
      (∀ q, MeasurableSet {p | T.next (ξ p) (slottedTrace (ω p) slots) = q}) ∧
        MeasurableSet {p | T.accept (ξ p) (slottedTrace (ω p) slots) = true}

theorem slottedTrace_obs_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ)) (start t : ℕ) :
    Measurable (fun x => (((slottedTrace (ω x) slots).drop start).map Prod.snd).getD t 0) := by
  simp only [slottedTrace, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_drop, Option.map_map, Function.comp_def]
  cases h : slots[start+t]? with
  | none => simpa only [h, Option.map_none, Option.getD_none] using
      (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  | some p => simpa only [h, Option.map_some, Option.getD_some] using measurable_slot ω hw p.1 p.2

theorem slottedTrace_score_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (ω : Ω → Tape ι) (hw : Measurable ω) (slots : List (ι × ℕ)) (t : ℕ)
    (score : ι → ℝ → ℝ) (hscore : ∀ j, Measurable (score j)) :
    Measurable (fun x => (((slottedTrace (ω x) slots).take t).map (fun p => score p.1 p.2)).sum) := by
  simpa only [slottedTrace, ← List.map_take, List.map_map, Function.comp_def] using
    fixedSlot_sum_measurable ω hw (slots.take t) score hscore

end MetricMinTest
end

section
namespace MetricMinTest

/-- Drop observations after the first time at which the simulated test is
terminal. Later dummy observations cannot restart that test. -/
def replayUntilStop {ι : Type} (T : Tester ι) (ξ : T.Ξ) (xs : List (ι × ℝ)) :
    List (ι × ℝ) :=
  xs.foldl (fun h x => if (T.next ξ h).isSome then h ++ [x] else h) []

theorem replayUntilStop_snoc {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) (x : ι × ℝ) :
    replayUntilStop T ξ (xs ++ [x]) =
      if (T.next ξ (replayUntilStop T ξ xs)).isSome then replayUntilStop T ξ xs ++ [x]
      else replayUntilStop T ξ xs := by
  simp only [replayUntilStop, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl


end MetricMinTest
end

section
open MeasureTheory

namespace MetricMinTest

/-- The selected prefix is the first terminal prefix, or the whole record
if no earlier prefix is terminal. -/
def selectsPrefix {ι : Type} (T : Tester ι) (ξ : T.Ξ) (xs : List (ι × ℝ)) (k : ℕ) : Prop :=
  k ≤ xs.length ∧ (k = xs.length ∨ T.next ξ (xs.take k) = none) ∧
    ∀ j, j < k → T.next ξ (xs.take j) ≠ none

theorem replay_selected_prefix {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) :
    ∃ k, selectsPrefix T ξ xs k ∧ replayUntilStop T ξ xs = xs.take k := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨0,⟨by simp,Or.inl rfl,fun _ hj => by omega⟩,rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨k,⟨hk,hs,hmin⟩,hr⟩ := ih
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have htake (j : ℕ) (hj : j ≤ xs.length) : (xs ++ [x]).take j = xs.take j :=
      List.take_append_of_le_length hj
    have hshort (j : ℕ) (hj : j < k) : T.next ξ ((xs ++ [x]).take j) ≠ none := by
      rw [htake j (hj.le.trans hk)]
      exact hmin j hj
    rw [replayUntilStop_snoc,hr]
    cases hq : T.next ξ (xs.take k) with
    | none =>
      exact ⟨k,⟨by omega,Or.inr (by rwa [htake k hk]),hshort⟩,by simp [hq,htake k hk]⟩
    | some q =>
      have he : k = xs.length := hs.resolve_right (by simp [hq])
      have htt : xs.take k = xs := List.take_of_length_le (by omega)
      refine ⟨xs.length+1,⟨by omega,Or.inl hlen.symm,?_⟩,?_⟩
      · intro j hj
        by_cases hlt : j < k
        · exact hshort j hlt
        · have hjk : j = k := by omega
          rw [hjk,htake k hk,hq]
          simp
      · rw [← hlen,List.take_length]
        rw [htt]
        rfl

theorem selected_prefix_unique {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) (k j : ℕ) (hk : selectsPrefix T ξ xs k)
    (hj : selectsPrefix T ξ xs j) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · have hc : k ≠ xs.length := by have := hj.1; omega
    exact (hj.2.2 k h (hk.2.1.resolve_left hc)).elim
  · exact h
  · have hc : j ≠ xs.length := by have := hk.1; omega
    exact (hk.2.2 j h (hj.2.1.resolve_left hc)).elim

theorem replay_eq_selected {ι : Type} (T : Tester ι) (ξ : T.Ξ)
    (xs : List (ι × ℝ)) (k : ℕ) (hk : selectsPrefix T ξ xs k) :
    replayUntilStop T ξ xs = xs.take k := by
  obtain ⟨j,hj,he⟩ := replay_selected_prefix T ξ xs
  rwa [selected_prefix_unique T ξ xs j k hj hk] at he

theorem selectsPrefix_trace_measurable {ι Ω : Type} [MeasurableSpace Ω] (T : Tester ι)
    (hT : T.HasBorelTrace) (ξ : Ω → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ)) (k : ℕ) :
    MeasurableSet {p | selectsPrefix T (ξ p) (slottedTrace (ω p) slots) k} := by
  have hn (j : ℕ) : MeasurableSet {p | T.next (ξ p) ((slottedTrace (ω p) slots).take j) = none} := by
    simpa only [slottedTrace_take] using (hT Ω ξ ω hξ hω (slots.take j)).1 none
  have he : {p | selectsPrefix T (ξ p) (slottedTrace (ω p) slots) k} =
      {p : Ω | k ≤ slots.length} ∩ ({p : Ω | k = slots.length} ∪
        {p | T.next (ξ p) ((slottedTrace (ω p) slots).take k) = none}) ∩
        (⋂ j : ℕ, {p | j < k → T.next (ξ p) ((slottedTrace (ω p) slots).take j) ≠ none}) := by
    ext p
    simp only [Set.mem_ofPred_eq,selectsPrefix,slottedTrace_length,Set.mem_inter_iff,
      Set.mem_union,Set.mem_iInter, and_assoc]
  rw [he]
  refine ((MeasurableSet.const _).inter ((MeasurableSet.const _).union (hn k))).inter ?_
  refine MeasurableSet.iInter (fun j => ?_)
  by_cases hj : j < k
  · simp only [hj,true_implies]
    exact (hn j).compl
  · simp [hj]

/-- Any predicate measurable for each cropped fixed trace remains measurable
after freezing the simulation at its first terminal prefix. -/
theorem replayTrace_event_measurable {ι Ω : Type} [MeasurableSpace Ω] (T : Tester ι)
    (hT : T.HasBorelTrace) (ξ : Ω → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ))
    (Q : Ω → List (ι × ℝ) → Prop)
    (hQ : ∀ k, MeasurableSet {p | Q p ((slottedTrace (ω p) slots).take k)}) :
    MeasurableSet {p | Q p (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))} := by
  have he : {p | Q p (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))} =
      ⋃ k : ℕ, {p | selectsPrefix T (ξ p) (slottedTrace (ω p) slots) k} ∩
        {p | Q p ((slottedTrace (ω p) slots).take k)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨k,hk,he⟩ := replay_selected_prefix T (ξ p) (slottedTrace (ω p) slots)
      refine Set.mem_iUnion.2 ⟨k,hk,?_⟩
      change Q p ((slottedTrace (ω p) slots).take k)
      rw [← he]
      exact hp
    · intro hp
      obtain ⟨k,hk,hp'⟩ := Set.mem_iUnion.mp hp
      change Q p (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))
      rw [replay_eq_selected T (ξ p) (slottedTrace (ω p) slots) k hk]
      exact hp'
  rw [he]
  exact MeasurableSet.iUnion (fun k =>
    (selectsPrefix_trace_measurable T hT ξ ω hξ hω slots k).inter (hQ k))

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest

/-- Count the samples consumed from each arm at a fixed time in a trace. -/
def consumedVector {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) : ι → ℕ :=
  fun i => streamCount i h

/-- Read the remaining table after skipping the previously used samples. -/
def afterVector {ι : Type} (m : ι → ℕ) (ω : Tape ι) : Tape ι :=
  fun i t => ω i (m i + t)

/-- The entire trace only reads the coordinate prefixes described by its
consumption vector, even though its choices depend on past observations. -/
theorem hist_eq_of_vector_prefix_agree {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : Tape ι) (m : ι → ℕ) (n : ℕ)
    (hag : ∀ i t, t < m i → ω i t = ω' i t)
    (hbudget : ∀ i, consumedVector (T.hist ξ ω n) i ≤ m i) :
    T.hist ξ ω n = T.hist ξ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp (i : ι) : consumedVector (T.hist ξ ω n) i ≤ m i :=
      (hist_streamCount_mono T ξ ω i (Nat.le_succ n)).trans (hbudget i)
    have hh := ih hp
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none => simp only [Tester.hist, ← hh, hq]
    | some j =>
      have hj := hbudget j
      simp only [consumedVector, Tester.hist, hq, streamCount, List.countP_append,
        List.countP_cons, List.countP_nil, zero_add, decide_true, ↓reduceIte] at hj
      have hv : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) < m j := by omega
      simp only [Tester.hist, ← hh, hq, hag j _ hv]

theorem vector_gate_congr {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : Tape ι) (m : ι → ℕ) (n : ℕ) (Q : List (ι × ℝ) → Prop)
    (hag : ∀ i t, t < m i → ω i t = ω' i t) :
    (consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)) ↔
      (consumedVector (T.hist ξ ω' n) = m ∧ Q (T.hist ξ ω' n)) := by
  constructor
  · intro h
    have hh := hist_eq_of_vector_prefix_agree T ξ ω ω' m n hag (fun i => (congrFun h.1 i).le)
    simpa only [hh] using h
  · intro h
    have hh := hist_eq_of_vector_prefix_agree T ξ ω' ω m n
      (fun i t ht => (hag i t ht).symm) (fun i => (congrFun h.1 i).le)
    simpa only [hh] using h

theorem afterVector_measurable {ι : Type} (m : ι → ℕ) : Measurable (afterVector m) :=
  measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun t =>
    (measurable_pi_apply (m j+t)).comp (measurable_pi_apply j)))

end MetricMinTest

namespace MetricMinTest.Supplement

/-- A fixed offset for each stream leaves the whole iid table law unchanged. -/
theorem afterVector_map_streamLaw {ι : Type} (P : Instance ι) (m : ι → ℕ) :
    (streamLaw P).map (afterVector m) = streamLaw P := by
  change (Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => P.law j))).map
    (fun ω j t => ω j (m j+t)) =
      Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ℕ => P.law j))
  rw [Measure.infinitePi_map_pi _ (fun j => measurable_pi_lambda _
    (fun t => measurable_pi_apply (m j+t)))]
  congr 1
  funext j
  exact iid_tail_map (P.law j) (m j)

/-- Freeze the entire vector of consumed coordinates. On that event all the
unread streams form an independent fresh table, not just one selected stream. -/
theorem vector_gate_factor_on_tape {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (μ : Measure (Tape ι))
    (hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ)
    (m : ι → ℕ) (n : ℕ) (Q : List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hG : MeasurableSet {ω : Tape ι | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}) :
    let G : Set (Tape ι) := {ω | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}
    let C : Set (Tape ι) := afterVector m ⁻¹' E
    μ (G ∩ C) = μ G * μ C := by
  classical
  intro G C
  let R : Set (ι × ℕ) := {i | m i.1 ≤ i.2}
  let S := Rᶜ
  let fill (v : S → ℝ) (i : ι) (t : ℕ) := if h : (i,t) ∈ S then v ⟨(i,t),h⟩ else 0
  let suffix (v : R → ℝ) (i : ι) (t : ℕ) := v ⟨(i,m i+t),Nat.le_add_right _ _⟩
  let A : Set (S → ℝ) := fill ⁻¹' G
  let B : Set (R → ℝ) := suffix ⁻¹' E
  have hf : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro t
    by_cases h : (i,t) ∈ S
    · simpa only [fill,dif_pos h] using (measurable_pi_apply (⟨(i,t),h⟩ : S))
    · simp [fill,h]
  have hs : Measurable suffix := measurable_pi_lambda _ (fun _ =>
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
  have heG : G = (fun (ω : Tape ι) (i : S) => ω i.1.1 i.1.2) ⁻¹' A := by
    ext ω
    apply vector_gate_congr
    intro i t ht
    have h : (i,t) ∈ S := by change ¬ m i ≤ t; omega
    simp [fill,h]
  have heC : C = (fun (ω : Tape ι) (i : R) => ω i.1.1 i.1.2) ⁻¹' B := rfl
  rw [heG,heC]
  exact coordinate_blocks_event_product μ (fun (p : ι × ℕ) (ω : Tape ι) => ω p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hind
    S R disjoint_compl_left A B (hf hG) (hs hE)

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- After any fixed number of adaptive queries, the vector-shifted suffix
has the original product law, even jointly with an observed-history event.
The observation law is iid within each arm and independent across arms. -/
theorem adaptive_suffix_event_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι) (n : ℕ)
    (Q : List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hG : ∀ m : ι → ℕ, MeasurableSet {ω : Tape ι |
      consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}) :
    let μ := streamLaw P
    μ {ω | Q (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} =
      μ {ω | Q (T.hist ξ ω n)} * μ E := by
  classical
  intro μ
  let G (m : ι → ℕ) : Set (Tape ι) :=
    {ω | consumedVector (T.hist ξ ω n) = m ∧ Q (T.hist ξ ω n)}
  let C (m : ι → ℕ) := afterVector m ⁻¹' E
  let D (m : ι → ℕ) := G m ∩ C m
  have heG : {ω : Tape ι | Q (T.hist ξ ω n)} = ⋃ m, G m := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨consumedVector (T.hist ξ ω n),rfl,h⟩
    · intro h
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      exact hm.2
  have heD : {ω : Tape ι |
      Q (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} = ⋃ m, D m := by
    ext ω
    constructor
    · rintro ⟨hQ,hE'⟩
      exact Set.mem_iUnion.2 ⟨consumedVector (T.hist ξ ω n),⟨rfl,hQ⟩,hE'⟩
    · intro h
      obtain ⟨m,hm,hc⟩ := Set.mem_iUnion.mp h
      exact ⟨hm.2,hm.1.symm ▸ hc⟩
  have hd : Pairwise (Disjoint on G) := by
    intro m k hne
    exact Set.disjoint_left.mpr (fun ω hm hk => hne (hm.1.symm.trans hk.1))
  have hdD : Pairwise (Disjoint on D) := by
    intro m k hne
    exact (hd hne).mono Set.inter_subset_left Set.inter_subset_left
  have hD (m : ι → ℕ) : MeasurableSet (D m) :=
    (hG m).inter (afterVector_measurable m hE)
  have hind : iIndepFun (fun (i : ι × ℕ) (ω : Tape ι) => ω i.1 i.2) μ :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ x => x) (fun j _ => P.law j)
      (fun _ _ => measurable_id)
  have hc (m : ι → ℕ) : μ (C m) = μ E := by
    change μ (afterVector m ⁻¹' E) = μ E
    rw [← Measure.map_apply (afterVector_measurable m) hE]
    exact congrArg (fun M : Measure (Tape ι) => M E) (afterVector_map_streamLaw P m)
  have hup (m : ι → ℕ) : μ (D m) = μ (G m) * μ E := by
    rw [← hc m]
    exact vector_gate_factor_on_tape T ξ μ hind m n Q E hE (hG m)
  rw [heG, heD, measure_iUnion hdD hD, measure_iUnion hd hG]
  simp_rw [hup]
  exact ENNReal.tsum_mul_right

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- At a trigger whose exact time is determined by the observed trace, the
post-trigger unread table retains its law. The trigger need not occur on every
tape; the equation is an unnormalized event factorization. -/
theorem adaptive_stopped_suffix_event_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (ξ : T.Ξ) (P : Instance ι)
    (Q : ℕ → List (ι × ℝ) → Prop) (E : Set (Tape ι))
    (hE : MeasurableSet E)
    (hQ : ∀ n : ℕ, MeasurableSet {ω : Tape ι | Q n (T.hist ξ ω n)})
    (hG : ∀ (n : ℕ) (m : ι → ℕ), MeasurableSet {ω : Tape ι |
      consumedVector (T.hist ξ ω n) = m ∧ Q n (T.hist ξ ω n)})
    (hdisj : Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | Q n (T.hist ξ ω n)}))) :
    let μ := streamLaw P
    μ {ω | ∃ n, Q n (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} =
      μ {ω | ∃ n, Q n (T.hist ξ ω n)} * μ E := by
  classical
  intro μ
  let G (n : ℕ) : Set (Tape ι) := {ω | Q n (T.hist ξ ω n)}
  let D (n : ℕ) : Set (Tape ι) :=
    {ω | Q n (T.hist ξ ω n) ∧ afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E}
  have hm (n : ℕ) : MeasurableSet (D n) := by
    have he : D n = ⋃ m : ι → ℕ,
        ({ω : Tape ι | consumedVector (T.hist ξ ω n) = m ∧ Q n (T.hist ξ ω n)} ∩
          afterVector m ⁻¹' E) := by
      ext ω
      constructor
      · rintro ⟨hq,he⟩
        exact Set.mem_iUnion.mpr ⟨consumedVector (T.hist ξ ω n), ⟨rfl,hq⟩,he⟩
      · intro hω
        obtain ⟨m,⟨he,hq⟩,hm⟩ := Set.mem_iUnion.mp hω
        exact ⟨hq,he.symm ▸ hm⟩
    rw [he]
    exact MeasurableSet.iUnion (fun m => (hG n m).inter (afterVector_measurable m hE))
  have hd : Pairwise (Disjoint on D) := by
    intro n k h
    exact (hdisj h).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have heD : {ω : Tape ι | ∃ n, Q n (T.hist ξ ω n) ∧
      afterVector (consumedVector (T.hist ξ ω n)) ω ∈ E} = ⋃ n, D n := by
    ext ω
    change (∃ n, ω ∈ D n) ↔ ω ∈ ⋃ n, D n
    exact Set.mem_iUnion.symm
  have heG : {ω : Tape ι | ∃ n, Q n (T.hist ξ ω n)} = ⋃ n, G n := by
    ext ω
    change (∃ n, ω ∈ G n) ↔ ω ∈ ⋃ n, G n
    exact Set.mem_iUnion.symm
  have hf (n : ℕ) : μ (D n) = μ (G n) * μ E :=
    adaptive_suffix_event_factor T ξ P n (Q n) E hE (hG n)
  rw [heD,heG,measure_iUnion hd hm,measure_iUnion hdisj hQ]
  simp_rw [hf]
  exact ENNReal.tsum_mul_right

end MetricMinTest.Supplement
end

section
namespace MetricMinTest

/-- Cap the number of observations. If the original tester has not finished by
the cap, stop and reject; never convert an unfinished state into acceptance. -/
abbrev Tester.rejectAtCap {ι : Type} (T : Tester ι) (N : ℕ) : Tester ι :=
  { Ξ := T.Ξ
    μξ := T.μξ
    next := fun ξ h => if N ≤ h.length then none else T.next ξ h
    accept := fun ξ h => if T.next ξ h = none then T.accept ξ h else false }

theorem hist_const_after_terminal {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : Tape ι) (n k : ℕ) (hk : n ≤ k) (h : T.next ξ (T.hist ξ ω n) = none) :
    T.hist ξ ω k = T.hist ξ ω n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [Tester.hist, ih, h]

theorem rejectAtCap_hist_prefix {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (ξ : T.Ξ) (ω : Tape ι) (n : ℕ) (hn : n ≤ N) :
    (T.rejectAtCap N).hist ξ ω n = T.hist ξ ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpre := ih (by omega)
    have hlen := (hist_length_le_or_stopped T ξ ω n).1
    simp only [Tester.hist, hpre]
    simp only [Tester.rejectAtCap, if_neg (by omega : ¬ N ≤ (T.hist ξ ω n).length)]

theorem rejectAtCap_stop_at_horizon {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).next ξ ((T.rejectAtCap N).hist ξ ω N) = none := by
  rw [rejectAtCap_hist_prefix T N ξ ω N le_rfl]
  change (if N ≤ (T.hist ξ ω N).length then none else T.next ξ (T.hist ξ ω N)) = none
  by_cases hn : N ≤ (T.hist ξ ω N).length
  · simp [hn]
  · rw [if_neg hn]
    exact (hist_length_le_or_stopped T ξ ω N).2 (lt_of_not_ge hn)

theorem rejectAtCap_stopTime_le {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).stopTime ξ ω ≤ (N : ℕ∞) :=
  iInf_le_of_le N (iInf_le _ (rejectAtCap_stop_at_horizon T N ξ ω))

theorem stopTime_le_iff_has_terminal_prefix {ι : Type} [DecidableEq ι] (T : Tester ι)
    (ξ : T.Ξ) (ω : Tape ι) (N : ℕ) :
    T.stopTime ξ ω ≤ (N : ℕ∞) ↔ ∃ n ≤ N, T.next ξ (T.hist ξ ω n) = none := by
  constructor
  · intro hn
    by_contra ht
    have hh : ((N+1 : ℕ) : ℕ∞) ≤ T.stopTime ξ ω := by
      unfold Tester.stopTime
      refine le_iInf (fun n => le_iInf (fun hn' => ?_))
      have hNn : N+1 ≤ n := by
        by_contra hf
        exact ht ⟨n,by omega,hn'⟩
      exact_mod_cast hNn
    have hl := hh.trans hn
    exact (by omega : ¬ N+1 ≤ N) (by exact_mod_cast hl)
  · rintro ⟨n,hn,ht⟩
    exact iInf_le_of_le n (iInf_le_of_le ht (by exact_mod_cast hn))

/-- The capped tester accepts exactly when the original accepts and actually
stops within the cap. This isolates the sole additional false-rejection event. -/
theorem rejectAtCap_accepts_iff {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).Accepts ξ ω ↔ T.Accepts ξ ω ∧ T.stopTime ξ ω ≤ (N : ℕ∞) := by
  constructor
  · rintro ⟨n,hn,ha⟩
    let k := min n N
    have htake : (T.rejectAtCap N).hist ξ ω n = T.hist ξ ω k := by
      by_cases hh : n ≤ N
      · exact (min_eq_left hh).symm ▸ rejectAtCap_hist_prefix T N ξ ω n hh
      · have hk : k = N := min_eq_right (le_of_not_ge hh)
        rw [hk, hist_const_after_terminal (T.rejectAtCap N) ξ ω N n (le_of_not_ge hh)
          (rejectAtCap_stop_at_horizon T N ξ ω), rejectAtCap_hist_prefix T N ξ ω N le_rfl]
    rw [htake] at ha
    change (if T.next ξ (T.hist ξ ω k) = none then T.accept ξ (T.hist ξ ω k) else false) = true at ha
    have hs : T.next ξ (T.hist ξ ω k) = none := by
      by_contra hu
      rw [if_neg hu] at ha
      cases ha
    rw [if_pos hs] at ha
    exact ⟨⟨k,hs,ha⟩,(stopTime_le_iff_has_terminal_prefix T ξ ω N).2 ⟨k,min_le_right _ _,hs⟩⟩
  · rintro ⟨⟨n,hn,ha⟩,ht⟩
    obtain ⟨k,hk,hkn⟩ := (stopTime_le_iff_has_terminal_prefix T ξ ω N).1 ht
    have he : T.hist ξ ω n = T.hist ξ ω k := by
      by_cases h : n ≤ k
      · exact (hist_const_after_terminal T ξ ω n k h hn).symm
      · exact hist_const_after_terminal T ξ ω k n (le_of_not_ge h) hkn
    have hak : T.accept ξ (T.hist ξ ω k) = true := he ▸ ha
    refine ⟨k,?_,?_⟩
    · rw [rejectAtCap_hist_prefix T N ξ ω k hk]
      change (if N ≤ (T.hist ξ ω k).length then none else T.next ξ (T.hist ξ ω k)) = none
      simp [hkn]
    · rw [rejectAtCap_hist_prefix T N ξ ω k hk]
      change (if T.next ξ (T.hist ξ ω k) = none then T.accept ξ (T.hist ξ ω k) else false) = true
      simpa only [hkn, if_true] using hak

theorem rejectAtCap_stopTime_eq_min {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (ξ : T.Ξ) (ω : Tape ι) :
    (T.rejectAtCap N).stopTime ξ ω = min (T.stopTime ξ ω) (N : ℕ∞) := by
  apply le_antisymm
  · apply le_min _ (rejectAtCap_stopTime_le T N ξ ω)
    unfold Tester.stopTime
    refine le_iInf (fun n => le_iInf (fun hn => ?_))
    by_cases h : n ≤ N
    · have hq : (T.rejectAtCap N).next ξ ((T.rejectAtCap N).hist ξ ω n) = none := by
        rw [rejectAtCap_hist_prefix T N ξ ω n h]
        change (if N ≤ (T.hist ξ ω n).length then none else T.next ξ (T.hist ξ ω n)) = none
        simp [hn]
      exact iInf_le_of_le n (iInf_le _ hq)
    · have hNn : (N : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (le_of_not_ge h)
      exact (rejectAtCap_stopTime_le T N ξ ω).trans hNn
  · conv_rhs => unfold Tester.stopTime
    refine le_iInf (fun n => le_iInf (fun hn => ?_))
    by_cases h : N ≤ n
    · exact (min_le_right _ _).trans (by exact_mod_cast h)
    · have hlen := (hist_length_le_or_stopped T ξ ω n).1
      rw [rejectAtCap_hist_prefix T N ξ ω n (by omega)] at hn
      change (if N ≤ (T.hist ξ ω n).length then none else T.next ξ (T.hist ξ ω n)) = none at hn
      rw [if_neg (by omega : ¬ N ≤ (T.hist ξ ω n).length)] at hn
      exact (min_le_left _ _).trans ((stopTime_le_iff_has_terminal_prefix T ξ ω n).2 ⟨n,le_rfl,hn⟩)

end MetricMinTest
end

section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest

/-- Truncating and rejecting an unfinished test cannot increase false
acceptances, and increases the false-rejection allowance by its positive-case
overrun probability. -/
theorem rejectAtCap_valid_of_tail {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (d : ι → ι → ℝ) (γ δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hT : T.IsValid d γ δ)
    (htail : ∀ P : Instance ι, IsPositive d γ P →
      (T.μξ.prod (streamLaw P)) {p | (N : ℕ∞) < T.stopTime p.1 p.2} ≤ ENNReal.ofReal ε) :
    (T.rejectAtCap N).IsValid d γ (δ+ε) := by
  obtain ⟨hν,hA,hτ,hval⟩ := hT
  letI : IsProbabilityMeasure T.μξ := hν
  let Ω := T.Ξ × Tape ι
  let A : Set Ω := {p | T.Accepts p.1 p.2}
  let S : Set Ω := {p | T.stopTime p.1 p.2 ≤ (N : ℕ∞)}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : Ω | T.stopTime p.1 p.2 ≤ (N : ℕ∞)}
    simp_rw [← ENat.toENNReal_le]
    exact measurableSet_le hτ measurable_const
  have heA : {p : Ω | (T.rejectAtCap N).Accepts p.1 p.2} = A ∩ S := by
    ext p
    exact rejectAtCap_accepts_iff T N p.1 p.2
  have hcap : Measurable (fun p : Ω => ((T.rejectAtCap N).stopTime p.1 p.2 : ℝ≥0∞)) := by
    simp_rw [rejectAtCap_stopTime_eq_min T N, ENat.toENNReal_min]
    exact hτ.min measurable_const
  refine ⟨hν,?_,hcap,fun P hP => ⟨?_,?_,?_⟩⟩
  · rw [heA]
    exact hA.inter hS
  · have he : {p : Ω | (T.rejectAtCap N).stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      have hh := rejectAtCap_stopTime_le T N p.1 p.2
      change (T.rejectAtCap N).stopTime p.1 p.2 = ⊤ at hp
      rw [hp, top_le_iff] at hh
      exact ENat.natCast_ne_top N hh
    change (T.μξ.prod (streamLaw P)) {p : Ω | (T.rejectAtCap N).stopTime p.1 p.2 = ⊤} = 0
    rw [he,measure_empty]
  · intro hn
    change (T.μξ.prod (streamLaw P)) {p : Ω | (T.rejectAtCap N).Accepts p.1 p.2} ≤ _
    rw [heA]
    exact (measure_mono Set.inter_subset_left).trans
      (((hval P hP).2.1 hn).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · intro hp
    let μ := T.μξ.prod (streamLaw P)
    have hpos : ENNReal.ofReal (1-δ) ≤ μ A := (hval P hP).2.2 hp
    have hcA : μ Aᶜ ≤ ENNReal.ofReal δ := by
      rw [measure_compl hA (measure_ne_top μ _), measure_univ]
      have h := tsub_le_tsub_left hpos (1 : ℝ≥0∞)
      apply h.trans
      by_cases hle : δ ≤ 1
      · rw [ENNReal.ofReal_sub 1 hδ, ENNReal.ofReal_one,
          ENNReal.sub_sub_cancel (by simp) (by simpa using ENNReal.ofReal_le_ofReal hle)]
      · exact tsub_le_self.trans (by simpa using ENNReal.ofReal_le_ofReal (le_of_not_ge hle))
    have hcS : μ Sᶜ ≤ ENNReal.ofReal ε := by
      change μ {p : Ω | ¬ (T.stopTime p.1 p.2 ≤ (N : ℕ∞))} ≤ _
      simp_rw [not_le]
      exact htail P hp
    have hB : MeasurableSet (A ∩ S) := hA.inter hS
    have hc : μ (A ∩ S)ᶜ ≤ ENNReal.ofReal (δ+ε) := by
      rw [Set.compl_inter, ENNReal.ofReal_add hδ hε]
      exact (measure_union_le _ _).trans (add_le_add hcA hcS)
    have he : μ (A ∩ S) = 1 - μ (A ∩ S)ᶜ := by
      calc
        _ = μ ((A ∩ S)ᶜ)ᶜ := by rw [compl_compl]
        _ = _ := by rw [measure_compl hB.compl (measure_ne_top μ _), measure_univ]
    change ENNReal.ofReal (1-(δ+ε)) ≤ μ {p : Ω | (T.rejectAtCap N).Accepts p.1 p.2}
    rw [heA, he, ENNReal.ofReal_sub 1 (add_nonneg hδ hε), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hc 1

end MetricMinTest
end

section
open MeasureTheory
open scoped ENNReal

namespace MetricMinTest

/-- An expectation bound gives a valid bounded-budget test at the cost of a
controlled additional error allowance. -/
theorem rejectAtCap_valid_of_mean {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (hN : 0 < N) (d : ι → ι → ℝ) (γ δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hT : T.IsValid d γ δ)
    (hmean : ∀ P : Instance ι, IsPositive d γ P →
      (∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal ε * (N : ℝ≥0∞)) :
    (T.rejectAtCap N).IsValid d γ (δ+ε) := by
  refine rejectAtCap_valid_of_tail T N d γ δ ε hδ hε hT ?_
  intro P hp
  let μ := T.μξ.prod (streamLaw P)
  let Ω := T.Ξ × Tape ι
  let f (p : Ω) : ℝ≥0∞ := (T.stopTime p.1 p.2 : ℝ≥0∞)
  have hf : Measurable f := hT.2.2.1
  have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hntop : (N : ℝ≥0∞) ≠ ⊤ := by simp
  have hsub : {p : Ω | (N : ℕ∞) < T.stopTime p.1 p.2} ⊆ {p | (N : ℝ≥0∞) ≤ f p} := by
    intro p h
    change (N : ℕ∞) < T.stopTime p.1 p.2 at h
    exact ENat.toENNReal_mono h.le
  exact ((measure_mono hsub).trans (meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable hn0 hntop)).trans
    ((ENNReal.div_le_iff hn0 hntop).mpr (hmean P hp))

end MetricMinTest
end

section
open scoped ENNReal BigOperators
open MeasureTheory

namespace MetricMinTest.Supplement

noncomputable def randBallProb {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (p : ι × ι) : ℝ := by
  classical
  exact if d p.1 p.2 < γ ∧ 0 < y p then min 1 (u * y p) else 0

noncomputable def randBallSelected {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (ord : List (ι × ι)) (ξ : ι × ι → Bool) : List (ι × ι) := by
  classical
  exact ord.filter (fun p => decide (ξ p = true ∧ 0 < randBallProb d γ u y p))

noncomputable def randBallTests {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (ord : List (ι × ι)) (ξ : ι × ι → Bool) : List (Test ι) :=
  let sel := randBallSelected d γ u y ord ξ
  sel.map (fun p => (p.1, d p.1 p.2, γ-d p.1 p.2, u,
    ⌈32 * ((γ-d p.1 p.2)^2)⁻¹ * (u+Real.log (sel.length : ℝ))⌉₊))

theorem randBall_next_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : ι × ι → Bool) (h : List (ι × ℝ)) :
    (randBall d γ u y ord).next ξ h =
    if randBallSelected d γ u y ord ξ = [] then none else
    (seqStatus (randBallTests d γ u y ord ξ) (h.map Prod.snd)).elim some (fun _ => none) := by
  classical
  rfl

theorem randBall_actual_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι) :
    (randBall d γ u y ord).stopTime ξ ω ≤
      (testBudget (randBallTests d γ u y ord ξ) : ℕ∞) := by
  classical
  let T := randBall d γ u y ord
  let B := testBudget (randBallTests d γ u y ord ξ)
  by_contra! h
  have alive (n : ℕ) (hn : n ≤ B) : T.next ξ (T.hist ξ ω n) ≠ none := by
    intro he
    have hc : T.stopTime ξ ω ≤ (n : ℕ∞) := iInf_le_of_le n (iInf_le_of_le he le_rfl)
    exact (not_le_of_gt h) (hc.trans (by exact_mod_cast hn))
  have hl (n : ℕ) (hn : n ≤ B) : (T.hist ξ ω n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n ≤ B := (Nat.le_succ n).trans hn
      rw [Tester.hist]
      split
      · rename_i he
        exact (alive n hn' he).elim
      · simp [ih hn']
  obtain ⟨b,hb⟩ := seqStatus_terminal_of_budget (randBallTests d γ u y ord ξ)
    ((T.hist ξ ω B).map Prod.snd) (by rw [List.length_map, hl B le_rfl])
  apply alive B le_rfl
  change (randBall d γ u y ord).next ξ (T.hist ξ ω B) = none
  rw [randBall_next_exact d γ u y ord ξ (T.hist ξ ω B),hb]
  split <;> rfl

theorem randBall_stops_every_input {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : (randBall d γ u y ord).Ξ) (ω : Tape ι) :
    (randBall d γ u y ord).stopTime ξ ω ≠ ⊤ :=
  ((randBall_actual_budget d γ u y ord ξ ω).trans_lt (ENat.natCast_lt_top _)).ne

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_accept_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι))
    (ξ : ι × ι → Bool) (h : List (ι × ℝ)) :
    (randBall d γ u y ord).accept ξ h =
    if randBallSelected d γ u y ord ξ = [] then false else
    (seqStatus (randBallTests d γ u y ord ξ) (h.map Prod.snd)).elim (fun _ => false) id := by
  classical
  rfl

theorem randBall_hasBorelTrace {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) :
    (randBall d γ u y ord).HasBorelTrace := by
  classical
  intro Ω _ ξ ω hmξ hmω slots
  let S := (ι × ι) → Bool
  let seed : Ω → S := ξ
  have hm : Measurable seed := hmξ
  let obs (p : Ω) := (slottedTrace (ω p) slots).map Prod.snd
  have hstatus (k : S) (v : ι ⊕ Bool) : MeasurableSet {p : Ω |
      seqStatus (randBallTests d γ u y ord k) (obs p) = v} :=
    seqStatus_fibre_measurable _ obs slots.length (fun p => by simp [obs,slottedTrace_length])
      (by simpa [obs] using slottedTrace_obs_measurable ω hmω slots 0) v
  have hseed (k : S) : MeasurableSet {p : Ω | seed p = k} := hm (measurableSet_singleton k)
  constructor
  · intro q
    change MeasurableSet {p : Ω | (randBall d γ u y ord).next (seed p) (slottedTrace (ω p) slots) = q}
    apply fibre_measurable_bind seed (fun k p => (randBall d γ u y ord).next k (slottedTrace (ω p) slots))
      hseed
    intro k v
    simp only [randBall_next_exact d γ u y ord k]
    by_cases h : randBallSelected d γ u y ord k = []
    · simp [h]
    · simp only [h, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim some (fun _ => none)) (hstatus k) v
  · change MeasurableSet {p : Ω | (randBall d γ u y ord).accept (seed p) (slottedTrace (ω p) slots) = true}
    apply fibre_measurable_bind seed (fun k p => (randBall d γ u y ord).accept k (slottedTrace (ω p) slots))
      hseed
    intro k v
    simp only [randBall_accept_exact d γ u y ord k]
    by_cases h : randBallSelected d γ u y ord k = []
    · simp [h]
    · simp only [h, if_false]
      exact fibre_measurable_comp _ (fun s : ι ⊕ Bool => s.elim (fun _ => false) id) (hstatus k) v

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem randBall_prob_mem_unit {ι : Type} (d : ι → ι → ℝ) (γ u : ℝ)
    (y : ι × ι → ℝ) (p : ι × ι) (hu : 0 ≤ u) :
    randBallProb d γ u y p ∈ Set.Icc (0:ℝ) 1 := by
  classical
  unfold randBallProb
  split
  · rename_i h
    exact ⟨le_min zero_le_one (mul_nonneg hu h.2.le),min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

noncomputable def randBallBitLaw (π : ℝ) : Measure Bool :=
  Real.toNNReal π • Measure.dirac true + Real.toNNReal (1-π) • Measure.dirac false

theorem randBallBitLaw_probability {π : ℝ} (h : π ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (randBallBitLaw π) := by
  constructor
  simp [randBallBitLaw, Measure.add_apply, Measure.smul_apply]
  change ENNReal.ofReal π + ENNReal.ofReal (1-π) = 1
  rw [
    ← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2)]
  simp


end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem randBall_accepts_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) :
    MeasurableSet {p : (randBall d γ u y ord).Ξ × Tape ι |
      (randBall d γ u y ord).Accepts p.1 p.2} := by
  let T := randBall d γ u y ord
  have hB := randBall_hasBorelTrace d γ u y ord
  have H (qs : List (Option ι)) :=
    hB (T.Ξ × Tape ι) Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa [fixedHistory_slots, slottedTrace] using (H qs).1 q
  have hp (qs : List (Option ι)) : MeasurableSet {p : T.Ξ × Tape ι |
      T.next p.1 (fixedHistory p.2 qs) = none ∧ T.accept p.1 (fixedHistory p.2 qs) = true} := by
    refine (hn qs none).inter ?_
    change MeasurableSet {p : T.Ξ × Tape ι | T.accept p.1 (fixedHistory p.2 qs) = true}
    simp only [fixedHistory_slots]
    exact (H qs).2
  have hs (n : ℕ) := hist_event_measurable_of_fixed_paths T hn
    (fun ξ _ h => T.next ξ h = none ∧ T.accept ξ h = true) hp n
  change MeasurableSet {p : T.Ξ × Tape ι | T.Accepts p.1 p.2}
  have he : {p : T.Ξ × Tape ι | T.Accepts p.1 p.2} =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι |
        T.next p.1 (T.hist p.1 p.2 n) = none ∧ T.accept p.1 (T.hist p.1 p.2 n) = true} := by
    ext p
    simp [Tester.Accepts]
  rw [he]
  exact MeasurableSet.iUnion hs

theorem randBall_private_probability {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) (hu : 0 ≤ u) :
    IsProbabilityMeasure (randBall d γ u y ord).μξ := by
  let μ : (ι × ι) → Measure Bool := fun p => randBallBitLaw (randBallProb d γ u y p)
  letI (p : ι × ι) : IsProbabilityMeasure (μ p) :=
    randBallBitLaw_probability (randBall_prob_mem_unit d γ u y p hu)
  change IsProbabilityMeasure (Measure.pi μ)
  infer_instance


end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem randBall_stopTime_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ u : ℝ) (y : ι × ι → ℝ) (ord : List (ι × ι)) :
    Measurable (fun p : (randBall d γ u y ord).Ξ × Tape ι =>
      ((randBall d γ u y ord).stopTime p.1 p.2 : ℝ≥0∞)) := by
  let T := randBall d γ u y ord
  apply measurable_stopTime_of_fixed_paths T
  intro qs q
  exact (by simpa only [fixedHistory_slots,slottedTrace] using
    (randBall_hasBorelTrace d γ u y ord (T.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q)


end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem exp_four_ge_fortySix : (46 : ℝ) ≤ Real.exp 4 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_third_le_sevenFifths : Real.exp (1/3 : ℝ) ≤ 7/5 := by
  refine (Real.exp_bound' (x := (1/3 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_four_ge_fourThirds : (4/3 : ℝ) ≤ Real.log 4 := by
  apply (Real.exp_le_exp).mp
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have he : Real.exp (4/3 : ℝ) = Real.exp (1/3 : ℝ)^4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  have h := pow_le_pow_left₀ (Real.exp_pos (1/3 : ℝ)).le exp_third_le_sevenFifths 4
  exact h.trans (by norm_num)

theorem ballCoverCost_ge_one {ι : Type} [Fintype ι] [Nonempty ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    1 ≤ ballCoverCost d γ y := by
  classical
  let i : ι := Classical.choice inferInstance
  let s := Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ)
  let t := s.filter (fun p => d i p.1 ≤ d p.1 p.2)
  have he : t = Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2) := by
    ext p
    simp [s,t,Finset.mem_filter]
  have hcov : 1 ≤ ∑ p ∈ t, y p := by rw [he]; exact hy.2 i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hweak : (∑ p ∈ t, y p) ≤ ∑ p ∈ s, y p :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => hy.1 p)
  refine hcov.trans (hweak.trans ?_)
  apply Finset.sum_le_sum
  intro p hp
  have hr : d p.1 p.2 < γ := (Finset.mem_filter.mp hp).2
  have hn : 0 ≤ d p.1 p.2 := by
    have H := hd.2.2 p.1 p.2 p.1
    rw [hd.1 p.1, ← hd.2.1 p.1 p.2] at H
    linarith
  have h0 : 0 < γ - d p.1 p.2 := sub_pos.mpr hr
  have h1 : γ-d p.1 p.2 ≤ 1 := by linarith [hγ.2]
  have hi : 1 ≤ ((γ-d p.1 p.2)^2)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul h1 h1 h0.le zero_le_one]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (hy.1 p)

theorem d3_base_error : 2*Real.exp (-4) ≤ 1/16 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [exp_four_ge_fortySix]

theorem d3_capped_error : 2*Real.exp (-4) + (34:ℝ)/320 ≤ 3/20 := by
  have ht : 2*Real.exp (-4) ≤ (2:ℝ)/46 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) exp_four_ge_fortySix
  linarith

theorem d3_tilt_uncapped (q : ℝ) (hq : q ≤ 1/16) :
    (1-q)/4 + q*4 ≤ 1/2 := by linarith

theorem d3_tilt_capped (q : ℝ) (hq : q ≤ 3/20) :
    (1-q)/(12/5) + q*(12/5) ≤ 5/7 := by linarith

theorem d3_rounds_and_cost (C L : ℝ) (hC : 1 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    let N := ⌈320*C⌉₊
    let m := ⌈3*L⌉₊
    (320*C ≤ (N:ℝ)) ∧ (3*L ≤ (m:ℝ)) ∧
    (N:ℝ)*(m:ℝ) ≤ 1300*C*L ∧ 34*C*(m:ℝ) ≤ 162*C*L := by
  intro N m
  have hN0 : 0 ≤ 320*C := by positivity
  have hm0 : 0 ≤ 3*L := by positivity
  have hN : (N:ℝ) ≤ 321*C := by
    have h := (Nat.ceil_lt_add_one hN0).le
    change (N:ℝ) ≤ 320*C+1 at h
    linarith
  have hm : (m:ℝ) ≤ (15/4)*L := by
    have h := (Nat.ceil_lt_add_one hm0).le
    change (m:ℝ) ≤ 3*L+1 at h
    linarith
  refine ⟨Nat.le_ceil _,Nat.le_ceil _,?_,?_⟩
  · have hh := mul_le_mul hN hm (by positivity : 0 ≤ (m:ℝ)) (by positivity : 0 ≤ 321*C)
    have hCL : 0 ≤ C*L := by positivity
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 34*C)
    have hCL : 0 ≤ C*L := by positivity
    nlinarith

end MetricMinTest.Supplement
end

section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem exp_half_le_two : Real.exp (1/2 : ℝ) ≤ 2 := by
  refine (Real.exp_bound' (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem d3_probability_rounding (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    let L := Real.log (1/δ)
    let m := ⌈2*L⌉₊
    let M := ⌈3*L⌉₊
    (1/2 : ℝ)^m ≤ δ ∧ (5/7 : ℝ)^M ≤ δ ∧ (4/3 : ℝ) ≤ L := by
  intro L m M
  have hL : (4/3:ℝ) ≤ L :=
    log_four_ge_fourThirds.trans (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2])))
  have hδeq : Real.exp (-L) = δ := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  have hsmall : (1/2:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,one_div]
    exact inv_le_inv₀ (by norm_num) (Real.exp_pos _) |>.2 (by simpa only [one_div] using exp_half_le_two)
  have hlarge : (5/7:ℝ) ≤ Real.exp (-(1/3:ℝ)) := by
    rw [Real.exp_neg,show (5/7:ℝ) = (7/5:ℝ)⁻¹ by norm_num]
    exact inv_le_inv₀ (by norm_num) (Real.exp_pos _) |>.2 exp_third_le_sevenFifths
  refine ⟨?_,?_,hL⟩
  · have hm : 2*L ≤ (m:ℝ) := Nat.le_ceil _
    calc
      _ ≤ Real.exp (-(1/2:ℝ))^m := pow_le_pow_left₀ (by norm_num) hsmall _
      _ = Real.exp ((m:ℝ)*(-(1/2:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := hδeq
  · have hm : 3*L ≤ (M:ℝ) := Nat.le_ceil _
    calc
      _ ≤ Real.exp (-(1/3:ℝ))^M := pow_le_pow_left₀ (by norm_num) hlarge _
      _ = Real.exp ((M:ℝ)*(-(1/3:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := hδeq

theorem d3_uncapped_round_cost (C L : ℝ) (hC : 0 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    34*C*(⌈2*L⌉₊ : ℝ) ≤ 100*C*L := by
  have hm := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*L)).le
  have hm' : (⌈2*L⌉₊ : ℝ) ≤ (11/4)*L := by linarith
  have h := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 34*C)
  have hc : 0 ≤ C*L := by positivity
  nlinarith

end MetricMinTest.Supplement
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem randBall_valid_of_errors {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ u δ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (y : ι × ι → ℝ)
    (ord : List (ι × ι)) (hnd : ord.Nodup) (hall : ∀ p, p ∈ ord) (hy : IsBallCover d γ y) (hu : 0 < u)
    (hδ : 2*Real.exp (-u) ≤ δ) : (randBall d γ u y ord).IsValid d γ δ := by
  obtain ⟨hfalse,hreject,_,hstop⟩ := theorem_D_2 d hd γ hγ y hy u hu ord hnd hall
  let T := randBall d γ u y ord
  letI : IsProbabilityMeasure T.μξ := randBall_private_probability d γ u y ord hu.le
  have hm := randBall_accepts_measurable d γ u y ord
  refine ⟨inferInstance,hm,randBall_stopTime_measurable d γ u y ord,fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : T.Ξ × Tape ι | T.stopTime p.1 p.2 = ⊤} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.2 (fun p hp => hstop p.1 p.2 hp)
    change (T.μξ.prod (streamLaw P)) {p : T.Ξ × Tape ι | T.stopTime p.1 p.2 = ⊤} = 0
    rw [he,measure_empty]
  · intro hn
    exact (hfalse P hP hn).trans
      (ENNReal.ofReal_le_ofReal hδ)
  · intro hp
    let μ := T.μξ.prod (streamLaw P)
    let A : Set (T.Ξ × Tape ι) := {p | T.Accepts p.1 p.2}
    have hn : μ Aᶜ ≤ ENNReal.ofReal δ :=
      (hreject P hp).trans
        (ENNReal.ofReal_le_ofReal hδ)
    have he : μ A = 1 - μ Aᶜ := by
      change μ A = 1 - μ Aᶜ
      calc
        _ = μ (Aᶜ)ᶜ := by rw [compl_compl]
        _ = _ := by rw [measure_compl (show MeasurableSet Aᶜ from hm.compl) (measure_ne_top μ _),measure_univ]
    change ENNReal.ofReal (1-δ) ≤ μ A
    rw [he,ENNReal.ofReal_sub 1 (by linarith [Real.exp_pos (-u)]),ENNReal.ofReal_one]
    exact tsub_le_tsub_left hn _

theorem randBall_d3_base_mean {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4))
    (y : ι × ι → ℝ) (ord : List (ι × ι)) (hnd : ord.Nodup) (hall : ∀ p, p ∈ ord)
    (hy : IsBallCover d γ y) (P : Instance ι) (hP : IsPositive d γ P) :
    ∫⁻ p, ((randBall d γ 4 y ord).stopTime p.1 p.2 : ℝ≥0∞)
        ∂((randBall d γ 4 y ord).μξ.prod (streamLaw P)) ≤
      ENNReal.ofReal (34*ballCoverCost d γ y) := by
  refine ((theorem_D_2 d hd γ hγ y hy 4 (by norm_num) ord hnd hall).2.2.1 P hP).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hC := ballCoverCost_ge_one d hd γ hγ y hy
  exact mul_le_mul_of_nonneg_right (by linarith [hγ.2]) (zero_le_one.trans hC)

theorem randBall_d3_truncated_base {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4))
    (y : ι × ι → ℝ) (ord : List (ι × ι)) (hnd : ord.Nodup) (hall : ∀ p, p ∈ ord)
    (hy : IsBallCover d γ y) :
    let N := ⌈320*ballCoverCost d γ y⌉₊
    let T := (randBall d γ 4 y ord).rejectAtCap N
    T.IsValid d γ (3/20) ∧ (∀ ξ ω, T.stopTime ξ ω ≤ (N:ℕ∞)) ∧
    ∀ P : Instance ι, IsPositive d γ P →
      ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P)) ≤
        ENNReal.ofReal (34*ballCoverCost d γ y) := by
  intro N T
  let C := ballCoverCost d γ y
  let δ₀ := 2*Real.exp (-4)
  let ε := (34:ℝ)/320
  let U := randBall d γ 4 y ord
  have hC : 1 ≤ C := ballCoverCost_ge_one d hd γ hγ y hy
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hv : U.IsValid d γ δ₀ := randBall_valid_of_errors d hd γ 4 δ₀ hγ y ord hnd hall hy (by norm_num) le_rfl
  have hm := randBall_d3_base_mean d hd γ hγ y ord hnd hall hy
  have ht := rejectAtCap_valid_of_mean U N hN d γ δ₀ ε (by dsimp [δ₀]; positivity)
    (by norm_num [ε]) hv (by
      intro P hP
      refine (hm P hP).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num [ε])]
      apply ENNReal.ofReal_le_ofReal
      have hh : 320*C ≤ (N:ℝ) := Nat.le_ceil _
      dsimp [ε]
      linarith)
  obtain ⟨hν,hA,hτ,hval⟩ := ht
  exact ⟨⟨hν,hA,hτ,fun P hP =>
      let ⟨hs,hn,hp⟩ := hval P hP
      ⟨hs,fun hv => (hn hv).trans (ENNReal.ofReal_le_ofReal d3_capped_error),
        fun hv => (ENNReal.ofReal_le_ofReal (by linarith [d3_capped_error])).trans (hp hv)⟩⟩,
    rejectAtCap_stopTime_le U N,
    fun P hP => (lintegral_mono fun p : U.Ξ × Tape ι =>
      ENat.toENNReal_strictMono.monotone (by
        change (U.rejectAtCap N).stopTime p.1 p.2 ≤ U.stopTime p.1 p.2
        rw [rejectAtCap_stopTime_eq_min]; exact min_le_left (U.stopTime p.1 p.2) (N : ℕ∞))).trans (hm P hP)⟩

end MetricMinTest.Supplement
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
theorem lintegral_indicator_tilt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ ω, (if ω ∈ A then ENNReal.ofReal r else ENNReal.ofReal r⁻¹) ∂μ =
      ENNReal.ofReal ((1-(μ A).toReal)/r + (μ A).toReal*r) := by
  classical
  let f := A.indicator (fun _ => ENNReal.ofReal r)
  let g := Aᶜ.indicator (fun _ => ENNReal.ofReal r⁻¹)
  have he : (fun ω => if ω ∈ A then ENNReal.ofReal r else ENNReal.ofReal r⁻¹) = fun ω => f ω + g ω := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h,f,g,Set.indicator]
  rw [he,lintegral_add_left (measurable_const.indicator hA)]
  change (∫⁻ ω, f ω ∂μ) + (∫⁻ ω, g ω ∂μ) = _
  rw [show (∫⁻ ω, f ω ∂μ) = ENNReal.ofReal r * μ A from lintegral_indicator_const hA _,
    show (∫⁻ ω, g ω ∂μ) = ENNReal.ofReal r⁻¹ * μ Aᶜ from lintegral_indicator_const hA.compl _]
  have h1 : μ A ≤ 1 := by rw [← measure_univ (μ:=μ)]; exact measure_mono (subset_univ _)
  have ha : ENNReal.ofReal (μ A).toReal = μ A := ENNReal.ofReal_toReal (measure_ne_top μ _)
  have hc : ENNReal.ofReal (1-(μ A).toReal) = μ Aᶜ := by
    rw [measure_compl hA (measure_ne_top μ _),measure_univ]
    have h : (μ A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h1
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,ha,ENNReal.ofReal_one]
  rw [← ha, ← hc, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr),
    ← ENNReal.ofReal_add (by positivity) (by
      have hh : 0 ≤ 1-(μ A).toReal := by
        have h : (μ A).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h1
        linarith
      positivity)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  rw [div_eq_mul_inv]
  ring

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest

/-- Parse a physical history into genuinely finished rounds and the next
requested label. Zero-query rounds are completed immediately, and no
observations are read for a finished round. -/
noncomputable def scanRounds {ι : Type} (T : Tester ι) :
    ℕ → (ℕ → T.Ξ) → List (ι × ℝ) → List Bool × Option ι
  | 0, _, _ => ([], none)
  | k+1, ξ, h =>
    let h₀ := replayUntilStop T (ξ 0) h
    match T.next (ξ 0) h₀ with
    | some j => ([], some j)
    | none =>
      let r := scanRounds T k (fun j => ξ (j+1)) (h.drop h₀.length)
      (T.accept (ξ 0) h₀ :: r.1, r.2)

/-- The physical algorithm does not pad to any preassigned per-round cost. -/
noncomputable abbrev Tester.repeatUnpadded {ι : Type} (T : Tester ι) (k : ℕ) : Tester ι :=
  { Ξ := ℕ → T.Ξ
    μξ := Measure.infinitePi (fun _ : ℕ => T.μξ)
    next := fun ξ h => (scanRounds T k ξ h).2
    accept := fun ξ h => decide (k/2 < ((scanRounds T k ξ h).1.filter id).length) }

theorem replay_append_stopped {ι : Type} (T : Tester ι) (s : T.Ξ)
    (xs zs : List (ι × ℝ)) (ht : T.next s (replayUntilStop T s xs) = none) :
    replayUntilStop T s (xs ++ zs) = replayUntilStop T s xs := by
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc, replayUntilStop_snoc, ih, ht]
    rfl

theorem scanRounds_after_first {ι : Type} (T : Tester ι) (k : ℕ)
    (ξ : ℕ → T.Ξ) (xs zs : List (ι × ℝ))
    (hr : replayUntilStop T (ξ 0) xs = xs) (ht : T.next (ξ 0) xs = none) :
    scanRounds T (k+1) ξ (xs ++ zs) =
      let r := scanRounds T k (fun j => ξ (j+1)) zs
      (T.accept (ξ 0) xs :: r.1, r.2) := by
  have he := (replay_append_stopped T (ξ 0) xs zs (by simpa only [hr] using ht)).trans hr
  simp only [scanRounds, he, ht, List.drop_left]

theorem scanRounds_in_first {ι : Type} (T : Tester ι) (k : ℕ)
    (ξ : ℕ → T.Ξ) (xs : List (ι × ℝ)) (j : ι)
    (hr : replayUntilStop T (ξ 0) xs = xs) (ht : T.next (ξ 0) xs = some j) :
    scanRounds T (k+1) ξ xs = ([],some j) := by
  simp only [scanRounds,hr,ht]

/-- Every finite run has a least physical stopping index. The fallback is
only for the general definition; a finiteness hypothesis rules it out. -/
noncomputable def firstStopIndex {ι : Type} [DecidableEq ι] (T : Tester ι)
    (s : T.Ξ) (ω : Tape ι) : ℕ := by
  classical
  exact if h : ∃ n, T.next s (T.hist s ω n) = none then Nat.find h else 0

theorem exists_stop_of_finite {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) :
    ∃ n, T.next s (T.hist s ω n) = none := by
  classical
  by_contra he
  apply h
  have hf (n : ℕ) : ¬ T.next s (T.hist s ω n) = none := fun hn => he ⟨n,hn⟩
  simp [Tester.stopTime,hf]

theorem firstStopIndex_terminal {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) :
    T.next s (T.hist s ω (firstStopIndex T s ω)) = none := by
  classical
  unfold firstStopIndex
  rw [dif_pos (exists_stop_of_finite T s ω h)]
  exact Nat.find_spec (exists_stop_of_finite T s ω h)

theorem firstStopIndex_before {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) (j : ℕ) (hj : j < firstStopIndex T s ω) :
    T.next s (T.hist s ω j) ≠ none := by
  classical
  unfold firstStopIndex at hj
  rw [dif_pos (exists_stop_of_finite T s ω h)] at hj
  exact Nat.find_min _ hj

theorem stopTime_eq_firstStopIndex {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) :
    T.stopTime s ω = (firstStopIndex T s ω : ℕ∞) := by
  apply le_antisymm
  · exact iInf_le_of_le _ (iInf_le _ (firstStopIndex_terminal T s ω h))
  · apply le_iInf
    intro n
    apply le_iInf
    intro hterm
    exact_mod_cast Nat.le_of_not_gt (fun hn => firstStopIndex_before T s ω h n hn hterm)

theorem hist_length_before_firstStop {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) (n : ℕ) (hn : n ≤ firstStopIndex T s ω) :
    (T.hist s ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hactive := firstStopIndex_before T s ω h n (Nat.lt_of_succ_le hn)
    rw [Tester.hist]
    split
    · rename_i hx
      exact (hactive hx).elim
    · simp [ih ((Nat.le_succ n).trans hn)]

theorem hist_replay_before_firstStop {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ)
    (ω : Tape ι) (h : T.stopTime s ω ≠ ⊤) (n : ℕ) (hn : n ≤ firstStopIndex T s ω) :
    replayUntilStop T s (T.hist s ω n) = T.hist s ω n := by
  have hlen := hist_length_before_firstStop T s ω h n hn
  have hs : selectsPrefix T s (T.hist s ω n) n := by
    refine ⟨hlen.ge,Or.inl hlen.symm,fun j hj => ?_⟩
    rw [hist_take_eq_hist T s ω n j (by omega)]
    exact firstStopIndex_before T s ω h j (hj.trans_le hn)
  rw [replay_eq_selected T s _ n hs]
  exact List.take_of_length_le hlen.le

end MetricMinTest
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest

/-- Mathematical reference computation: terminate one round, then run the
remaining rounds on the table with exactly its used coordinates removed. -/
noncomputable def abstractRounds {ι : Type} [DecidableEq ι] (T : Tester ι) :
    ℕ → (ℕ → T.Ξ) → Tape ι → List (ι × ℝ) × List Bool
  | 0, _, _ => ([],[])
  | k+1, ξ, ω =>
    let h := T.hist (ξ 0) ω (firstStopIndex T (ξ 0) ω)
    let r := abstractRounds T k (fun j => ξ (j+1)) (afterVector (consumedVector h) ω)
    (h ++ r.1, T.accept (ξ 0) h :: r.2)

theorem abstractRounds_votes_length {ι : Type} [DecidableEq ι] (T : Tester ι) (k : ℕ)
    (ξ : ℕ → T.Ξ) (ω : Tape ι) : (abstractRounds T k ξ ω).2.length = k := by
  induction k generalizing ξ ω with
  | zero => rfl
  | succ k ih => simp only [abstractRounds,List.length_cons,ih]

/-- A trace agrees with the physical request rule and the tape's sample clock. -/
def TraceMatches {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ) (ω : Tape ι)
    (xs : List (ι × ℝ)) : Prop :=
  ∀ n : ℕ, ∀ h : n < xs.length,
    T.next ξ (xs.take n) = some xs[n].1 ∧
    xs[n].2 = ω xs[n].1 (streamCount xs[n].1 (xs.take n))

theorem traceMatches_hist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : Tape ι) (n : ℕ) : TraceMatches T ξ ω (T.hist ξ ω n) := by
  intro k hk
  exact ⟨hist_replay_label T ξ ω n k hk,hist_coordinate T ξ ω n k hk⟩

theorem hist_eq_take_of_traceMatches {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : Tape ι) (xs : List (ι × ℝ)) (h : TraceMatches T ξ ω xs) (n : ℕ)
    (hn : n ≤ xs.length) : T.hist ξ ω n = xs.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (by omega)
    have hlt : n < xs.length := by omega
    obtain ⟨hnx,hobs⟩ := h n hlt
    rw [Tester.hist,hp,hnx,List.take_succ_eq_append_getElem hlt]
    change xs.take n ++ [(xs[n].1,ω xs[n].1 (streamCount xs[n].1 (xs.take n)))] = _
    rw [show (xs[n].1,ω xs[n].1 (streamCount xs[n].1 (xs.take n))) = xs[n] from
      Prod.ext rfl hobs.symm]

theorem abstractRounds_traceMatches {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    TraceMatches (T.repeatUnpadded k) ξ ω (abstractRounds T k ξ ω).1 := by
  induction k generalizing ξ ω with
  | zero => intro n hn; simp [abstractRounds] at hn
  | succ k ih =>
    let n₀ := firstStopIndex T (ξ 0) ω
    let h := T.hist (ξ 0) ω n₀
    let ξ' : ℕ → T.Ξ := fun j => ξ (j+1)
    let ω' := afterVector (consumedVector h) ω
    let rest := (abstractRounds T k ξ' ω').1
    have hh : h.length = n₀ := hist_length_before_firstStop T (ξ 0) ω (hfin _ _) _ le_rfl
    have ht : T.next (ξ 0) h = none := firstStopIndex_terminal T (ξ 0) ω (hfin _ _)
    have hr : replayUntilStop T (ξ 0) h = h :=
      hist_replay_before_firstStop T (ξ 0) ω (hfin _ _) _ le_rfl
    change TraceMatches (T.repeatUnpadded (k+1)) ξ ω (h ++ rest)
    intro i hi
    by_cases hlt : i < h.length
    · have hp := traceMatches_hist T (ξ 0) ω n₀ i hlt
      change T.next (ξ 0) (h.take i) = some h[i].1 ∧
        h[i].2 = ω h[i].1 (streamCount h[i].1 (h.take i)) at hp
      rw [List.take_append_of_le_length hlt.le,List.getElem_append_left hlt]
      refine ⟨?_,hp.2⟩
      change (scanRounds T (k+1) ξ (h.take i)).2 = some h[i].1
      have hrep : replayUntilStop T (ξ 0) (h.take i) = h.take i := by
        rw [hist_take_eq_hist T (ξ 0) ω n₀ i hlt.le]
        apply hist_replay_before_firstStop T (ξ 0) ω (hfin _ _)
        omega
      rw [scanRounds_in_first T k ξ _ _ hrep hp.1]
    · have hge : h.length ≤ i := le_of_not_gt hlt
      have hshort : i-h.length < rest.length := by simp only [List.length_append] at hi; omega
      obtain ⟨hrnext,hrobs⟩ := ih ξ' ω' (i-h.length) hshort
      change (scanRounds T k ξ' (rest.take (i-h.length))).2 = some rest[i-h.length].1 at hrnext
      change rest[i-h.length].2 = ω' rest[i-h.length].1
        (streamCount rest[i-h.length].1 (rest.take (i-h.length))) at hrobs
      rw [List.getElem_append_right hge,List.take_append,List.take_of_length_le hge]
      constructor
      · change (scanRounds T (k+1) ξ (h ++ rest.take (i-h.length))).2 = _
        rw [scanRounds_after_first T k ξ h _ hr ht]
        exact hrnext
      · rw [hrobs]
        change ω _ (_+_) = ω _ _
        simp [ω',afterVector,consumedVector,streamCount,List.countP_append]

theorem scanRounds_abstract_final {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    let r := abstractRounds T k ξ ω
    scanRounds T k ξ r.1 = (r.2,none) := by
  intro r
  induction k generalizing ξ ω with
  | zero => rfl
  | succ k ih =>
    let h := T.hist (ξ 0) ω (firstStopIndex T (ξ 0) ω)
    let ξ' : ℕ → T.Ξ := fun j => ξ (j+1)
    let ω' := afterVector (consumedVector h) ω
    let rr := abstractRounds T k ξ' ω'
    have ht : T.next (ξ 0) h = none := firstStopIndex_terminal T (ξ 0) ω (hfin _ _)
    have hr : replayUntilStop T (ξ 0) h = h :=
      hist_replay_before_firstStop T (ξ 0) ω (hfin _ _) _ le_rfl
    change scanRounds T (k+1) ξ (h ++ rr.1) = ((T.accept (ξ 0) h)::rr.2,none)
    rw [scanRounds_after_first T k ξ h rr.1 hr ht]
    have he := ih ξ' ω'
    change scanRounds T k ξ' rr.1 = (rr.2,none) at he
    rw [he]

theorem repeatUnpadded_physical {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    let R := T.repeatUnpadded k
    let r := abstractRounds T k ξ ω
    R.hist ξ ω r.1.length = r.1 ∧
    R.stopTime ξ ω = (r.1.length : ℕ∞) ∧
    (R.Accepts ξ ω ↔ k/2 < (r.2.filter id).length) := by
  intro R r
  have hh := abstractRounds_traceMatches T hfin k ξ ω
  have hhist (n : ℕ) (hn : n ≤ r.1.length) : R.hist ξ ω n = r.1.take n :=
    hist_eq_take_of_traceMatches R ξ ω r.1 hh n hn
  have hf : R.hist ξ ω r.1.length = r.1 := by
    rw [hhist r.1.length le_rfl,List.take_length]
  have hscan : scanRounds T k ξ r.1 = (r.2,none) :=
    scanRounds_abstract_final T hfin k ξ ω
  have ht : R.next ξ (R.hist ξ ω r.1.length) = none := by
    rw [hf]
    exact congrArg Prod.snd hscan
  have hstop : R.stopTime ξ ω = (r.1.length : ℕ∞) := by
    apply le_antisymm
    · exact iInf_le_of_le _ (iInf_le _ ht)
    · apply le_iInf
      intro n
      apply le_iInf
      intro hno
      exact_mod_cast Nat.le_of_not_gt (fun hn => by
        rw [hhist n hn.le,(hh n hn).1] at hno
        cases hno)
  refine ⟨hf,hstop,?_⟩
  have hacc : R.accept ξ (R.hist ξ ω r.1.length) = decide (k/2 < (r.2.filter id).length) := by
    rw [hf]
    change decide (k/2 < ((scanRounds T k ξ r.1).1.filter id).length) = _
    rw [hscan]
  have hlater (m : ℕ) : R.hist ξ ω (r.1.length + m) = R.hist ξ ω r.1.length := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ,Tester.hist,ih,ht]
  constructor
  · rintro ⟨n,hn,ha⟩
    have hp : r.1.length ≤ n := by
      have he : R.stopTime ξ ω ≤ (n : ℕ∞) := iInf_le_of_le _ (iInf_le _ hn)
      rw [hstop] at he
      exact_mod_cast he
    have he : R.hist ξ ω n = R.hist ξ ω r.1.length := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hp
      exact hlater m
    rw [he,hacc] at ha
    exact of_decide_eq_true ha
  · intro h
    exact ⟨_,ht,hacc.trans (decide_eq_true h)⟩

theorem abstractRounds_len_bound {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤) (hN : ∀ s ω, T.stopTime s ω ≤ (N : ℕ∞))
    (k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) : (abstractRounds T k ξ ω).1.length ≤ k*N := by
  induction k generalizing ξ ω with
  | zero => simp [abstractRounds]
  | succ k ih =>
    have hf := hfin (ξ 0) ω
    have hl := hist_length_before_firstStop T (ξ 0) ω hf (firstStopIndex T (ξ 0) ω) le_rfl
    have h0 := hN (ξ 0) ω
    rw [stopTime_eq_firstStopIndex T (ξ 0) ω hf] at h0
    have hle : firstStopIndex T (ξ 0) ω ≤ N := by exact_mod_cast h0
    simp only [abstractRounds,List.length_append,hl,Nat.succ_mul]
    exact (Nat.add_le_add hle (ih _ _)).trans_eq (Nat.add_comm _ _)

end MetricMinTest
end

section
open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem scanRounds_fibre_measurable {ι Ω : Type} [Countable ι] [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ)
    (ξ : Ω → ℕ → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ))
    (v : List Bool × Option ι) :
    MeasurableSet {p | scanRounds T k (ξ p) (slottedTrace (ω p) slots) = v} := by
  classical
  induction k generalizing ξ slots v with
  | zero =>
    change MeasurableSet {p : Ω | (([],none) : List Bool × Option ι) = v}
    exact MeasurableSet.const _
  | succ k ih =>
    let s (p : Ω) := ξ p 0
    have hs : Measurable s := hξ.eval
    let shift (p : Ω) (j : ℕ) := ξ p (j+1)
    have hshift : Measurable shift := measurable_pi_lambda _ (fun j => hξ.eval)
    let h (p : Ω) := slottedTrace (ω p) slots
    let len (p : Ω) := (replayUntilStop T (s p) (h p)).length
    have hlen (i : ℕ) : MeasurableSet {p : Ω | len p = i} := by
      have he : {p : Ω | len p = i} = {p : Ω | selectsPrefix T (s p) (h p) i} := by
        ext p
        obtain ⟨j,hj,hrep⟩ := replay_selected_prefix T (s p) (h p)
        have H : len p = j := by
          change (replayUntilStop T (s p) (h p)).length = j
          rw [hrep,List.length_take,min_eq_left hj.1]
        change len p = i ↔ selectsPrefix T (s p) (h p) i
        rw [H]
        exact ⟨fun h => h ▸ hj,fun hi => selected_prefix_unique T _ _ _ _ hj hi⟩
      rw [he]
      exact selectsPrefix_trace_measurable T hT s ω hs hω slots i
    have hrep (p : Ω) : replayUntilStop T (s p) (h p) = (h p).take (len p) := by
      obtain ⟨j,hj,he⟩ := replay_selected_prefix T (s p) (h p)
      have H : len p = j := by
        change (replayUntilStop T (s p) (h p)).length = j
        rw [he,List.length_take,min_eq_left hj.1]
      rwa [H]
    let nextAt (n : ℕ) (p : Ω) := T.next (s p) ((h p).take n)
    let voteAt (n : ℕ) (p : Ω) := T.accept (s p) ((h p).take n)
    let restAt (n : ℕ) (p : Ω) := scanRounds T k (shift p) ((h p).drop n)
    let result (n : ℕ) (p : Ω) : List Bool × Option ι :=
      match nextAt n p with
      | some j => ([],some j)
      | none => (voteAt n p :: (restAt n p).1, (restAt n p).2)
    have hv (p : Ω) : scanRounds T (k+1) (ξ p) (h p) = result (len p) p := by
      change scanRounds T (k+1) (ξ p) (h p) = _
      unfold scanRounds result nextAt voteAt restAt shift
      change (match T.next (s p) (replayUntilStop T (s p) (h p)) with
        | some j => ([],some j)
        | none =>
          let r := scanRounds T k (fun j => ξ p (j+1))
              ((h p).drop (replayUntilStop T (s p) (h p)).length)
          (T.accept (s p) (replayUntilStop T (s p) (h p)) :: r.1,r.2)) = _
      conv_lhs => rw [show (replayUntilStop T (s p) (h p)).length = len p from rfl, hrep p]
    have hn (n : ℕ) (q : Option ι) : MeasurableSet {p | nextAt n p = q} := by
      simpa only [nextAt,h,slottedTrace_take] using (hT Ω s ω hs hω (slots.take n)).1 q
    have hb (n : ℕ) (b : Bool) : MeasurableSet {p | voteAt n p = b} := by
      have H : MeasurableSet {p | voteAt n p = true} := by
        simpa only [voteAt,h,slottedTrace_take] using (hT Ω s ω hs hω (slots.take n)).2
      cases b
      · have he : {p | voteAt n p = false} = {p | voteAt n p = true}ᶜ := by
          ext p
          cases h' : voteAt n p <;> simp [h']
        rw [he]
        exact H.compl
      · exact H
    have ht (n : ℕ) (z : List Bool × Option ι) : MeasurableSet {p | restAt n p = z} := by
      simpa only [restAt,h,slottedTrace_drop] using ih shift hshift (slots.drop n) z
    have hr (n : ℕ) (z : List Bool × Option ι) : MeasurableSet {p | result n p = z} := by
      unfold result
      refine fibre_measurable_bind (nextAt n)
        (fun q p => match q with
          | some j => ([],some j)
          | none => (voteAt n p :: (restAt n p).1, (restAt n p).2)) (hn n) ?_ z
      intro q z'
      cases q with
      | some j =>
        change MeasurableSet {p : Ω | (([],some j) : List Bool × Option ι) = z'}
        exact MeasurableSet.const _
      | none =>
        exact fibre_measurable_bind (voteAt n)
          (fun b p => (b :: (restAt n p).1,(restAt n p).2)) (hb n)
          (fun b z'' => fibre_measurable_comp (restAt n) (fun r => (b::r.1,r.2)) (ht n) z'') z'

    change MeasurableSet {p | scanRounds T (k+1) (ξ p) (h p) = v}
    simp_rw [hv]
    exact fibre_measurable_bind len result hlen hr v

theorem repeatUnpadded_hasBorelTrace {ι : Type} [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ) :
    (T.repeatUnpadded k).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  let f (p : Ω) := scanRounds T k (ξ p) (slottedTrace (ω p) slots)
  have hf (v : List Bool × Option ι) : MeasurableSet {p | f p = v} :=
    scanRounds_fibre_measurable T hT k ξ ω hξ hω slots v
  constructor
  · intro q
    exact fibre_measurable_comp f Prod.snd hf q
  · exact fibre_measurable_comp f (fun r => decide (k/2 < (r.1.filter id).length)) hf true

theorem repeatUnpadded_StopMeasurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ) :
    let R := T.repeatUnpadded k
    Measurable (fun p : R.Ξ × Tape ι => (R.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro R
  apply measurable_stopTime_of_fixed_paths R
  intro qs q
  simpa only [fixedHistory_slots,slottedTrace] using
    (repeatUnpadded_hasBorelTrace T hT k (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q

theorem repeatUnpadded_AcceptsMeasurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (k : ℕ) :
    let R := T.repeatUnpadded k
    MeasurableSet {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} := by
  intro R
  have H (qs : List (Option ι)) :=
    repeatUnpadded_hasBorelTrace T hT k (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : R.Ξ × Tape ι | R.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa only [fixedHistory_slots,slottedTrace] using (H qs).1 q
  have hp (qs : List (Option ι)) : MeasurableSet {p : R.Ξ × Tape ι |
      R.next p.1 (fixedHistory p.2 qs) = none ∧ R.accept p.1 (fixedHistory p.2 qs) = true} := by
    refine (hn qs none).inter ?_
    change MeasurableSet {p : R.Ξ × Tape ι | R.accept p.1 (fixedHistory p.2 qs) = true}
    simp only [fixedHistory_slots]
    exact (H qs).2
  have hs (n : ℕ) := hist_event_measurable_of_fixed_paths R hn
    (fun ξ _ h => R.next ξ h = none ∧ R.accept ξ h = true) hp n
  have he : {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} =
      ⋃ n : ℕ, {p : R.Ξ × Tape ι |
        R.next p.1 (R.hist p.1 p.2 n) = none ∧ R.accept p.1 (R.hist p.1 p.2 n) = true} := by
    ext p
    simp [Tester.Accepts]
  rw [he]
  exact MeasurableSet.iUnion hs

end MetricMinTest
end

section
open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem rejectAtCap_hasBorelTrace {ι : Type} (T : Tester ι) (hT : T.HasBorelTrace) (N : ℕ) :
    (T.rejectAtCap N).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  have H := hT Ω ξ ω hξ hω slots
  constructor
  · intro j
    change MeasurableSet {p | (if N ≤ (slottedTrace (ω p) slots).length then none
      else T.next (ξ p) (slottedTrace (ω p) slots)) = j}
    simp only [slottedTrace_length]
    by_cases h : N ≤ slots.length
    · simp only [h,if_true]
      exact MeasurableSet.const _
    · simp only [h,if_false]
      exact H.1 j
  · change MeasurableSet {p | (if T.next (ξ p) (slottedTrace (ω p) slots) = none then
      T.accept (ξ p) (slottedTrace (ω p) slots) else false) = true}
    have he : {p | (if T.next (ξ p) (slottedTrace (ω p) slots) = none then
        T.accept (ξ p) (slottedTrace (ω p) slots) else false) = true} =
        {p | T.next (ξ p) (slottedTrace (ω p) slots) = none} ∩
        {p | T.accept (ξ p) (slottedTrace (ω p) slots) = true} := by
      ext p
      by_cases h : T.next (ξ p) (slottedTrace (ω p) slots) = none <;> simp [h]
    rw [he]
    exact (H.1 none).inter H.2

/-- A terminal transcript specifies its first physical stopping time. -/
def finishedAt {ι : Type} (T : Tester ι) (s : T.Ξ) (n : ℕ) (h : List (ι × ℝ)) : Prop :=
  h.length = n ∧ T.next s h = none ∧
    ∀ j < n, T.next s (h.take j) ≠ none

theorem finishedAt_iff_firstStopIndex {ι : Type} [DecidableEq ι] (T : Tester ι)
    (s : T.Ξ) (ω : Tape ι) (hfin : T.stopTime s ω ≠ ⊤) (n : ℕ) :
    finishedAt T s n (T.hist s ω n) ↔ firstStopIndex T s ω = n := by
  constructor
  · intro h
    apply le_antisymm
    · exact Nat.le_of_not_gt (fun hn => firstStopIndex_before T s ω hfin n hn h.2.1)
    · apply Nat.le_of_not_gt
      intro hn
      have hh := hist_take_eq_hist T s ω n (firstStopIndex T s ω) (by rw [h.1]; exact hn.le)
      exact h.2.2 _ hn (by rw [hh]; exact firstStopIndex_terminal T s ω hfin)
  · intro e
    subst n
    have H := hist_length_before_firstStop T s ω hfin _ le_rfl
    refine ⟨H,firstStopIndex_terminal T s ω hfin,fun j hj => ?_⟩
    rw [hist_take_eq_hist T s ω _ j (by rw [H]; exact hj.le)]
    exact firstStopIndex_before T s ω hfin j hj

theorem finishedAt_fixed_trace_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (s : Ω → T.Ξ) (ω : Ω → Tape ι)
    (hs : Measurable s) (hω : Measurable ω) (slots : List (ι × ℕ)) (n : ℕ) :
    MeasurableSet {p | finishedAt T (s p) n (slottedTrace (ω p) slots)} := by
  have H (j : ℕ) : MeasurableSet {p |
      T.next (s p) ((slottedTrace (ω p) slots).take j) = none} := by
    simpa only [slottedTrace_take] using (hT Ω s ω hs hω (slots.take j)).1 none
  let A : Set Ω := {p | (slottedTrace (ω p) slots).length = n}
  let B : Set Ω := {p | T.next (s p) (slottedTrace (ω p) slots) = none}
  have ha : MeasurableSet A := by
    unfold A
    simp only [slottedTrace_length]
    exact MeasurableSet.const _
  have hb : MeasurableSet B := (hT Ω s ω hs hω slots).1 none
  have he : {p | finishedAt T (s p) n (slottedTrace (ω p) slots)} =
      A ∩ (B ∩ ⋂ j : ℕ, {p | j < n → T.next (s p) ((slottedTrace (ω p) slots).take j) ≠ none}) := by
    ext p
    simp [finishedAt,A,B]
  rw [he]
  refine ha.inter (hb.inter (MeasurableSet.iInter fun j => ?_))
  by_cases hj : j < n
  · simp only [hj,true_implies]
    exact (H j).compl
  · simp [hj]

/-- Observable terminal-gate events may additionally record the vote and
the entire per-arm count vector. -/
theorem terminal_gate_measurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (n : ℕ) (S : Set (ℕ × Bool))
    (v : Option (ι → ℕ)) :
    MeasurableSet {p : T.Ξ × Tape ι |
      let h := T.hist p.1 p.2 n
      (v.elim True (fun m => consumedVector h = m)) ∧ finishedAt T p.1 n h ∧ (n,T.accept p.1 h) ∈ S} := by
  classical
  have HB (qs : List (Option ι)) :=
    hT (T.Ξ × Tape ι) Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)
  have hn : ∀ (qs : List (Option ι)) (q : Option ι),
      MeasurableSet {p : T.Ξ × Tape ι | T.next p.1 (fixedHistory p.2 qs) = q} := by
    intro qs q
    simpa only [fixedHistory_slots,slottedTrace] using (HB qs).1 q
  refine hist_event_measurable_of_fixed_paths T hn
    (fun s _ h => (v.elim True (fun m => consumedVector h = m)) ∧ finishedAt T s n h ∧ (n,T.accept s h) ∈ S)
      (fun qs => ?_) n
  have hc (p : T.Ξ × Tape ι) :
      consumedVector (fixedHistory p.2 qs) = consumedVector (fixedHistory (fun _ _ => 0) qs) := by
    funext j
    exact fixedHistory_count_const j p.2 _ qs
  simp_rw [hc]
  refine (MeasurableSet.const _).inter ?_
  have hstop : MeasurableSet {p : T.Ξ × Tape ι |
      finishedAt T p.1 n (fixedHistory p.2 qs)} := by
    simpa only [fixedHistory_slots,slottedTrace] using
      finishedAt_fixed_trace_measurable T hT (Prod.fst : T.Ξ × Tape ι → T.Ξ)
        Prod.snd measurable_fst measurable_snd (fixedSlots qs) n
  refine hstop.inter ?_
  let B : Set (T.Ξ × Tape ι) := {p | T.accept p.1 (fixedHistory p.2 qs) = true}
  have hb : MeasurableSet B := by
    simpa only [B,fixedHistory_slots,slottedTrace] using (HB qs).2
  have he : {p : T.Ξ × Tape ι | (n,T.accept p.1 (fixedHistory p.2 qs)) ∈ S} =
      (B ∩ {p | (n,true) ∈ S}) ∪ (Bᶜ ∩ {p | (n,false) ∈ S}) := by
    ext p
    cases hv : T.accept p.1 (fixedHistory p.2 qs) <;> simp [B,hv]
  change MeasurableSet {p : T.Ξ × Tape ι | (n,T.accept p.1 (fixedHistory p.2 qs)) ∈ S}
  rw [he]
  exact (hb.inter (MeasurableSet.const _)).union (hb.compl.inter (MeasurableSet.const _))

noncomputable def roundOutput {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ) (ω : Tape ι) :
    ℕ × Bool :=
  let n := firstStopIndex T s ω
  (n, T.accept s (T.hist s ω n))

noncomputable def roundUnread {ι : Type} [DecidableEq ι] (T : Tester ι) (s : T.Ξ) (ω : Tape ι) :
    Tape ι :=
  afterVector (consumedVector (T.hist s ω (firstStopIndex T s ω))) ω

theorem roundOutput_measurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤) :
    Measurable (fun p : T.Ξ × Tape ι => roundOutput T p.1 p.2) := by
  intro S hS
  have he : (fun p : T.Ξ × Tape ι => roundOutput T p.1 p.2) ⁻¹' S =
      ⋃ n : ℕ, {p : T.Ξ × Tape ι |
        finishedAt T p.1 n (T.hist p.1 p.2 n) ∧ (n,T.accept p.1 (T.hist p.1 p.2 n)) ∈ S} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq,
      finishedAt_iff_firstStopIndex T p.1 p.2 (hfin _ _)]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨n,rfl,h⟩; exact h
  rw [he]
  exact MeasurableSet.iUnion (fun n => by
    simpa only [Option.elim_none,true_and] using
      terminal_gate_measurable T hT n S none)

theorem roundUnread_measurable {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤) :
    Measurable (fun p : T.Ξ × Tape ι => roundUnread T p.1 p.2) := by
  intro A hA
  have he : (fun p : T.Ξ × Tape ι => roundUnread T p.1 p.2) ⁻¹' A =
      ⋃ n : ℕ, ⋃ m : ι → ℕ, {p : T.Ξ × Tape ι |
        consumedVector (T.hist p.1 p.2 n) = m ∧ finishedAt T p.1 n (T.hist p.1 p.2 n)}
          ∩ {p | afterVector m p.2 ∈ A} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,
      finishedAt_iff_firstStopIndex T p.1 p.2 (hfin _ _)]
    constructor
    · intro h; exact ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨n,m,⟨h,rfl⟩,hs⟩
      change afterVector (consumedVector (T.hist p.1 p.2 (firstStopIndex T p.1 p.2))) p.2 ∈ A
      rwa [h]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => by
    refine (?_ : MeasurableSet {_p : T.Ξ × Tape ι | _}).inter
      ((afterVector_measurable m).comp measurable_snd hA)
    simpa only [Option.elim_some, Set.mem_univ, and_true] using
      terminal_gate_measurable T hT n Set.univ (some m)

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem roundOutput_vote_iff_accepts {ι : Type} [DecidableEq ι] (T : Tester ι)
    (s : T.Ξ) (ω : Tape ι) (hfin : T.stopTime s ω ≠ ⊤) :
    (roundOutput T s ω).2 = true ↔ T.Accepts s ω := by
  let n := firstStopIndex T s ω
  have ht := firstStopIndex_terminal T s ω hfin
  constructor
  · intro hn
    exact ⟨n,ht,hn⟩
  · rintro ⟨j,hj,hvote⟩
    have hge : n ≤ j := Nat.le_of_not_gt (fun hl => firstStopIndex_before T s ω hfin j hl hj)
    change T.accept s (T.hist s ω n) = true
    rw [← hist_const_after_terminal T s ω n j hge ht]
    exact hvote

/-- At fixed private seed, the observed (duration, vote) and the unused table
have their product law. In particular, even a long round does not make the
unread data of a frequently sampled arm stale. -/
theorem round_fixedSeed_law {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (s : T.Ξ) :
    let μ := streamLaw P
    μ.map (fun ω => (roundOutput T s ω,roundUnread T s ω)) =
      (μ.map (roundOutput T s)).prod μ := by
  classical
  intro μ
  have hm : Measurable (fun ω : Tape ι => (s,ω)) := measurable_const.prodMk measurable_id
  have hmO : Measurable (roundOutput T s) := (roundOutput_measurable T hT hfin).comp hm
  have hmR : Measurable (roundUnread T s) := (roundUnread_measurable T hT hfin).comp hm
  haveI : IsFiniteMeasure (μ.map (roundOutput T s)) := by
    infer_instance
  symm
  apply Measure.prod_eq
  intro S E hS hE
  rw [Measure.map_apply (hmO.prodMk hmR) (hS.prod hE), Measure.map_apply hmO hS]
  let Q (n : ℕ) (h : List (ι × ℝ)) := finishedAt T s n h ∧ (n,T.accept s h) ∈ S
  have hQ (n : ℕ) : MeasurableSet {ω : Tape ι | Q n (T.hist s ω n)} := by
    have H : MeasurableSet {p : T.Ξ × Tape ι | finishedAt T p.1 n (T.hist p.1 p.2 n) ∧ (n,T.accept p.1 (T.hist p.1 p.2 n)) ∈ S} := by
      simpa only [Option.elim_none,true_and] using terminal_gate_measurable T hT n S none
    exact hm H
  have hG (n : ℕ) (m : ι → ℕ) :
      MeasurableSet {ω : Tape ι | consumedVector (T.hist s ω n) = m ∧ Q n (T.hist s ω n)} := by
    have H : MeasurableSet {p : T.Ξ × Tape ι |
        consumedVector (T.hist p.1 p.2 n) = m ∧ finishedAt T p.1 n (T.hist p.1 p.2 n) ∧ (n,T.accept p.1 (T.hist p.1 p.2 n)) ∈ S} := by
      simpa only [Option.elim_some] using terminal_gate_measurable T hT n S (some m)
    exact hm H
  have hd : Pairwise (Disjoint on (fun n : ℕ => {ω : Tape ι | Q n (T.hist s ω n)})) := by
    intro n j hj
    exact Set.disjoint_left.mpr fun ω hn h' =>
      hj (((finishedAt_iff_firstStopIndex T s ω (hfin s ω) n).1 hn.1).symm.trans
        ((finishedAt_iff_firstStopIndex T s ω (hfin s ω) j).1 h'.1))
  have h1 : (fun ω => (roundOutput T s ω,roundUnread T s ω)) ⁻¹' (S ×ˢ E) =
      {ω | ∃ n, Q n (T.hist s ω n) ∧ afterVector (consumedVector (T.hist s ω n)) ω ∈ E} := by
    ext ω
    have H (n : ℕ) := finishedAt_iff_firstStopIndex T s ω (hfin s ω) n
    change (roundOutput T s ω ∈ S ∧ roundUnread T s ω ∈ E) ↔ _
    simp only [Set.mem_ofPred_eq,Q,H]
    constructor
    · rintro ⟨hO,hR⟩; exact ⟨_,⟨rfl,hO⟩,hR⟩
    · rintro ⟨n,⟨rfl,hO⟩,hR⟩; exact ⟨hO,hR⟩
  have h2 : (roundOutput T s) ⁻¹' S = {ω | ∃ n, Q n (T.hist s ω n)} := by
    ext ω
    have H (n : ℕ) := finishedAt_iff_firstStopIndex T s ω (hfin s ω) n
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Q,H]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨n,rfl,h⟩; exact h
  rw [h1,h2]
  exact adaptive_stopped_suffix_event_factor T s P Q E hE hQ hG hd

theorem lintegral_fixedSeed_split {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (s : T.Ξ) (f : ℕ × Bool → ℝ≥0∞) (g : Tape ι → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    let μ := streamLaw P
    ∫⁻ ω, f (roundOutput T s ω) * g (roundUnread T s ω) ∂μ =
      (∫⁻ ω, f (roundOutput T s ω) ∂μ) * (∫⁻ ω, g ω ∂μ) := by
  intro μ
  have hm : Measurable (fun ω : Tape ι => (s,ω)) := measurable_const.prodMk measurable_id
  have hmO : Measurable (roundOutput T s) := (roundOutput_measurable T hT hfin).comp hm
  have hmR : Measurable (roundUnread T s) := (roundUnread_measurable T hT hfin).comp hm
  have hfg : Measurable (fun p : (ℕ × Bool) × Tape ι => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫⁻ p, f p.1 * g p.2 ∂(μ.map (fun ω => (roundOutput T s ω,roundUnread T s ω))) :=
      (lintegral_map hfg (hmO.prodMk hmR)).symm
    _ = ∫⁻ p, f p.1 * g p.2 ∂((μ.map (roundOutput T s)).prod μ) := by
      rw [round_fixedSeed_law T hT hfin P s]
    _ = (∫⁻ o, f o ∂(μ.map (roundOutput T s))) * ∫⁻ ω, g ω ∂μ :=
      lintegral_prod_mul hf.aemeasurable hg.aemeasurable
    _ = _ := by rw [lintegral_map hf hmO]

theorem lintegral_fixedSeed_unread {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (s : T.Ξ) (g : Tape ι → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (roundUnread T s ω) ∂(streamLaw P) = ∫⁻ ω, g ω ∂(streamLaw P) := by
  simpa using lintegral_fixedSeed_split T hT hfin P s (fun _ => 1) g measurable_const hg

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem abstractRounds_length_measurable {ι Ω : Type} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (k : ℕ) (ξ : Ω → ℕ → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) :
    Measurable (fun p => ((abstractRounds T k (ξ p) (ω p)).1.length : ℝ≥0∞)) := by
  induction k generalizing ξ ω with
  | zero =>
    simp only [abstractRounds,List.length_nil,Nat.cast_zero]
    exact measurable_const
  | succ k ih =>
    let pair (p : Ω) : T.Ξ × Tape ι := (ξ p 0,ω p)
    have hpair : Measurable pair := hξ.eval.prodMk hω
    let shift (p : Ω) (j : ℕ) := ξ p (j+1)
    have hshift : Measurable shift := measurable_pi_lambda _ (fun j => hξ.eval)
    let w (p : Ω) := roundUnread T (ξ p 0) (ω p)
    have hw : Measurable w := (roundUnread_measurable T hT hfin).comp hpair
    have hc : Measurable (fun p => (firstStopIndex T (ξ p 0) (ω p) : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp
        ((roundOutput_measurable T hT hfin).comp hpair).fst
    have hr := ih shift w hshift hw
    have he (p : Ω) : (abstractRounds T (k+1) (ξ p) (ω p)).1.length =
        firstStopIndex T (ξ p 0) (ω p) + (abstractRounds T k (shift p) (w p)).1.length := by
      simp only [abstractRounds,List.length_append]
      rw [hist_length_before_firstStop T _ _ (hfin _ _) _ le_rfl]
      rfl
    simp_rw [he,Nat.cast_add]
    exact hc.add hr

theorem abstractRounds_product_measurable {ι Ω : Type} [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (g : Bool → ℝ≥0∞) (k : ℕ) (ξ : Ω → ℕ → T.Ξ) (ω : Ω → Tape ι)
    (hξ : Measurable ξ) (hω : Measurable ω) :
    Measurable (fun p => ((abstractRounds T k (ξ p) (ω p)).2.map g).prod) := by
  induction k generalizing ξ ω with
  | zero =>
    change Measurable (fun _ : Ω => (1 : ℝ≥0∞))
    exact measurable_const
  | succ k ih =>
    let pair (p : Ω) : T.Ξ × Tape ι := (ξ p 0,ω p)
    have hpair : Measurable pair := hξ.eval.prodMk hω
    let shift (p : Ω) (j : ℕ) := ξ p (j+1)
    have hshift : Measurable shift := measurable_pi_lambda _ (fun j => hξ.eval)
    let w (p : Ω) := roundUnread T (ξ p 0) (ω p)
    have hw : Measurable w := (roundUnread_measurable T hT hfin).comp hpair
    have hg : Measurable (fun p => g (roundOutput T (ξ p 0) (ω p)).2) :=
      (Measurable.of_discrete (f := g)).comp ((roundOutput_measurable T hT hfin).comp hpair).snd
    have hr := ih shift w hshift hw
    exact hg.mul hr

theorem lintegral_fixedSeeds_length {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (k : ℕ) (ξ : ℕ → T.Ξ) :
    let μ := streamLaw P
    ∫⁻ ω, ((abstractRounds T k ξ ω).1.length : ℝ≥0∞) ∂μ =
      ∑ j ∈ Finset.range k, ∫⁻ ω, (T.stopTime (ξ j) ω : ℝ≥0∞) ∂μ := by
  intro μ
  induction k generalizing ξ with
  | zero => simp [abstractRounds]
  | succ k ih =>
    let s := ξ 0
    let shift (j : ℕ) := ξ (j+1)
    let g (ω : Tape ι) := ((abstractRounds T k shift ω).1.length : ℝ≥0∞)
    let f (ω : Tape ι) := (firstStopIndex T s ω : ℝ≥0∞)
    have hg : Measurable g :=
      abstractRounds_length_measurable T hT hfin k (fun _ => shift) id measurable_const measurable_id
    have hf : Measurable f :=
      (Measurable.of_discrete (f:=fun n : ℕ => (n : ℝ≥0∞))).comp
        (((roundOutput_measurable T hT hfin).comp (measurable_const.prodMk measurable_id)).fst)
    have he (ω : Tape ι) : ((abstractRounds T (k+1) ξ ω).1.length : ℝ≥0∞) =
        f ω + g (roundUnread T s ω) := by
      simp only [abstractRounds,List.length_append,Nat.cast_add]
      rw [hist_length_before_firstStop T _ _ (hfin _ _) _ le_rfl]
      rfl
    simp_rw [he]
    rw [lintegral_add_left hf,lintegral_fixedSeed_unread T hT hfin P s g hg]
    rw [show (∫⁻ ω,f ω ∂μ) = ∫⁻ ω, (T.stopTime s ω : ℝ≥0∞) ∂μ by
      simp only [f, stopTime_eq_firstStopIndex T s _ (hfin _ _),ENat.toENNReal_coe]]
    rw [show (∫⁻ ω,g ω ∂μ) = ∑ j ∈ Finset.range k,
        ∫⁻ ω, (T.stopTime (shift j) ω : ℝ≥0∞) ∂μ from ih shift]
    rw [Finset.sum_range_succ']
    exact add_comm _ _

theorem lintegral_fixedSeeds_product {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (P : Instance ι) (f : Bool → ℝ≥0∞) (k : ℕ) (ξ : ℕ → T.Ξ) :
    let μ := streamLaw P
    ∫⁻ ω, ((abstractRounds T k ξ ω).2.map f).prod ∂μ =
      ∏ j ∈ Finset.range k, ∫⁻ ω, f (roundOutput T (ξ j) ω).2 ∂μ := by
  intro μ
  induction k generalizing ξ with
  | zero => simp [abstractRounds]
  | succ k ih =>
    let s := ξ 0
    let shift (j : ℕ) := ξ (j+1)
    let g (ω : Tape ι) := ((abstractRounds T k shift ω).2.map f).prod
    have hg : Measurable g :=
      abstractRounds_product_measurable T hT hfin f k (fun _ => shift) id measurable_const measurable_id
    have hf : Measurable (fun p : ℕ × Bool => f p.2) :=
      (Measurable.of_discrete (f:=f)).comp measurable_snd
    have he (ω : Tape ι) : ((abstractRounds T (k+1) ξ ω).2.map f).prod =
        f (roundOutput T s ω).2 * g (roundUnread T s ω) := rfl
    simp_rw [he]
    rw [lintegral_fixedSeed_split T hT hfin P s (fun p => f p.2) g hf hg]
    rw [show (∫⁻ ω,g ω ∂μ) = ∏ j ∈ Finset.range k,
      ∫⁻ ω, f (roundOutput T (shift j) ω).2 ∂μ from ih shift]
    rw [Finset.prod_range_succ']
    exact mul_comm _ _

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem repeatUnpadded_length_expectation {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (k : ℕ) :
    let R := T.repeatUnpadded k
    (∫⁻ p, (R.stopTime p.1 p.2 : ℝ≥0∞) ∂(R.μξ.prod (streamLaw P))) =
      (k : ℝ≥0∞) * ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P)) := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := streamLaw P
  let τ := Measure.infinitePi (fun _ : ℕ => T.μξ)
  let f (s : T.Ξ) (ω : Tape ι) := (T.stopTime s ω : ℝ≥0∞)
  let m (s : T.Ξ) := ∫⁻ ω, f s ω ∂μ
  have hf : Measurable (fun p : T.Ξ × Tape ι => f p.1 p.2) := by
    have H := (Measurable.of_discrete (f:=fun n : ℕ => (n : ℝ≥0∞))).comp
      (roundOutput_measurable T hT hfin).fst
    simpa only [f, Function.comp_def, roundOutput, stopTime_eq_firstStopIndex T _ _ (hfin _ _),ENat.toENNReal_coe] using H
  have hm : Measurable m := hf.lintegral_prod_right'
  rw [lintegral_prod _ (repeatUnpadded_StopMeasurable T hT k).aemeasurable]
  change (∫⁻ ξ, ∫⁻ ω, (R.stopTime ξ ω : ℝ≥0∞) ∂μ ∂τ) = _
  have he (ξ : ℕ → T.Ξ) (ω : Tape ι) : (R.stopTime ξ ω : ℝ≥0∞) =
      ((abstractRounds T k ξ ω).1.length : ℝ≥0∞) := by
    have h := (repeatUnpadded_physical T hfin k ξ ω).2.1
    change R.stopTime ξ ω = _ at h
    rw [h,ENat.toENNReal_coe]
  rw [show (∫⁻ ξ, ∫⁻ ω, (R.stopTime ξ ω : ℝ≥0∞) ∂μ ∂τ) =
      (∫⁻ ξ, ∑ j ∈ Finset.range k,m (ξ j) ∂τ) by
    apply lintegral_congr
    intro ξ
    exact (lintegral_congr (he ξ)).trans (lintegral_fixedSeeds_length T hT hfin P k ξ)]
  change (∫⁻ ξ, ∑ j ∈ Finset.range k, m (ξ j) ∂τ) = _
  rw [lintegral_finsetSum (μ:=τ) (f:=fun (j : ℕ) (ξ : ℕ → T.Ξ) => m (ξ j)) (Finset.range k)
    (fun j _ => hm.comp (measurable_pi_apply j))]
  have h (j : ℕ) : (∫⁻ ξ, m (ξ j) ∂τ) = ∫⁻ s, m s ∂T.μξ := by
    rw [← lintegral_map hm (measurable_pi_apply j),Measure.infinitePi_map_eval]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,lintegral_prod _ hf.aemeasurable]
  all_goals rfl

theorem repeatUnpadded_product_expectation {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (g : Bool → ℝ≥0∞) (k : ℕ) :
    let R := T.repeatUnpadded k
    (∫⁻ p, ((abstractRounds T k p.1 p.2).2.map g).prod ∂(R.μξ.prod (streamLaw P))) =
      (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂(T.μξ.prod (streamLaw P))) ^ k := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := streamLaw P
  let τ := Measure.infinitePi (fun _ : ℕ => T.μξ)
  let f (s : T.Ξ) (ω : Tape ι) := g (roundOutput T s ω).2
  let m (s : T.Ξ) := ∫⁻ ω, f s ω ∂μ
  have hf : Measurable (fun p : T.Ξ × Tape ι => f p.1 p.2) :=
    (Measurable.of_discrete (f:=g)).comp (roundOutput_measurable T hT hfin).snd
  have hm : Measurable m := hf.lintegral_prod_right'
  let X (j : ℕ) (ξ : ℕ → T.Ξ) := m (ξ j)
  have hind : iIndepFun X τ :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => T.μξ) (X:=fun _ s => m s) (fun _ => hm)
  have hM : Measurable (fun p : R.Ξ × Tape ι => ((abstractRounds T k p.1 p.2).2.map g).prod) :=
    abstractRounds_product_measurable T hT hfin g k Prod.fst Prod.snd measurable_fst measurable_snd
  rw [lintegral_prod _ hM.aemeasurable]
  change (∫⁻ ξ, ∫⁻ ω, ((abstractRounds T k ξ ω).2.map g).prod ∂μ ∂τ) = _
  rw [show (∫⁻ ξ, ∫⁻ ω, ((abstractRounds T k ξ ω).2.map g).prod ∂μ ∂τ) =
      (∫⁻ ξ, ∏ j ∈ Finset.range k,X j ξ ∂τ) by
    exact lintegral_congr (lintegral_fixedSeeds_product T hT hfin P g k)]
  change (∫⁻ ξ, ∏ j ∈ Finset.range k, X j ξ ∂τ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ X hind (fun j => hm.comp (measurable_pi_apply j))]
  have h (j : ℕ) : (∫⁻ ξ, X j ξ ∂τ) = ∫⁻ s, m s ∂T.μξ := by
    change (∫⁻ ξ, m (ξ j) ∂τ) = _
    rw [← lintegral_map hm (measurable_pi_apply j),Measure.infinitePi_map_eval]
  simp_rw [h]
  rw [Finset.prod_const,Finset.card_range,lintegral_prod _ hf.aemeasurable]
  all_goals rfl

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

/-- A multiplicative tilt of the votes is at least 1 whenever at least
half the votes have the designated error value. -/
theorem list_tilt_one_le (L : List Bool) (bad : Bool) (r : ℝ) (hr : 1 ≤ r)
    (hbad : L.length ≤ 2*(L.filter (fun b => decide (b = bad))).length) :
    1 ≤ (L.map (fun b => ENNReal.ofReal (if b = bad then r else r⁻¹))).prod := by
  let f (b : Bool) := decide (b = bad)
  have he (K : List Bool) : (K.map (fun b => ENNReal.ofReal (if b = bad then r else r⁻¹))).prod =
      (ENNReal.ofReal r) ^ (K.filter f).length *
        (ENNReal.ofReal r⁻¹) ^ (K.filter (fun b => !(f b))).length := by
    induction K with
    | nil => simp
    | cons b K ih =>
      by_cases h : b = bad <;>
        simp [List.filter, f, h, ih, pow_succ, mul_assoc,mul_left_comm,mul_comm]
  rw [he]
  have hcard := List.length_eq_length_filter_add (l:=L) f
  change L.length ≤ 2*(L.filter f).length at hbad
  have hc : (L.filter (fun b => !(f b))).length ≤ (L.filter f).length := by omega
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_pow (inv_nonneg.mpr hr0.le),
    ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr0 _)]
  simpa only [one_mul] using pow_le_pow_right₀ hr hc

theorem unpadded_bad_majority_bound {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (k : ℕ)
    (bad : Bool) (ε r c : ℝ) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (hbase : (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = bad} ≤ ENNReal.ofReal ε)
    (hc : ∀ q : ℝ, q ≤ ε → (1-q)/r + q*r ≤ c) :
    let R := T.repeatUnpadded k
    (R.μξ.prod (streamLaw P))
      {p | k ≤ 2 * (((abstractRounds T k p.1 p.2).2.filter (fun b => decide (b = bad))).length)}
        ≤ (ENNReal.ofReal c)^k := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := T.μξ.prod (streamLaw P)
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = bad}
  let g (b : Bool) := ENNReal.ofReal (if b = bad then r else r⁻¹)
  have hA : MeasurableSet A := (roundOutput_measurable T hT hfin).snd (measurableSet_singleton _)
  have hq : (μ A).toReal ≤ ε := by
    have H := ENNReal.toReal_mono (by simp : ENNReal.ofReal ε ≠ ⊤) hbase
    rwa [ENNReal.toReal_ofReal hε] at H
  have hg : (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂μ) ≤ ENNReal.ofReal c := by
    have he := lintegral_indicator_tilt μ A hA r (zero_le_one.trans hr)
    refine (Eq.trans ?_ he).le.trans (ENNReal.ofReal_le_ofReal (hc _ hq))
    apply lintegral_congr
    intro p
    have hmem : p ∈ A ↔ (roundOutput T p.1 p.2).2 = bad := Iff.rfl
    by_cases h : p ∈ A
    · rw [if_pos h]; simp [g,hmem.mp h]
    · rw [if_neg h]; simp [g,mt hmem.mpr h]
  have hm : Measurable (fun p : R.Ξ × Tape ι => ((abstractRounds T k p.1 p.2).2.map g).prod) :=
    abstractRounds_product_measurable T hT hfin g k Prod.fst Prod.snd measurable_fst measurable_snd
  calc
    _ ≤ ∫⁻ p, ((abstractRounds T k p.1 p.2).2.map g).prod ∂(R.μξ.prod (streamLaw P)) := by
      apply meas_le_lintegral₀ hm.aemeasurable
      intro p hp
      have hh := abstractRounds_votes_length T k p.1 p.2
      exact list_tilt_one_le (abstractRounds T k p.1 p.2).2 bad r hr (hh.symm ▸ hp)
    _ = (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂μ)^k :=
      repeatUnpadded_product_expectation T hT hfin hν P g k
    _ ≤ _ := pow_le_pow_left' hg _

/-- Error carry-through for the actual unpadded physical majority tester. -/
theorem repeatUnpadded_valid_of_tilt {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (d : ι → ι → ℝ) (γ ε δ r c : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hr : 1 ≤ r) (hc : ∀ q : ℝ, q ≤ ε → (1-q)/r + q*r ≤ c)
    (hpow : (ENNReal.ofReal c)^k ≤ ENNReal.ofReal δ) (hv : T.IsValid d γ ε) :
    (T.repeatUnpadded k).IsValid d γ δ := by
  classical
  let R := T.repeatUnpadded k
  obtain ⟨hν,hA,hτ,hval⟩ := hv
  letI : IsProbabilityMeasure T.μξ := hν
  have hR : IsProbabilityMeasure R.μξ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => T.μξ))
    infer_instance
  letI : IsProbabilityMeasure R.μξ := hR
  have hRA := repeatUnpadded_AcceptsMeasurable T hT k
  refine ⟨hR,hRA,repeatUnpadded_StopMeasurable T hT k,fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : R.Ξ × Tape ι | R.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      have hh := (repeatUnpadded_physical T hfin k p.1 p.2).2.1
      change R.stopTime p.1 p.2 = _ at hh
      change R.stopTime p.1 p.2 = ⊤ at hp
      rw [hh] at hp
      exact ENat.natCast_ne_top _ hp
    change (R.μξ.prod (streamLaw P)) _ = 0
    rw [he,measure_empty]
  · intro hn
    have hb : (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = true} ≤ ENNReal.ofReal ε := by
      simp_rw [roundOutput_vote_iff_accepts T _ _ (hfin _ _)]
      exact (hval P hP).2.1 hn
    have hh := unpadded_bad_majority_bound T hT hfin hν P k true ε r c hε hr hb hc
    let B : Set (R.Ξ × Tape ι) :=
      {p | k ≤ 2 * (((abstractRounds T k p.1 p.2).2.filter (fun b => decide (b = true))).length)}
    refine (measure_mono (μ:=R.μξ.prod (streamLaw P)) (t:=B) ?_).trans (hh.trans hpow)
    intro p hp
    have h := (repeatUnpadded_physical T hfin k p.1 p.2).2.2.mp hp
    have he : (fun b : Bool => decide (b = true)) = id := by funext b; cases b <;> rfl
    simp only [B,Set.mem_ofPred_eq,he]
    omega
  · intro hp
    let μ := T.μξ.prod (streamLaw P)
    let A : Set (T.Ξ × Tape ι) := {p | T.Accepts p.1 p.2}
    let A' : Set (R.Ξ × Tape ι) := {p | R.Accepts p.1 p.2}
    let μ' := R.μξ.prod (streamLaw P)
    have hpos : ENNReal.ofReal (1-ε) ≤ μ A := (hval P hP).2.2 hp
    have hb : μ {p | (roundOutput T p.1 p.2).2 = false} ≤ ENNReal.ofReal ε := by
      have he : {p : T.Ξ × Tape ι | (roundOutput T p.1 p.2).2 = false} = Aᶜ := by
        ext p
        change (roundOutput T p.1 p.2).2 = false ↔ ¬ T.Accepts p.1 p.2
        rw [← roundOutput_vote_iff_accepts T p.1 p.2 (hfin _ _)]
        cases (roundOutput T p.1 p.2).2 <;> simp
      rw [he,measure_compl hA (measure_ne_top μ _),measure_univ]
      have h := tsub_le_tsub_left hpos (1 : ℝ≥0∞)
      refine h.trans ?_
      rw [ENNReal.ofReal_sub 1 hε,ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel (by simp) (by simpa using ENNReal.ofReal_le_ofReal hε1)]
    have hh := unpadded_bad_majority_bound T hT hfin hν P k false ε r c hε hr hb hc
    let B : Set (R.Ξ × Tape ι) :=
      {p | k ≤ 2 * (((abstractRounds T k p.1 p.2).2.filter (fun b => decide (b = false))).length)}
    have hcA : μ' A'ᶜ ≤ ENNReal.ofReal δ := by
      refine (measure_mono (μ:=μ') (t:=B) ?_).trans (hh.trans hpow)
      intro p hn
      let L := (abstractRounds T k p.1 p.2).2
      have hv : ¬ (k/2 < (L.filter id).length) :=
        fun h => hn ((repeatUnpadded_physical T hfin k p.1 p.2).2.2.mpr h)
      have he : (fun b : Bool => decide (b = false)) = fun b => !b := by funext b; cases b <;> rfl
      have H : L.length = k := abstractRounds_votes_length T k p.1 p.2
      have hf := List.length_eq_length_filter_add (l:=L) id
      change k ≤ 2*(L.filter (fun b => decide (b = false))).length
      rw [he]
      simp only [id_eq] at hf
      omega
    have hcmp : μ' A' = 1 - μ' A'ᶜ := by
      calc
        _ = μ' (A'ᶜ)ᶜ := by rw [compl_compl]
        _ = _ := by rw [measure_compl (show MeasurableSet A'ᶜ from hRA.compl) (measure_ne_top μ' _), measure_univ]
    change ENNReal.ofReal (1-δ) ≤ μ' A'
    rw [hcmp,ENNReal.ofReal_sub 1 hδ,ENNReal.ofReal_one]
    exact tsub_le_tsub_left hcA _

end MetricMinTest
end

open MeasureTheory MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem d3_mean_of_repetition {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (d : ι → ι → ℝ) (γ C K : ℝ) (k : ℕ)
    (hm : ∀ P : Instance ι, IsPositive d γ P →
      ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P)) ≤ ENNReal.ofReal C)
    (hk : C*(k:ℝ) ≤ K) :
    let R := T.repeatUnpadded k
    (⨆ (P : Instance ι) (_ : IsPositive d γ P),
      ∫⁻ p, (R.stopTime p.1 p.2 : ℝ≥0∞) ∂(R.μξ.prod (streamLaw P))) ≤ ENNReal.ofReal K := by
  intro R
  apply iSup_le
  intro P
  apply iSup_le
  intro hP
  rw [repeatUnpadded_length_expectation T hT hfin hν P k]
  calc
    _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal C := by gcongr; exact hm P hP
    _ ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hk, mul_comm C (k:ℝ)])

end MetricMinTest.Supplement

open MetricMinTest MetricMinTest.Supplement MeasureTheory
open scoped ENNReal BigOperators

theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ δ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    (∃ T : Tester ι, T.IsValid d γ δ ∧
      (⨆ (P : Instance ι) (_ : IsPositive d γ P),
        ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal (100 * ballCoverCost d γ y * Real.log (1 / δ))) ∧
    (∃ T : Tester ι, T.IsValid d γ δ ∧
      (∀ ξ ω, ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (1300 * ballCoverCost d γ y * Real.log (1 / δ))) ∧
      (⨆ (P : Instance ι) (_ : IsPositive d γ P),
        ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal (162 * ballCoverCost d γ y * Real.log (1 / δ))) := by
  classical
  let ord : List (ι × ι) := (Finset.univ : Finset (ι × ι)).toList
  have hnd : ord.Nodup := Finset.nodup_toList _
  have hall (p : ι × ι) : p ∈ ord := by simp [ord]
  let C := ballCoverCost d γ y
  let L := Real.log (1/δ)
  let N := ⌈320*C⌉₊
  let m := ⌈2*L⌉₊
  let M := ⌈3*L⌉₊
  let U := randBall d γ 4 y ord
  let V := U.rejectAtCap N
  have hC : 1 ≤ C := ballCoverCost_ge_one d hd γ hγ y hy
  have hu : U.HasBorelTrace := randBall_hasBorelTrace d γ 4 y ord
  have hfin : ∀ s ω, U.stopTime s ω ≠ ⊤ := (theorem_D_2 d hd γ hγ y hy 4 (by norm_num) ord hnd hall).2.2.2
  have hv : V.HasBorelTrace := rejectAtCap_hasBorelTrace U hu N
  have hbase : U.IsValid d γ (1/16) :=
    randBall_valid_of_errors d hd γ 4 (1/16) hγ y ord hnd hall hy (by norm_num) d3_base_error
  have hmean := randBall_d3_base_mean d hd γ hγ y ord hnd hall hy
  have hTR := randBall_d3_truncated_base d hd γ hγ y ord hnd hall hy
  change V.IsValid d γ (3/20) ∧ (∀ s ω, V.stopTime s ω ≤ (N:ℕ∞)) ∧ _ at hTR
  have hfinV (s : V.Ξ) (ω : Tape ι) : V.stopTime s ω ≠ ⊤ :=
    ((hTR.2.1 s ω).trans_lt (ENat.natCast_lt_top N)).ne
  have hrnd := d3_probability_rounding δ hδ
  change (1/2:ℝ)^m ≤ δ ∧ (5/7:ℝ)^M ≤ δ ∧ (4/3:ℝ) ≤ L at hrnd
  obtain ⟨hm,hM,hL⟩ := hrnd
  have hrnd := d3_rounds_and_cost C L hC hL
  change 320*C ≤ (N:ℝ) ∧ 3*L ≤ (M:ℝ) ∧ (N:ℝ)*(M:ℝ) ≤ 1300*C*L ∧ 34*C*(M:ℝ) ≤ 162*C*L at hrnd
  have hp1 : (ENNReal.ofReal (1/2))^m ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    exact ENNReal.ofReal_le_ofReal hm
  have hp2 : (ENNReal.ofReal (5/7))^M ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 5/7)]
    exact ENNReal.ofReal_le_ofReal hM
  refine ⟨⟨U.repeatUnpadded m,?_,?_⟩,⟨V.repeatUnpadded M,?_,?_,?_⟩⟩
  · exact repeatUnpadded_valid_of_tilt U hu hfin d γ (1/16) δ 4 (1/2) m
      (by norm_num) (by norm_num) hδ.1.le (by norm_num) d3_tilt_uncapped hp1 hbase
  · exact d3_mean_of_repetition U hu hfin hbase.1 d γ (34*C) (100*C*L) m hmean
      (d3_uncapped_round_cost C L (zero_le_one.trans hC) hL)
  · exact repeatUnpadded_valid_of_tilt V hv hfinV d γ (3/20) δ (12/5) (5/7) M
      (by norm_num) (by norm_num) hδ.1.le (by norm_num) d3_tilt_capped hp2 hTR.1
  · intro s ω
    have hh := (repeatUnpadded_physical V hfinV M s ω).2.1
    rw [hh,ENat.toENNReal_coe]
    calc
      _ ≤ ((M*N : ℕ) : ℝ≥0∞) := by
        exact_mod_cast abstractRounds_len_bound V N hfinV hTR.2.1 M s ω
      _ = ENNReal.ofReal ((N:ℝ)*(M:ℝ)) := by
        rw [← ENNReal.ofReal_natCast,Nat.cast_mul,mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hrnd.2.2.1
  · exact d3_mean_of_repetition V hv hfinV hTR.1.1 d γ (34*C) (162*C*L) M hTR.2.2 hrnd.2.2.2

#print axioms solution
