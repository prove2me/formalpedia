-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_C
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T22:31:50.985614+00:00
-- url     : https://prove2.me/submissions/7f11d9b4-d715-4cf5-9f2b-ecfb5a414030

import Definitions.hex_c5.hex_42.Def_MetricMinTest_signedBernoulli
import Theorems.hex_69.hex_c4.Thm_MetricMinTest_theorem_3_1
import Theorems.hex_5a.hex_2c.Thm_MetricMinTest_theorem_B_2
import Theorems.hex_97.hex_c2.Thm_MetricMinTest_Supplement_theorem_C_1
import Definitions.hex_03.hex_99.Def_MetricMinTest_Supplement_Cstar
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_11.hex_a6.Def_MetricMinTest_regionRatio
import Definitions.hex_b4.hex_be.Def_MetricMinTest_Supplement_twoPhase
import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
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
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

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



/- ExactWorkloadGeometry -/
section
open scoped BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- The diagonal allocation is feasible, and any feasible allocation must
afford at least one centre. These are the workload inequalities used by the
cost calculation. -/
theorem regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax

end MetricMinTest.Supplement
end

section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem compact_cover_minimum_rows {ι κ : Type} [Fintype ι] (a : κ → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤w0 j) (hf : ∀ i, 1≤∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤w j) ∧ (∀ i, 1≤∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤w j) ∧ ∀ i, 1≤∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : κ, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤v j := hv.2.1
  have vf : ∀ i, 1≤∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤u j) ∧ cost u=y ∧ ∀ i, 1≤∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)


/-- The infimum of regional screening allocations is always attained at a
nonnegative feasible vector when the gap is positive. -/
theorem regionWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (Z : Finset ι) (hdiag : ∀ i, d i i = 0) (hη : r < γ) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j) = regionWorkload d γ Z r ∧
      ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  let A (z : Z) (j : ι) := (max (η-d z.1 j) 0)^2
  let w₀ (_ : ι) := (η^2)⁻¹
  have hw (j) : 0 ≤ w₀ j := by unfold w₀; positivity
  have hfeas (z : Z) : 1 ≤ ∑ j, w₀ j * A z j := by
    have hz : w₀ z.1 * A z z.1 = 1 := by
      unfold w₀ A
      rw [hdiag, sub_zero, max_eq_left he.le, inv_mul_cancel₀ (pow_ne_zero _ he.ne')]
    rw [← hz]
    exact Finset.single_le_sum (f := fun j => w₀ j * A z j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ _)
  obtain ⟨w,hw,hf,hm⟩ := compact_cover_minimum_rows A w₀ hw hfeas
  refine ⟨w,hw,?_,fun z hz => hf ⟨z,hz⟩⟩
  rw [hm]
  unfold regionWorkload
  congr 1
  ext W
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z hz => h ⟨z,hz⟩⟩
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z => h z.1 z.2⟩

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- At scale zero on all indices the regional workload is exactly H. -/
theorem regionWorkload_univ_zero {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    regionWorkload d γ Finset.univ 0 = infoWorkload d γ := by
  simp [regionWorkload, infoWorkload]

/-- Discharge the regional expected-sample clause of Theorem C using C.1
and an attained regional allocation. -/
theorem Cstar_le_regional_screening {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (Z : Finset ι) (r : ℝ) (hr0 : 0 ≤ r) (hrγ : r < γ) (hZ : IsRCover d Z r) :
    Cstar d γ δ ≤ ENNReal.ofReal (regionWorkload d γ Z r *
      (15*Real.log (1/δ) + 16*Real.log (regionRatio d γ Z r) + 1)) := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨w,hw,hm,hf⟩ := regionWorkload_attained d γ r Z hd.1 hrγ
  let ord := (Finset.univ : Finset ι).toList
  have hn : ord.Nodup := Finset.nodup_toList _
  have hall (z : ι) : z ∈ ord := by simp [ord]
  obtain ⟨hv,_,hc⟩ := MetricMinTest.Supplement.theorem_C_1 d hd γ δ hγ hδ r hr0 hrγ Z hZ w hw hm hf ord hn hall
  unfold Cstar
  refine iInf_le_of_le (twoPhase d γ δ Z r w ord) (iInf_le_of_le hv ?_)
  rw [add_comm (15*Real.log (1/δ)) (16*Real.log (regionRatio d γ Z r))]
  exact hc

/-- The all-index expected-sample clause of Theorem C. -/
theorem Cstar_le_screening {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    Cstar d γ δ ≤ ENNReal.ofReal (infoWorkload d γ *
      (15*Real.log (1/δ) + 16*Real.log (regionRatio d γ Finset.univ 0) + 1)) := by
  have hu : IsRCover d Finset.univ 0 := by
    refine ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ i,?_⟩⟩
    exact (hd.1 i).le
  simpa only [regionWorkload_univ_zero] using
    Cstar_le_regional_screening d hd γ δ hγ hδ Finset.univ 0 le_rfl hγ.1 hu

end MetricMinTest.Supplement
end

section
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- At δ ≤ 1/ρ, the screening bound is a universal constant times H log(1/δ). -/
theorem Cstar_upper_small_error {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hsmall : δ ≤ 1 / regionRatio d γ Finset.univ 0) :
    Cstar d γ δ ≤ ENNReal.ofReal ((31 + (Real.log 4)⁻¹) * infoWorkload d γ * Real.log (1/δ)) := by
  let L := Real.log (1/δ)
  let H := infoWorkload d γ
  let ρ := regionRatio d γ Finset.univ 0
  have hn (i j : ι) : 0 ≤ d i j := by
    have h := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at h
    linarith
  obtain ⟨hb,_,hρ1⟩ := regionWorkload_cost_conditions d γ 0 Finset.univ
    Finset.univ_nonempty hγ.1 hd.1 hn
  have hH : 0 ≤ H := by change 0 ≤ infoWorkload d γ; rw [← regionWorkload_univ_zero]; exact hb.le
  have hr : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hle : ρ ≤ 1/δ := by
    rw [le_div_iff₀ hδ.1, mul_comm]
    exact (le_div_iff₀ hr).mp hsmall
  have hlog : Real.log ρ ≤ L := Real.log_le_log hr hle
  have hL : Real.log 4 ≤ L :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : 1 ≤ (Real.log 4)⁻¹ * L := by
    have h := mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr h4.le)
    rwa [inv_mul_cancel₀ h4.ne'] at h
  refine (Cstar_le_screening d hd γ δ hγ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
  change H*(15*L + 16*Real.log ρ+1) ≤ (31+(Real.log 4)⁻¹)*H*L
  have h : 15*L + 16*Real.log ρ+1 ≤ (31+(Real.log 4)⁻¹)*L := by nlinarith
  calc
    _ ≤ H*((31+(Real.log 4)⁻¹)*L) := mul_le_mul_of_nonneg_left h hH
    _ = _ := by ring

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
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- A fixed-confidence bounded-budget tester at cost of order H(1+log ρ).
Independent repetition can amplify this fixed confidence to the user's δ. -/
theorem exists_regional_fixed_confidence_tester {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (Z : Finset ι) (r : ℝ)
    (hr0 : 0 ≤ r) (hrγ : r < γ) (hZ : IsRCover d Z r) :
    ∃ (N : ℕ) (T : Tester ι), T.IsValid d γ (1/16) ∧
      (∀ ξ ω, T.stopTime ξ ω ≤ (N : ℕ∞)) ∧
      (N : ℝ) ≤ 32 * (regionWorkload d γ Z r *
        (16*Real.log (regionRatio d γ Z r)+15*Real.log 32+1)) + 1 := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let η := γ-r
  let H := regionWorkload d γ Z r
  let ρ := regionRatio d γ Z r
  let D := H*(16*Real.log ρ + 15*Real.log 32 + 1)
  have hn (i j : ι) : 0 ≤ d i j := by
    have hh := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at hh
    linarith
  obtain ⟨hH,_,hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ.1 hrγ hd.1 hn
  have hD : 0 < D := by
    have hlog : 0 ≤ Real.log ρ := Real.log_nonneg hρ
    have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    exact mul_pos hH (by linarith)
  obtain ⟨w,hw,hm,hf⟩ := regionWorkload_attained d γ r Z hd.1 hrγ
  let ord := (Finset.univ : Finset ι).toList
  have hnd : ord.Nodup := Finset.nodup_toList _
  have hall (z : ι) : z ∈ ord := by simp [ord]
  let T := twoPhase d γ (1/32) Z r w ord
  have hδ : (1/32 : ℝ) ∈ Set.Ioc (0 : ℝ) (1/4) := ⟨by norm_num,by norm_num⟩
  obtain ⟨hv,_,hcost⟩ := MetricMinTest.Supplement.theorem_C_1 d hd γ (1/32) hγ hδ r hr0 hrγ Z hZ w hw hm hf ord hnd hall
  let C (P : Instance ι) := ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))
  have hs : (⨆ (P : Instance ι) (_ : IsPositive d γ P), C P) ≤ ENNReal.ofReal D := by
    change (⨆ (P : Instance ι) (_ : IsPositive d γ P), C P) ≤
      ENNReal.ofReal (H*(16*Real.log ρ + 15*Real.log (1/(1/32)) + 1)) at hcost
    simpa [D] using hcost
  have hc : ∀ P : Instance ι, IsPositive d γ P → C P ≤ ENNReal.ofReal D := by
    intro P hp
    have hh : C P ≤ (⨆ (_ : IsPositive d γ P), C P) := le_iSup (fun _ : IsPositive d γ P => C P) hp
    exact (le_iSup_of_le P hh).trans hs
  let N : ℕ := ⌈32*D⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have ht := rejectAtCap_valid_of_mean T N hN d γ (1/32) (1/32)
    (by norm_num) (by norm_num) hv ?_
  · refine ⟨N,T.rejectAtCap N,?_,rejectAtCap_stopTime_le T N,?_⟩
    · convert ht using 2 <;> norm_num
    · exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*D)).le
  · intro P hp
    refine (hc P hp).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/32)]
    apply ENNReal.ofReal_le_ofReal
    have hN' : 32*D ≤ (N : ℝ) := Nat.le_ceil _
    linarith

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

open Classical in
/-- Elementary independent-event amplification: if many failures occur,
some subset of the required size consists entirely of failures. -/
theorem independent_failure_count_bound {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (E : ι → Set Ω) (p : ℝ≥0∞) (m : ℕ)
    (hind : iIndepSet E μ) (hp : ∀ i, μ (E i) ≤ p) :
    μ {x | m ≤ ((Finset.univ : Finset ι).filter (fun i => x ∈ E i)).card} ≤
      (2 : ℝ≥0∞) ^ Fintype.card ι * p^m := by
  classical
  let U := (Finset.univ : Finset ι)
  let V := U.powersetCard m
  let G (J : Finset ι) : Set Ω := ⋂ j ∈ J, E j
  have hsub : {x | m ≤ (U.filter (fun i => x ∈ E i)).card} ⊆ ⋃ J ∈ V, G J := by
    intro x hx
    obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq hx
    refine Set.mem_iUnion.2 ⟨J, Set.mem_iUnion.2 ⟨?_,?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨fun i hi => (Finset.mem_filter.mp (hJ hi)).1,hcard⟩
    · simp only [G, Set.mem_iInter]
      exact fun i hi => (Finset.mem_filter.mp (hJ hi)).2
  have hG (J : Finset ι) (hJ : J ∈ V) : μ (G J) ≤ p^m := by
    have hc := (Finset.mem_powersetCard.mp hJ).2
    change μ (⋂ j ∈ J, E j) ≤ p^m
    rw [hind.meas_biInter]
    calc
      _ ≤ ∏ _j ∈ J, p := by
        exact Finset.prod_le_prod' (fun j _ => hp j)
      _ = _ := by rw [Finset.prod_const, hc]
  have hcard : (V.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ Fintype.card ι := by
    have hV : V ⊆ U.powerset := fun J hJ => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hJ).1
    have hb : V.card ≤ 2 ^ Fintype.card ι := (Finset.card_le_card hV).trans_eq
      (by rw [Finset.card_powerset]; rfl)
    exact_mod_cast hb
  calc
    _ ≤ μ (⋃ J ∈ V, G J) := measure_mono hsub
    _ ≤ ∑ J ∈ V, μ (G J) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _J ∈ V, p^m := Finset.sum_le_sum hG
    _ = (V.card : ℝ≥0∞) * p^m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' hcard le_rfl

open Classical in
theorem independent_one_sixteenth_majority_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : ℕ) (E : Fin (2*m) → Set Ω)
    (hind : iIndepSet E μ) (hp : ∀ i, μ (E i) ≤ 1/16) :
    μ {x | m ≤ ((Finset.univ : Finset (Fin (2*m))).filter (fun i => x ∈ E i)).card}
      ≤ (1/4 : ℝ≥0∞)^m := by
  refine (independent_failure_count_bound μ E (1/16) m hind hp).trans_eq ?_
  rw [Fintype.card_fin, pow_mul, ← mul_pow]
  norm_num
  have he : ENNReal.ofReal ((4 : ℝ)/16) = ENNReal.ofReal ((1 : ℝ)/4) := by norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at he
  have he' : (4 : ℝ≥0∞)*16⁻¹ = 4⁻¹ := by
    simpa [div_eq_mul_inv] using he
  rw [he']

end MetricMinTest.Supplement
end

section
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- Ceiling the repetition parameter achieves the desired confidence. -/
theorem amplify_quarter_ceiling (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    let m : ℕ := ⌈Real.log (1/δ)/Real.log 4⌉₊
    (1/4 : ℝ≥0∞)^m ≤ ENNReal.ofReal δ := by
  intro m
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : Real.log (1/δ)/Real.log 4 ≤ (m : ℝ) := Nat.le_ceil _
  have hh := (div_le_iff₀ h4).mp hc
  have hl : Real.log (1/δ) = -Real.log δ := by
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) hδ.1.ne',Real.log_one,zero_sub]
  have hq : Real.log (1/4 : ℝ) = -Real.log 4 := by
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),Real.log_one,zero_sub]
  have hu : (1/4 : ℝ)^m ≤ δ := by
    apply (Real.log_le_log_iff (by positivity) hδ.1).mp
    rw [hl] at hh
    rw [Real.log_pow,hq]
    linarith
  have he : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/4:ℝ))]
  exact ENNReal.ofReal_le_ofReal hu

end MetricMinTest.Supplement
end

section
namespace MetricMinTest.Supplement

/-- Two ceiling operations and a bounded base test still use a universal
constant times H log(1/δ) (1+log ρ) observations after repetition. -/
theorem amplify_sample_budget (H ρ δ : ℝ) (hH : 1 ≤ H) (hρ : 1 ≤ ρ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    let L := Real.log (1/δ)
    let m : ℕ := ⌈L/Real.log 4⌉₊
    let N : ℕ := ⌈32*(H*(16*Real.log ρ + 15*Real.log 32 + 1))⌉₊
    let C : ℝ := (4/Real.log 4)*(32*(15*Real.log 32+17)+1)
    ((2*m*N : ℕ) : ℝ) ≤ C*H*L*(1+Real.log ρ) := by
  intro L m N C
  let ℓ := Real.log 4
  let x := Real.log ρ
  let K := 15*Real.log 32+17
  have hp : 0 < ℓ := Real.log_pos (by norm_num)
  have hL : ℓ ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hL0 : 0 ≤ L := hp.le.trans hL
  have H0 : 0 ≤ H := by linarith
  have hx : 0 ≤ x := Real.log_nonneg hρ
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hm : (m : ℝ) ≤ 2*L/ℓ := by
    have hh : (m : ℝ) ≤ L/ℓ + 1 := (Nat.ceil_lt_add_one (div_nonneg hL0 hp.le)).le
    apply (le_div_iff₀ hp).mpr
    have he := mul_le_mul_of_nonneg_right hh hp.le
    have hid : (L/ℓ+1)*ℓ = L+ℓ := by field_simp [hp.ne']
    rw [hid] at he
    linarith
  have hN : (N : ℝ) ≤ H*(32*K+1)*(1+x) := by
    have hbase : 0 ≤ 32*(H*(16*x+15*Real.log 32+1)) := by positivity
    have hh : (N : ℝ) ≤ 32*(H*(16*x+15*Real.log 32+1))+1 := (Nat.ceil_lt_add_one hbase).le
    have hxK : 16*x+15*Real.log 32+1 ≤ K*(1+x) := by
      unfold K
      nlinarith [mul_nonneg h32 hx]
    have hH1 : 1 ≤ H*(1+x) := by nlinarith [mul_nonneg H0 hx]
    have he := mul_le_mul_of_nonneg_left hxK (show 0 ≤ 32*H by positivity)
    calc
      _ ≤ 32*(H*(16*x+15*Real.log 32+1))+1 := hh
      _ ≤ (32*H)*(K*(1+x)) + H*(1+x) := by nlinarith
      _ = _ := by ring
  have hm2 : 2*(m : ℝ) ≤ 4*L/ℓ := by
    have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
    have hident : 2*(2*L/ℓ) = 4*L/ℓ := by ring
    rw [hident] at hh
    exact hh
  have hp' : 0 ≤ 4*L/ℓ := by positivity
  push_cast
  calc
    _ ≤ (4*L/ℓ)*(H*(32*K+1)*(1+x)) :=
      mul_le_mul hm2 hN (Nat.cast_nonneg _) hp'
    _ = _ := by change _ = (4/ℓ)*(32*K+1)*H*L*(1+x); ring

end MetricMinTest.Supplement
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

/-- Every padded round makes exactly N physical queries, without changing its
decision before the original tester stops. -/
abbrev Tester.padTo {ι : Type} (T : Tester ι) (N : ℕ) (fallback : ι) : Tester ι :=
  { Ξ := T.Ξ
    μξ := T.μξ
    next := fun ξ h => if h.length < N then some ((T.next ξ (replayUntilStop T ξ h)).getD fallback) else none
    accept := fun ξ h =>
      let h' := replayUntilStop T ξ h
      if (T.next ξ h').isNone then T.accept ξ h' else false }

theorem padTo_exact_length {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (fallback : ι) (ξ : T.Ξ) (ω : Tape ι) (n : ℕ) (hn : n ≤ N) :
    ((T.padTo N fallback).hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (by omega)
    simp only [Tester.hist, Tester.padTo, hp, if_pos (by omega : n < N),
      List.length_append, List.length_cons, List.length_nil, zero_add]

theorem padTo_history_replays {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (fallback : ι) (ξ : T.Ξ) (ω : Tape ι) (n : ℕ) (hn : n ≤ N) :
    replayUntilStop T ξ ((T.padTo N fallback).hist ξ ω n) = T.hist ξ ω n ∧
      (T.next ξ (T.hist ξ ω n) ≠ none →
        (T.padTo N fallback).hist ξ ω n = T.hist ξ ω n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨hrep,hactive⟩ := ih (by omega)
    let h := (T.padTo N fallback).hist ξ ω n
    have hlen : h.length = n := padTo_exact_length T N fallback ξ ω n (by omega)
    have hpad : (T.padTo N fallback).next ξ h =
        some ((T.next ξ (T.hist ξ ω n)).getD fallback) := by
      change (if h.length < N then some ((T.next ξ (replayUntilStop T ξ h)).getD fallback)
        else none) = _
      rw [hlen, if_pos (by omega), hrep]
    cases hq : T.next ξ (T.hist ξ ω n) with
    | none =>
      rw [hq] at hpad
      constructor
      · change replayUntilStop T ξ ((T.padTo N fallback).hist ξ ω (n+1)) = _
        rw [Tester.hist, hpad, replayUntilStop_snoc, hrep, hq]
        simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        rw [Tester.hist, hq]
      · rw [show T.hist ξ ω (n+1) = T.hist ξ ω n by rw [Tester.hist,hq], hq]
        exact fun h => (h rfl).elim
    | some j =>
      have he := hactive (by simp [hq])
      have hnext : (T.padTo N fallback).hist ξ ω (n+1) = T.hist ξ ω (n+1) := by
        rw [Tester.hist, hpad,hq]
        simp only [Option.getD_some]
        change (T.padTo N fallback).hist ξ ω n ++ _ = T.hist ξ ω (n+1)
        rw [he, Tester.hist,hq]
      refine ⟨?_,fun _ => hnext⟩
      change replayUntilStop T ξ ((T.padTo N fallback).hist ξ ω (n+1)) = _
      rw [Tester.hist,hpad,hq,replayUntilStop_snoc,hrep]
      simp only [Option.getD_some,Option.isSome_some, if_true,he]
      rw [Tester.hist,hq]
      rfl

/-- If the underlying run is terminal at time N, the padded block reports its
decision, rather than deciding again on the dummy observations. -/
theorem padTo_accept_at_horizon {ι : Type} [DecidableEq ι] (T : Tester ι) (N : ℕ)
    (fallback : ι) (ξ : T.Ξ) (ω : Tape ι)
    (ht : T.next ξ (T.hist ξ ω N) = none) :
    (T.padTo N fallback).accept ξ ((T.padTo N fallback).hist ξ ω N) =
      T.accept ξ (T.hist ξ ω N) := by
  change (if (T.next ξ (replayUntilStop T ξ ((T.padTo N fallback).hist ξ ω N))).isNone
    then T.accept ξ (replayUntilStop T ξ ((T.padTo N fallback).hist ξ ω N)) else false) = _
  rw [(padTo_history_replays T N fallback ξ ω N le_rfl).1,ht]
  rfl

end MetricMinTest
end

section
open MeasureTheory

namespace MetricMinTest

/-- Use a separate private seed per round, and divide the physical history
into N-sample blocks. A round consumes the next available sample in the
selected stream; it does not skip unobserved data. -/
noncomputable abbrev Tester.repeatPadded {ι : Type} (T : Tester ι) (N K : ℕ) (fallback : ι) :
    Tester ι :=
  { Ξ := ℕ → T.Ξ
    μξ := Measure.infinitePi (fun _ : ℕ => T.μξ)
    next := fun ξ h =>
      if h.length < K*N then
        let k := h.length / N
        let p := T.padTo N fallback
        some ((p.next (ξ k) (h.drop (k*N))).getD fallback)
      else none
    accept := fun ξ h =>
      let p := T.padTo N fallback
      decide (K/2 < ((List.range K).filter (fun k =>
        p.accept (ξ k) ((h.drop (k*N)).take N))).length) }

theorem repeatPadded_hist_length {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N K : ℕ) (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι)
    (s : ℕ) (hs : s ≤ K*N) :
    ((T.repeatPadded N K fallback).hist ξ ω s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hp := ih (by omega)
    let R := T.repeatPadded N K fallback
    let h := R.hist ξ ω s
    let j := ((T.padTo N fallback).next (ξ (h.length/N))
      (h.drop ((h.length/N)*N))).getD fallback
    have hql : R.next ξ h = some j := by
      change (if h.length < K*N then some j else none) = some j
      exact if_pos (show h.length < K*N from hp ▸ (by omega : s < K*N))
    change (R.hist ξ ω (s+1)).length = s+1
    rw [Tester.hist,hql]
    change (h ++ [_]).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
    exact congrArg (· + 1) hp

theorem repeatPadded_stopTime_le {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N K : ℕ) (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    (T.repeatPadded N K fallback).stopTime ξ ω ≤ ((K*N : ℕ) : ℕ∞) := by
  have hh := repeatPadded_hist_length T N K fallback ξ ω (K*N) le_rfl
  have hstop : (T.repeatPadded N K fallback).next ξ
      ((T.repeatPadded N K fallback).hist ξ ω (K*N)) = none := by
    change (if ((T.repeatPadded N K fallback).hist ξ ω (K*N)).length < K*N then
      some _ else none) = none
    rw [hh, if_neg (lt_irrefl _)]
  exact iInf_le_of_le (K*N) (iInf_le _ hstop)

/-- A physical block is exactly a padded replay on the remaining table,
whose offset in each stream is its actual count at the preceding boundary. -/
theorem repeatPadded_block_replay {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N K : ℕ) (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι)
    (k s : ℕ) (hk : k < K) (hN : 0 < N) (hs : s ≤ N) :
    let R := T.repeatPadded N K fallback
    let h₀ := R.hist ξ ω (k*N)
    let ω' := afterVector (consumedVector h₀) ω
    R.hist ξ ω (k*N+s) = h₀ ++ (T.padTo N fallback).hist (ξ k) ω' s := by
  intro R h₀ ω'
  have hb : (k+1)*N ≤ K*N := Nat.mul_le_mul_right N (by omega)
  have hbase : h₀.length = k*N :=
    repeatPadded_hist_length T N K fallback ξ ω (k*N) (by nlinarith)
  induction s with
  | zero => simp only [Nat.add_zero, Tester.hist, List.append_nil]; rfl
  | succ s ih =>
    let P := T.padTo N fallback
    let h := P.hist (ξ k) ω' s
    have hsN : s < N := by omega
    have hh : R.hist ξ ω (k*N+s) = h₀ ++ h := ih (by omega)
    have hlen : h.length = s := padTo_exact_length T N fallback (ξ k) ω' s (by omega)
    have hdiv : (k*N+s)/N = k := by
      rw [Nat.mul_comm k N, Nat.mul_add_div hN, Nat.div_eq_of_lt hsN, Nat.add_zero]
    have hqP : P.next (ξ k) h =
        some ((T.next (ξ k) (replayUntilStop T (ξ k) h)).getD fallback) := by
      change (if h.length < N then some _ else none) = _
      rw [hlen, if_pos hsN]
    have hqR : R.next ξ (R.hist ξ ω (k*N+s)) = P.next (ξ k) h := by
      change (if (R.hist ξ ω (k*N+s)).length < K*N then some _ else none) = _
      rw [hh,List.length_append,hbase,hlen,if_pos (by nlinarith : k*N+s < K*N),hdiv]
      rw [← hbase,List.drop_left, hqP]
      rfl
    let j := (T.next (ξ k) (replayUntilStop T (ξ k) h)).getD fallback
    have hqr : R.next ξ (R.hist ξ ω (k*N+s)) = some j := hqR.trans hqP
    have hstep : k*N+(s+1) = k*N+s+1 := by omega
    rw [hstep]
    have hr : R.hist ξ ω (k*N+s+1) = (R.hist ξ ω (k*N+s)) ++
        [(j,ω j ((R.hist ξ ω (k*N+s)).countP (fun p => decide (p.1 = j))))] := by
      change (T.repeatPadded N K fallback).hist ξ ω (k*N+s+1) = _
      rw [Tester.hist,hqr]
    have ht : P.hist (ξ k) ω' (s+1) = h ++
        [(j,ω' j (h.countP (fun p => decide (p.1 = j))))] := by
      change (T.padTo N fallback).hist (ξ k) ω' (s+1) = _
      rw [Tester.hist,hqP]
    change R.hist ξ ω (k*N+s+1) = h₀ ++ P.hist (ξ k) ω' (s+1)
    rw [hr,ht,hh,List.countP_append,List.append_assoc]
    rfl

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MetricMinTest.Supplement

/-- A measurable weight depending only on past private seeds factors from
any integrable event weight depending on the next private seed. -/
theorem seed_past_lintegral_mul_eval {S : Type} [MeasurableSpace S] [Nonempty S]
    (ν : Measure S) [IsProbabilityMeasure ν] (k : ℕ)
    (g : (ℕ → S) → ℝ≥0∞) (b : S → ℝ≥0∞)
    (hg : Measurable g) (hb : Measurable b)
    (hpast : ∀ ξ ξ', (∀ j, j < k → ξ j = ξ' j) → g ξ = g ξ') :
    let τ := Measure.infinitePi (fun _ : ℕ => ν)
    (∫⁻ ξ, g ξ * b (ξ k) ∂τ) = (∫⁻ ξ, g ξ ∂τ) * (∫⁻ s, b s ∂ν) := by
  classical
  intro τ
  let L : Set ℕ := {j | j < k}
  let R : Set ℕ := {k}
  let fill (v : L → S) (j : ℕ) := if hj : j ∈ L then v ⟨j,hj⟩ else Classical.choice inferInstance
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j ∈ L
    · simpa only [fill,dif_pos hj] using
        (measurable_pi_apply (⟨j,hj⟩ : L))
    · simp [fill,hj]
  have hfac (ξ : ℕ → S) : g ξ = g (fill (fun j : L => ξ j.1)) := by
    apply hpast
    intro j hj
    have hm : j ∈ L := hj
    simp [fill,hm]
  have hI : iIndepFun (fun (j : ℕ) (ξ : ℕ → S) => ξ j) τ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ s => s) (fun _ => measurable_id)
  have hd : Disjoint L R := by
    refine Set.disjoint_left.mpr ?_
    intro j hj hr
    have hlt : j < k := hj
    have he : j = k := hr
    omega
  have hgb : IndepFun g (fun ξ => b (ξ k)) τ := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B hA hB
    let A' := (g ∘ fill) ⁻¹' A
    let B' := (fun v : R → S => b (v ⟨k,rfl⟩)) ⁻¹' B
    have heA : g ⁻¹' A = (fun (ξ : ℕ → S) (j : L) => ξ j.1) ⁻¹' A' := by
      ext ξ
      change g ξ ∈ A ↔ g (fill (fun j : L => ξ j.1)) ∈ A
      rw [← hfac ξ]
    have heB : (fun (ξ : ℕ → S) => b (ξ k)) ⁻¹' B =
        (fun (ξ : ℕ → S) (j : R) => ξ j.1) ⁻¹' B' := rfl
    rw [heA, heB]
    exact coordinate_blocks_event_product τ (fun j (ξ : ℕ → S) => ξ j)
      (fun j => measurable_pi_apply j) hI L R hd A' B' ((hg.comp hfill) hA)
      ((hb.comp (measurable_pi_apply (⟨k,rfl⟩ : R))) hB)
  have hmap : τ.map (fun (ξ : ℕ → S) => ξ k) = ν :=
    Measure.infinitePi_map_eval _ k
  have he : (∫⁻ ξ : ℕ → S, b (ξ k) ∂τ) = ∫⁻ s, b s ∂ν := by
    rw [← lintegral_map hb (measurable_pi_apply k),hmap]
  rw [← he]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    hg (hb.comp (measurable_pi_apply k)) hgb

end MetricMinTest.Supplement
end

section
namespace MetricMinTest

/-- At the start of round k, altering its seed or any later seed cannot affect
the observed physical prefix. -/
theorem repeatPadded_hist_seed_past {ι : Type} [DecidableEq ι] (T : Tester ι) (N K : ℕ)
    (fallback : ι) (k : ℕ) (hN : 0 < N) (ξ ξ' : ℕ → T.Ξ) (ω : Tape ι)
    (s : ℕ) (hs : s ≤ k*N) (hag : ∀ j, j < k → ξ j = ξ' j) :
    (T.repeatPadded N K fallback).hist ξ ω s =
      (T.repeatPadded N K fallback).hist ξ' ω s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let R := T.repeatPadded N K fallback
    have hh := ih (by omega)
    have hlen := (hist_length_le_or_stopped R ξ ω s).1
    have hi : (R.hist ξ ω s).length / N < k := (Nat.div_lt_iff_lt_mul hN).2 (by omega)
    have hq : R.next ξ (R.hist ξ ω s) = R.next ξ' (R.hist ξ ω s) := by
      change (if (R.hist ξ ω s).length < K*N then some _ else none) =
        (if (R.hist ξ ω s).length < K*N then some _ else none)
      rw [hag _ hi]
    change R.hist ξ ω s = R.hist ξ' ω s at hh
    change R.hist ξ ω (s+1) = R.hist ξ' ω (s+1)
    simp only [Tester.hist]
    change (match R.next ξ (R.hist ξ ω s) with
      | none => R.hist ξ ω s
      | some j => R.hist ξ ω s ++ [(j,ω j ((R.hist ξ ω s).countP (fun p : ι × ℝ => decide (p.1 = j))))]) =
      (match R.next ξ' (R.hist ξ' ω s) with
      | none => R.hist ξ' ω s
      | some j => R.hist ξ' ω s ++ [(j,ω j ((R.hist ξ' ω s).countP (fun p : ι × ℝ => decide (p.1 = j))))])
    rw [← hh,hq]

/-- Cast a recorded complete physical block into the original padded round's
vote. This uses exactly the block's adaptive vector of consumed samples. -/
theorem repeatPadded_block_vote {ι : Type} [DecidableEq ι] (T : Tester ι) (N K : ℕ)
    (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι) (k : ℕ) (hk : k < K) (hN : 0 < N) :
    let R := T.repeatPadded N K fallback
    let P := T.padTo N fallback
    let h₀ := R.hist ξ ω (k*N)
    let ω' := afterVector (consumedVector h₀) ω
    P.accept (ξ k) (((R.hist ξ ω (K*N)).drop (k*N)).take N) =
      P.accept (ξ k) (P.hist (ξ k) ω' N) := by
  intro R P h₀ ω'
  have hb : (k+1)*N ≤ K*N := Nat.mul_le_mul_right N (by omega)
  have he : k*N+N = (k+1)*N := by ring
  have hlen : (R.hist ξ ω (K*N)).length = K*N :=
    repeatPadded_hist_length T N K fallback ξ ω _ le_rfl
  have hl0 : h₀.length = k*N :=
    repeatPadded_hist_length T N K fallback ξ ω _ (by omega)
  congr 1
  have hdrop := List.drop_take (l := R.hist ξ ω (K*N)) (i := k*N) (j := k*N+N)
  rw [show k*N+N-k*N = N by omega] at hdrop
  rw [← hdrop, hist_take_eq_hist R ξ ω (K*N) (k*N+N) (by omega)]
  rw [repeatPadded_block_replay T N K fallback ξ ω k N hk hN le_rfl]
  change (h₀ ++ P.hist (ξ k) ω' N).drop (k*N) = _
  rw [← hl0,List.drop_left]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- A new round's error event factors from any measurable past-history
event, once the new round's independent seed and the genuinely unread
suffix of the adaptively queried data table are both taken into account. -/
theorem round_seed_table_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) [Nonempty T.Ξ] [IsProbabilityMeasure T.μξ]
    (N K : ℕ) (fallback : ι) (k : ℕ) (P : Instance ι)
    (Q : (ℕ → T.Ξ) → List (ι × ℝ) → Prop) (E : Set (T.Ξ × Tape ι))
    (hE : MeasurableSet E)
    (hpast : ∀ ξ ξ' ω, (∀ j, j < k → ξ j = ξ' j) →
      (Q ξ ((T.repeatPadded N K fallback).hist ξ ω (k*N)) ↔
       Q ξ' ((T.repeatPadded N K fallback).hist ξ' ω (k*N))))
    (hm : ∀ m : ι → ℕ, MeasurableSet {p : (ℕ → T.Ξ) × Tape ι |
      consumedVector ((T.repeatPadded N K fallback).hist p.1 p.2 (k*N)) = m ∧
        Q p.1 ((T.repeatPadded N K fallback).hist p.1 p.2 (k*N))}) :
    let R := T.repeatPadded N K fallback
    let μ := R.μξ.prod (streamLaw P)
    let A : Set ((ℕ → T.Ξ) × Tape ι) := {p | Q p.1 (R.hist p.1 p.2 (k*N))}
    let B : Set ((ℕ → T.Ξ) × Tape ι) := {p |
      (p.1 k, afterVector (consumedVector (R.hist p.1 p.2 (k*N))) p.2) ∈ E}
    μ (A ∩ B) = μ A * (T.μξ.prod (streamLaw P)) E := by
  classical
  intro R μ A B
  let Ω := (ℕ → T.Ξ) × Tape ι
  let σ := streamLaw P
  let τ := Measure.infinitePi (fun _ : ℕ => T.μξ)
  let G (m : ι → ℕ) : Set Ω := {p |
    consumedVector (R.hist p.1 p.2 (k*N)) = m ∧ Q p.1 (R.hist p.1 p.2 (k*N))}
  let C (m : ι → ℕ) : Set Ω := (fun (p : Ω) => (p.1 k, afterVector m p.2)) ⁻¹' E
  have hA : MeasurableSet A := by
    have he : A = ⋃ m, G m := by
      ext p
      constructor
      · intro hp
        exact Set.mem_iUnion.2 ⟨consumedVector (R.hist p.1 p.2 (k*N)),rfl,hp⟩
      · intro hp
        obtain ⟨m,h⟩ := Set.mem_iUnion.mp hp
        exact h.2
    rw [he]
    exact MeasurableSet.iUnion hm
  have hAB : MeasurableSet (A ∩ B) := by
    have he : A ∩ B = ⋃ m, G m ∩ C m := by
      ext p
      constructor
      · rintro ⟨ha,hb⟩
        exact Set.mem_iUnion.2 ⟨consumedVector (R.hist p.1 p.2 (k*N)),⟨rfl,ha⟩,hb⟩
      · intro hp
        obtain ⟨m,hg,hc⟩ := Set.mem_iUnion.mp hp
        refine ⟨hg.2,?_⟩
        change (p.1 k, afterVector (consumedVector (R.hist p.1 p.2 (k*N))) p.2) ∈ E
        rw [hg.1]
        exact hc
    rw [he]
    refine MeasurableSet.iUnion (fun m => (hm m).inter ?_)
    exact ((measurable_fst.eval).prodMk ((afterVector_measurable m).comp measurable_snd)) hE
  let g (ξ : ℕ → T.Ξ) := σ (Prod.mk ξ ⁻¹' A)
  let b (s : T.Ξ) := σ (Prod.mk s ⁻¹' E)
  have hg : Measurable g := measurable_measure_prodMk_left hA
  have hb : Measurable b := measurable_measure_prodMk_left hE
  have hgp (ξ ξ' : ℕ → T.Ξ) (h : ∀ j, j < k → ξ j = ξ' j) : g ξ = g ξ' := by
    unfold g
    congr 1
    ext ω
    exact hpast ξ ξ' ω h
  have hp (ξ : ℕ → T.Ξ) : σ (Prod.mk ξ ⁻¹' (A ∩ B)) = g ξ * b (ξ k) := by
    change σ {ω | Q ξ (R.hist ξ ω (k*N)) ∧
      afterVector (consumedVector (R.hist ξ ω (k*N))) ω ∈ Prod.mk (ξ k) ⁻¹' E}
      = g ξ * σ (Prod.mk (ξ k) ⁻¹' E)
    exact adaptive_suffix_event_factor R ξ P (k*N) (Q ξ) (Prod.mk (ξ k) ⁻¹' E)
      ((measurable_const.prodMk measurable_id) hE)
      (fun m => (measurable_const.prodMk measurable_id) (hm m))
  change (τ.prod σ) (A ∩ B) = (τ.prod σ) A * (T.μξ.prod σ) E
  rw [Measure.prod_apply hAB, Measure.prod_apply hA, Measure.prod_apply hE]
  simp_rw [hp]
  exact seed_past_lintegral_mul_eval T.μξ k g b hg hb hgp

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

namespace MetricMinTest.Supplement

theorem twoPhase_hasBorelTrace {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ)
    (w : ι → ℝ) (ord : List ι) :
    (twoPhase d γ δ Z r w ord).HasBorelTrace := by
  classical
  intro Ω _ ξ ω hmξ hmω slots
  let h (p : Ω) := slottedTrace (ω p) slots
  let L' : ℝ := Real.log (2 / δ)
  let T1 : ℕ := ⌈(8 * L' + 16 * Real.log (regionRatio d γ Z r)) * regionWorkload d γ Z r⌉₊
  let H := slots.length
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
  have hh (p : Ω) : (h p).length = H := slottedTrace_length (ω p) slots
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
        exact slottedTrace_score_measurable ω hmω slots (min t T1) (score z)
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
        (slottedTrace_obs_measurable ω hmω slots T1) v
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < T1 then some (ξ p (h p).length)
      else (seqStatus (testsFor (survivors p)) (obs p)).elim some (fun _ => none)) = q}
    simp only [hh]
    by_cases hshort : H < T1
    · simp only [hshort, if_true]
      apply fibre_measurable_comp (fun p : Ω => ξ p H) some _ q
      intro j
      have hm : Measurable (fun p : Ω => ξ p H) := hmξ.eval
      change MeasurableSet ((fun p : Ω => ξ p H) ⁻¹' {j})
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


end MetricMinTest.Supplement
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
open MeasureTheory

namespace MetricMinTest

theorem rejectAtCap_hasBorelTrace {ι : Type} (T : Tester ι) (N : ℕ)
    (hT : T.HasBorelTrace) : (T.rejectAtCap N).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  obtain ⟨hn,ha⟩ := hT Ω ξ ω hξ hω slots
  constructor
  · intro q
    change MeasurableSet {p | (if N ≤ (slottedTrace (ω p) slots).length then none
      else T.next (ξ p) (slottedTrace (ω p) slots)) = q}
    by_cases h : N ≤ slots.length
    · simp [slottedTrace_length,h]
    · simpa only [slottedTrace_length,if_neg h] using hn q
  · change MeasurableSet {p | (if T.next (ξ p) (slottedTrace (ω p) slots) = none
      then T.accept (ξ p) (slottedTrace (ω p) slots) else false) = true}
    have he : {p : Ω | (if T.next (ξ p) (slottedTrace (ω p) slots) = none
        then T.accept (ξ p) (slottedTrace (ω p) slots) else false) = true} =
        {p | T.next (ξ p) (slottedTrace (ω p) slots) = none} ∩
        {p | T.accept (ξ p) (slottedTrace (ω p) slots) = true} := by
      ext p
      by_cases h : T.next (ξ p) (slottedTrace (ω p) slots) = none <;> simp [h]
    rw [he]
    exact (hn none).inter ha

theorem padTo_hasBorelTrace {ι : Type} [Countable ι] (T : Tester ι) (N : ℕ) (fallback : ι)
    (hT : T.HasBorelTrace) : (T.padTo N fallback).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  classical
  constructor
  · intro q
    change MeasurableSet {p | (if (slottedTrace (ω p) slots).length < N then
      some ((T.next (ξ p) (replayUntilStop T (ξ p) (slottedTrace (ω p) slots))).getD fallback)
      else none) = q}
    by_cases h : slots.length < N
    · simp only [slottedTrace_length,if_pos h]
      apply replayTrace_event_measurable T hT ξ ω hξ hω slots
        (fun p h => some ((T.next (ξ p) h).getD fallback) = q)
      intro k
      simp only [slottedTrace_take]
      exact Supplement.fibre_measurable_comp _ (fun j : Option ι => some (j.getD fallback))
        (hT Ω ξ ω hξ hω (slots.take k)).1 q
    · simp [slottedTrace_length,h]
  · change MeasurableSet {p | (if (T.next (ξ p) (replayUntilStop T (ξ p)
      (slottedTrace (ω p) slots))).isNone then
      T.accept (ξ p) (replayUntilStop T (ξ p) (slottedTrace (ω p) slots)) else false) = true}
    apply replayTrace_event_measurable T hT ξ ω hξ hω slots
      (fun p h => (if (T.next (ξ p) h).isNone then T.accept (ξ p) h else false) = true)
    intro k
    simp only [slottedTrace_take]
    let h (p : Ω) := slottedTrace (ω p) (slots.take k)
    have he : {p : Ω | (if (T.next (ξ p) (h p)).isNone then T.accept (ξ p) (h p) else false) = true} =
        {p | T.next (ξ p) (h p) = none} ∩ {p | T.accept (ξ p) (h p) = true} := by
      ext p
      cases h' : T.next (ξ p) (h p) <;> simp [h']
    change MeasurableSet {p : Ω |
      (if (T.next (ξ p) (h p)).isNone then T.accept (ξ p) (h p) else false) = true}
    rw [he]
    exact ((hT Ω ξ ω hξ hω (slots.take k)).1 none).inter
      (hT Ω ξ ω hξ hω (slots.take k)).2

theorem repeatPadded_hasBorelTrace {ι : Type} [Countable ι] (T : Tester ι) (N K : ℕ) (fallback : ι)
    (hT : T.HasBorelTrace) : (T.repeatPadded N K fallback).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  classical
  let P := T.padTo N fallback
  let h (p : Ω) := slottedTrace (ω p) slots
  have hb : P.HasBorelTrace := padTo_hasBorelTrace T N fallback hT
  constructor
  · intro q
    change MeasurableSet {p : Ω | (if (h p).length < K*N then
      some ((P.next (ξ p ((h p).length/N)) ((h p).drop (((h p).length/N)*N))).getD fallback)
      else none) = q}
    dsimp only [h]
    simp only [slottedTrace_length,slottedTrace_drop]
    by_cases hlt : slots.length < K*N
    · simp only [if_pos hlt]
      exact Supplement.fibre_measurable_comp _ (fun j : Option ι => some (j.getD fallback))
        (hb Ω (fun p => ξ p (slots.length/N)) ω hξ.eval hω (slots.drop ((slots.length/N)*N))).1 q
    · simp [hlt]
  · let pass (p : Ω) (k : ℕ) := P.accept (ξ p k) (((h p).drop (k*N)).take N)
    have hpass (k : ℕ) : MeasurableSet {p | pass p k = true} := by
      simpa only [pass,h,slottedTrace_drop,slottedTrace_take] using
        (hb Ω (fun p => ξ p k) ω hξ.eval hω ((slots.drop (k*N)).take N)).2
    exact Supplement.fibre_measurable_comp _ (fun l : List ℕ => decide (K/2 < l.length))
      (Supplement.filter_fibre_measurable (List.range K) pass hpass) true

/-- History events of any Borel trace tester reduce to countably many
deterministic paths. -/
theorem borelTrace_hist_events {ι : Type} [DecidableEq ι] [Countable ι] (T : Tester ι)
    (hT : T.HasBorelTrace) (Q : T.Ξ → List (ι × ℝ) → Prop)
    (hQ : ∀ slots, MeasurableSet {p : T.Ξ × Tape ι |
      Q p.1 (slottedTrace p.2 slots)}) (n : ℕ) :
    MeasurableSet {p : T.Ξ × Tape ι | Q p.1 (T.hist p.1 p.2 n)} := by
  refine hist_event_measurable_of_fixed_paths T ?_ (fun ξ _ h => Q ξ h) ?_ n
  · intro qs q
    simpa only [fixedHistory_slots, slottedTrace] using
      (hT _ Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)).1 q
  · intro qs
    simpa only [fixedHistory_slots, slottedTrace] using hQ (fixedSlots qs)

end MetricMinTest
end

section
open MeasureTheory

namespace MetricMinTest

/-- Read the vote from the k-th complete block of a recorded physical trace. -/
def recordedVote {ι : Type} (T : Tester ι) (N : ℕ) (fallback : ι)
    (ξ : ℕ → T.Ξ) (h : List (ι × ℝ)) (k : ℕ) : Bool :=
  (T.padTo N fallback).accept (ξ k) ((h.drop (k*N)).take N)

theorem recordedVote_take_prefix {ι : Type} (T : Tester ι) (N : ℕ) (fallback : ι)
    (ξ : ℕ → T.Ξ) (h : List (ι × ℝ)) (j k : ℕ) (hj : (j+1)*N ≤ k) :
    recordedVote T N fallback ξ (h.take k) j = recordedVote T N fallback ξ h j := by
  unfold recordedVote
  rw [Nat.add_mul,one_mul] at hj
  rw [List.drop_take,List.take_take,min_eq_left (by omega : N ≤ k-j*N)]

theorem repeatPadded_recordedVote_past {ι : Type} [DecidableEq ι] (T : Tester ι) (N K : ℕ)
    (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι) (j k : ℕ)
    (hj : j < k) (hk : k ≤ K) :
    let R := T.repeatPadded N K fallback
    recordedVote T N fallback ξ (R.hist ξ ω (k*N)) j =
      recordedVote T N fallback ξ (R.hist ξ ω (K*N)) j := by
  intro R
  have hh := repeatPadded_hist_length T N K fallback ξ ω (K*N) le_rfl
  have hm := Nat.mul_le_mul_right N hk
  change (R.hist ξ ω (K*N)).length = K*N at hh
  rw [← hist_take_eq_hist R ξ ω (K*N) (k*N) (by rwa [hh])]
  exact recordedVote_take_prefix T N fallback ξ _ j (k*N) (Nat.mul_le_mul_right N (by omega))

theorem recordedVote_slots_measurable {ι Ω : Type} [MeasurableSpace Ω]
    (T : Tester ι) [Countable ι] (N : ℕ) (fallback : ι) (hT : T.HasBorelTrace) (ξ : Ω → ℕ → T.Ξ)
    (ω : Ω → Tape ι) (hξ : Measurable ξ) (hω : Measurable ω) (slots : List (ι × ℕ))
    (j : ℕ) (b : Bool) :
    MeasurableSet {p | recordedVote T N fallback (ξ p) (slottedTrace (ω p) slots) j = b} := by
  have hf : MeasurableSet
      {p | recordedVote T N fallback (ξ p) (slottedTrace (ω p) slots) j = true} := by
    simpa only [recordedVote, slottedTrace_drop, slottedTrace_take] using
      (padTo_hasBorelTrace T N fallback hT Ω (fun p => ξ p j) ω
        hξ.eval hω ((slots.drop (j*N)).take N)).2
  cases b
  · simpa only [Set.compl_setOf,Bool.not_eq_true] using hf.compl
  · exact hf

theorem paddedVote_event_measurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (N : ℕ) (fallback : ι) (hT : T.HasBorelTrace) (b : Bool) :
    let P := T.padTo N fallback
    MeasurableSet {p : T.Ξ × Tape ι | P.accept p.1 (P.hist p.1 p.2 N) = b} := by
  intro P
  apply borelTrace_hist_events P (padTo_hasBorelTrace T N fallback hT)
    (fun ξ h => P.accept ξ h = b) _ N
  intro slots
  have hf := (padTo_hasBorelTrace T N fallback hT _ Prod.fst Prod.snd
    measurable_fst measurable_snd slots).2
  cases b
  · simpa only [Set.compl_setOf,Bool.not_eq_true] using hf.compl
  · exact hf

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement

/-- The actual votes, computed on blocks of a single adaptive history, are
independent and each has the same law as one standalone padded round. -/
theorem physical_votes_independent {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) [Nonempty T.Ξ] [IsProbabilityMeasure T.μξ]
    (N K : ℕ) (hN : 0 < N) (fallback : ι) (P : Instance ι)
    (hT : T.HasBorelTrace) (b : Bool) :
    let R := T.repeatPadded N K fallback
    let Pad := T.padTo N fallback
    let μ := R.μξ.prod (streamLaw P)
    let A (j : Fin K) : Set ((ℕ → T.Ξ) × Tape ι) :=
      {p | recordedVote T N fallback p.1 (R.hist p.1 p.2 (K*N)) j = b}
    let E : Set (T.Ξ × Tape ι) := {p | Pad.accept p.1 (Pad.hist p.1 p.2 N) = b}
    iIndepSet A μ ∧ ∀ j, μ (A j) = (T.μξ.prod (streamLaw P)) E := by
  classical
  intro R Pad μ A E
  let Ω := (ℕ → T.Ξ) × Tape ι
  have hR : R.HasBorelTrace := repeatPadded_hasBorelTrace T N K fallback hT
  have hE : MeasurableSet E := paddedVote_event_measurable T N fallback hT b
  have hA (j : Fin K) : MeasurableSet (A j) := by
    exact borelTrace_hist_events R hR (fun ξ h => recordedVote T N fallback ξ h j = b)
      (fun slots => recordedVote_slots_measurable T N fallback hT Prod.fst Prod.snd
        measurable_fst measurable_snd slots j b) (K*N)
  have heA (j : Fin K) : A j = {p : Ω |
      (p.1 j, afterVector (consumedVector (R.hist p.1 p.2 ((j:ℕ)*N))) p.2) ∈ E} := by
    ext p
    change recordedVote T N fallback p.1 (R.hist p.1 p.2 (K*N)) j = b ↔
      Pad.accept (p.1 j) (Pad.hist (p.1 j)
        (afterVector (consumedVector (R.hist p.1 p.2 ((j:ℕ)*N))) p.2) N) = b
    rw [recordedVote,repeatPadded_block_vote T N K fallback p.1 p.2 j j.isLt hN]
  have hstep (j : Fin K) (s : Finset (Fin K)) (hprev : ∀ i ∈ s, i < j) :
      μ ((⋂ i ∈ s, A i) ∩ A j) = μ (⋂ i ∈ s, A i) * (T.μξ.prod (streamLaw P)) E := by
    let Q (ξ : ℕ → T.Ξ) (h : List (ι × ℝ)) := ∀ i ∈ s, recordedVote T N fallback ξ h i = b
    have hp (ξ ξ' ω) (hag : ∀ i, i < (j : ℕ) → ξ i = ξ' i) :
        Q ξ (R.hist ξ ω ((j:ℕ)*N)) ↔ Q ξ' (R.hist ξ' ω ((j:ℕ)*N)) := by
      rw [repeatPadded_hist_seed_past T N K fallback j hN ξ ξ' ω ((j:ℕ)*N) le_rfl hag]
      have he (i : Fin K) (hi : i ∈ s) :
          recordedVote T N fallback ξ (R.hist ξ' ω ((j:ℕ)*N)) i =
            recordedVote T N fallback ξ' (R.hist ξ' ω ((j:ℕ)*N)) i := by
        unfold recordedVote
        rw [hag i (hprev i hi)]
      constructor <;> intro H i hi
      · rw [← he i hi]
        exact H i hi
      · rw [he i hi]
        exact H i hi
    have hm (m : ι → ℕ) : MeasurableSet {p : Ω |
        consumedVector (R.hist p.1 p.2 ((j:ℕ)*N)) = m ∧ Q p.1 (R.hist p.1 p.2 ((j:ℕ)*N))} := by
      apply borelTrace_hist_events R hR (fun ξ h => consumedVector h = m ∧ Q ξ h) _ ((j:ℕ)*N)
      intro slots
      have hc (p : Ω) :
          consumedVector (slottedTrace p.2 slots) = consumedVector (slottedTrace (fun _ _ => 0) slots) := by
        funext i
        simp only [consumedVector, streamCount, slottedTrace, List.countP_map, Function.comp_def]
      have hQ : MeasurableSet {p : Ω | Q p.1 (slottedTrace p.2 slots)} := by
        have he : {p : Ω | Q p.1 (slottedTrace p.2 slots)} =
            ⋂ i : Fin K, ⋂ hi : i ∈ s, {p : Ω |
              recordedVote T N fallback p.1 (slottedTrace p.2 slots) i = b} := by
          ext p
          simp [Q]
        rw [he]
        exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
          recordedVote_slots_measurable T N fallback hT Prod.fst Prod.snd
            measurable_fst measurable_snd slots i b))
      simp_rw [hc]
      exact (MeasurableSet.const _).inter hQ
    have he : {p : Ω | Q p.1 (R.hist p.1 p.2 ((j:ℕ)*N))} = ⋂ i ∈ s, A i := by
      ext p
      simp only [Set.mem_ofPred_eq, Q, Set.mem_iInter]
      constructor <;> intro H i hi
      · change recordedVote T N fallback p.1 (R.hist p.1 p.2 (K*N)) i = b
        rw [← repeatPadded_recordedVote_past T N K fallback p.1 p.2 i j (hprev i hi) j.isLt.le]
        exact H i hi
      · change recordedVote T N fallback p.1 (R.hist p.1 p.2 ((j:ℕ)*N)) i = b
        rw [repeatPadded_recordedVote_past T N K fallback p.1 p.2 i j (hprev i hi) j.isLt.le]
        exact H i hi
    have h := round_seed_table_factor T N K fallback j P Q E hE hp hm
    change μ ({p : Ω | Q p.1 (R.hist p.1 p.2 ((j:ℕ)*N))} ∩
      {p : Ω | (p.1 j, afterVector (consumedVector (R.hist p.1 p.2 ((j:ℕ)*N))) p.2) ∈ E}) =
      μ {p : Ω | Q p.1 (R.hist p.1 p.2 ((j:ℕ)*N))} * (T.μξ.prod (streamLaw P)) E at h
    simpa only [he, ← heA j] using h
  have hmarg (j : Fin K) : μ (A j) = (T.μξ.prod (streamLaw P)) E := by
    simpa using hstep j ∅ (by simp)
  refine ⟨(iIndepSet_iff_meas_biInter hA).mpr ?_,hmarg⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hprev ih =>
    have hj : j ∉ s := fun hj => lt_irrefl _ (hprev _ hj)
    rw [Finset.set_biInter_insert, Set.inter_comm, hstep j s hprev, ih, ← hmarg j, Finset.prod_insert hj,
      mul_comm]

end MetricMinTest.Supplement
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem padded_accept_true_iff_base {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N : ℕ) (fallback : ι) (ξ : T.Ξ) (ω : Tape ι)
    (hstop : T.next ξ (T.hist ξ ω N) = none) :
    (T.padTo N fallback).accept ξ ((T.padTo N fallback).hist ξ ω N) = true ↔ T.Accepts ξ ω := by
  rw [padTo_accept_at_horizon T N fallback ξ ω hstop]
  constructor
  · intro h
    exact ⟨N,hstop,h⟩
  · rintro ⟨n,hn,ha⟩
    by_cases h : n ≤ N
    · rwa [hist_const_after_terminal T ξ ω n N h hn]
    · have he := hist_const_after_terminal T ξ ω N n (le_of_not_ge h) hstop
      rwa [he] at ha

theorem repeatPadded_final_stop {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N K : ℕ) (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    (T.repeatPadded N K fallback).next ξ
      ((T.repeatPadded N K fallback).hist ξ ω (K*N)) = none := by
  have hh := repeatPadded_hist_length T N K fallback ξ ω (K*N) le_rfl
  change (if ((T.repeatPadded N K fallback).hist ξ ω (K*N)).length < K*N then
    some _ else none) = none
  rw [hh,if_neg (lt_irrefl _)]

theorem fin_vote_card (K : ℕ) (f : ℕ → Bool) :
    ((List.range K).filter f).length =
      ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K => f j.val)).card := by
  classical
  have he : (((Finset.univ : Finset (Fin K)).filter (fun j : Fin K => f j.val)).map Fin.valEmbedding) =
      ((List.range K).filter f).toFinset := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.valEmbedding_apply,List.mem_toFinset,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · rintro ⟨hj,hf⟩
      exact ⟨⟨j,hj⟩,hf,rfl⟩
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), ← he, Finset.card_map]

theorem repeatPadded_accepts_iff_majority {ι : Type} [DecidableEq ι] (T : Tester ι)
    (N K : ℕ) (fallback : ι) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    let R := T.repeatPadded N K fallback
    R.Accepts ξ ω ↔
      K/2 < ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K =>
        recordedVote T N fallback ξ (R.hist ξ ω (K*N)) j)).card := by
  intro R
  have hf := repeatPadded_final_stop T N K fallback ξ ω
  have he : R.Accepts ξ ω ↔ R.accept ξ (R.hist ξ ω (K*N)) = true := by
    constructor
    · rintro ⟨n,hn,ha⟩
      by_cases h : n ≤ K*N
      · rwa [hist_const_after_terminal R ξ ω n (K*N) h hn]
      · rwa [hist_const_after_terminal R ξ ω (K*N) n (le_of_not_ge h) hf] at ha
    · intro h
      exact ⟨K*N,hf,h⟩
  rw [he]
  change decide (K/2 < ((List.range K).filter (fun k =>
    recordedVote T N fallback ξ (R.hist ξ ω (K*N)) k)).length) = true ↔ _
  rw [decide_eq_true_eq, fin_vote_card]

end MetricMinTest

namespace MetricMinTest.Supplement

open Classical in
private theorem finite_majority_bound {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (m : ℕ) (E : I → Set Ω) (hcard : Fintype.card I = 2*m)
    (hind : iIndepSet E μ) (hp : ∀ i, μ (E i) ≤ 1/16) :
    μ {x | m ≤ ((Finset.univ : Finset I).filter (fun i => x ∈ E i)).card}
      ≤ (1/4 : ℝ≥0∞)^m := by
  refine (independent_failure_count_bound μ E (1/16) m hind hp).trans_eq ?_
  rw [hcard,pow_mul,← mul_pow]
  norm_num
  have he : ENNReal.ofReal ((4 : ℝ)/16) = ENNReal.ofReal ((1 : ℝ)/4) := by norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at he
  have he' : (4 : ℝ≥0∞)*16⁻¹ = 4⁻¹ := by
    simpa [div_eq_mul_inv] using he
  rw [he']

/-- The measured event uses a uniform abstract predicate, so the proof
does not depend on which decidability instance the caller uses. -/
private theorem measure_most_votes {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (m : ℕ) (E : I → Set Ω) (hcard : Fintype.card I = 2*m)
    (hind : iIndepSet E μ) (hp : ∀ i, μ (E i) ≤ 1/16) (Bad : Set Ω)
    (hbad : ∀ x ∈ Bad, ∃ U : Finset I, m ≤ U.card ∧ ∀ i ∈ U, x ∈ E i) :
    μ Bad ≤ (1/4 : ℝ≥0∞)^m := by
  classical
  refine (measure_mono ?_).trans (finite_majority_bound μ m E hcard hind hp)
  intro x hx
  obtain ⟨U,hm,hu⟩ := hbad x hx
  exact hm.trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu i hi⟩))

/-- Amplify a bounded 1/16-confidence tester using independent votes from
actual stream queries, not independent private seeds alone. -/
theorem repeatPadded_valid_amplified {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) [Nonempty T.Ξ] (N : ℕ) (hN : 0 < N) (fallback : ι)
    (d : ι → ι → ℝ) (γ δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hTrace : T.HasBorelTrace) (hvalid : T.IsValid d γ (1/16))
    (hbound : ∀ ξ ω, T.stopTime ξ ω ≤ (N : ℕ∞)) :
    let m : ℕ := ⌈Real.log (1/δ)/Real.log 4⌉₊
    (T.repeatPadded N (2*m) fallback).IsValid d γ δ := by
  classical
  intro m
  let K := 2*m
  let R := T.repeatPadded N K fallback
  let Pad := T.padTo N fallback
  let Ω := (ℕ → T.Ξ) × Tape ι
  obtain ⟨hp,hTa,hTs,herr⟩ := hvalid
  letI : IsProbabilityMeasure T.μξ := hp
  have hR : R.HasBorelTrace := repeatPadded_hasBorelTrace T N K fallback hTrace
  have hnext (qs : List (Option ι)) (q : Option ι) :
      MeasurableSet {p : Ω | R.next p.1 (fixedHistory p.2 qs) = q} := by
    simpa only [fixedHistory_slots,slottedTrace] using
      (hR Ω Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)).1 q
  have haccept (qs : List (Option ι)) :
      MeasurableSet {p : Ω | R.accept p.1 (fixedHistory p.2 qs) = true} := by
    simpa only [fixedHistory_slots,slottedTrace] using
      (hR Ω Prod.fst Prod.snd measurable_fst measurable_snd (fixedSlots qs)).2
  have hRA : MeasurableSet {p : Ω | R.Accepts p.1 p.2} :=
    measurable_terminal_decision_of_fixed_paths R hnext haccept
  have hRs : Measurable (fun p : Ω => (R.stopTime p.1 p.2 : ℝ≥0∞)) :=
    measurable_stopTime_of_fixed_paths R hnext
  have hprob : IsProbabilityMeasure R.μξ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => T.μξ)))
  letI : IsProbabilityMeasure R.μξ := hprob
  have htarget : (1/4 : ℝ≥0∞)^m ≤ ENNReal.ofReal δ := amplify_quarter_ceiling δ hδ
  refine ⟨hprob,hRA,hRs,fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : Ω | R.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp'
      have h := repeatPadded_stopTime_le T N K fallback p.1 p.2
      change R.stopTime p.1 p.2 = ⊤ at hp'
      change R.stopTime p.1 p.2 ≤ _ at h
      rw [hp',top_le_iff] at h
      exact ENat.natCast_ne_top _ h
    rw [he,measure_empty]
  · intro hbad
    let μ := R.μξ.prod (streamLaw P)
    let A (j : Fin K) : Set Ω := {p | recordedVote T N fallback p.1 (R.hist p.1 p.2 (K*N)) j = true}
    let E : Set (T.Ξ × Tape ι) := {p | Pad.accept p.1 (Pad.hist p.1 p.2 N) = true}
    have hE : E = {p | T.Accepts p.1 p.2} := by
      ext p
      have ht : T.next p.1 (T.hist p.1 p.2 N) = none := by
        obtain ⟨n,hn,he⟩ := (stopTime_le_iff_has_terminal_prefix T p.1 p.2 N).1 (hbound _ _)
        rwa [hist_const_after_terminal T p.1 p.2 n N hn he]
      exact padded_accept_true_iff_base T N fallback p.1 p.2 ht
    obtain ⟨hi,hm⟩ := physical_votes_independent T N K hN fallback P hTrace true
    have hlim (j) : μ (A j) ≤ (1/16 : ℝ≥0∞) := by
      change ∀ j, μ (A j) = (T.μξ.prod (streamLaw P)) E at hm
      rw [hm j,hE]
      simpa using (herr P hP).2.1 hbad
    have hac : {p : Ω | R.Accepts p.1 p.2} ⊆ {p |
        m ≤ ((Finset.univ : Finset (Fin K)).filter (fun j => p ∈ A j)).card} := by
      intro p h
      have hh := (repeatPadded_accepts_iff_majority T N K fallback p.1 p.2).1 h
      change K/2 < ((Finset.univ : Finset (Fin K)).filter (fun j => p ∈ A j)).card at hh
      change m ≤ _
      have hK : K/2 = m := by dsimp [K]; omega
      omega
    change μ {p : Ω | R.Accepts p.1 p.2} ≤ _
    apply (measure_most_votes μ m A (Fintype.card_fin K) hi hlim _ ?_).trans htarget
    intro x hx
    refine ⟨(Finset.univ : Finset (Fin K)).filter (fun j => x ∈ A j), hac hx,
      fun i hi' => (Finset.mem_filter.mp hi').2⟩
  · intro hpos
    let μ := R.μξ.prod (streamLaw P)
    let A (j : Fin K) : Set Ω := {p | recordedVote T N fallback p.1 (R.hist p.1 p.2 (K*N)) j = false}
    let E : Set (T.Ξ × Tape ι) := {p | Pad.accept p.1 (Pad.hist p.1 p.2 N) = false}
    let A₀ : Set (T.Ξ × Tape ι) := {p | T.Accepts p.1 p.2}
    let A₁ : Set Ω := {p | R.Accepts p.1 p.2}
    have hE : E = A₀ᶜ := by
      ext p
      have ht : T.next p.1 (T.hist p.1 p.2 N) = none := by
        obtain ⟨n,hn,he⟩ := (stopTime_le_iff_has_terminal_prefix T p.1 p.2 N).1 (hbound _ _)
        rwa [hist_const_after_terminal T p.1 p.2 n N hn he]
      change Pad.accept p.1 (Pad.hist p.1 p.2 N) = false ↔ ¬ T.Accepts p.1 p.2
      rw [← padded_accept_true_iff_base T N fallback p.1 p.2 ht]
      cases Pad.accept p.1 (Pad.hist p.1 p.2 N) <;> simp
    obtain ⟨hi,hm⟩ := physical_votes_independent T N K hN fallback P hTrace false
    have hlim (j) : μ (A j) ≤ (1/16 : ℝ≥0∞) := by
      change ∀ j, μ (A j) = (T.μξ.prod (streamLaw P)) E at hm
      rw [hm j,hE,measure_compl hTa (measure_ne_top _ _), measure_univ]
      have h := (herr P hP).2.2 hpos
      have h' := tsub_le_tsub_left h (1 : ℝ≥0∞)
      refine h'.trans ?_
      rw [ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1/16), ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel (by simp) (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)]
      norm_num
    have hac : A₁ᶜ ⊆ {p |
        m ≤ ((Finset.univ : Finset (Fin K)).filter (fun j => p ∈ A j)).card} := by
      intro p h
      let f (i : Fin K) := recordedVote T N fallback p.1 (R.hist p.1 p.2 (K*N)) i
      have hK : K/2 = m := by dsimp [K]; omega
      have hyes : ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K => f j)).card ≤ m := by
        rw [← hK]
        apply le_of_not_gt
        intro hh
        exact h ((repeatPadded_accepts_iff_majority T N K fallback p.1 p.2).2 hh)
      have hsum : ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K => f j)).card +
          ((Finset.univ : Finset (Fin K)).filter (fun j => f j = false)).card = K := by
        simpa [Bool.not_eq_true] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (fun j => f j = true)
      change m ≤ ((Finset.univ : Finset (Fin K)).filter (fun j => f j = false)).card
      have hK₂ : K = 2*m := rfl
      omega
    have hc : μ A₁ᶜ ≤ ENNReal.ofReal δ := by
      apply (measure_most_votes μ m A (Fintype.card_fin K) hi hlim A₁ᶜ ?_).trans htarget
      intro x hx
      refine ⟨(Finset.univ : Finset (Fin K)).filter (fun j => x ∈ A j), hac hx,
      fun i hi' => (Finset.mem_filter.mp hi').2⟩
    have hem : μ A₁ = 1 - μ A₁ᶜ := by
      calc
        _ = μ ((A₁ᶜ)ᶜ) := by rw [compl_compl]
        _ = _ := by rw [measure_compl hRA.compl (measure_ne_top μ _),measure_univ]
    change ENNReal.ofReal (1-δ) ≤ μ A₁
    rw [hem,ENNReal.ofReal_sub 1 hδ.1.le,ENNReal.ofReal_one]
    exact tsub_le_tsub_left hc 1

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

/-- A fixed-confidence bounded-budget tester at cost of order H(1+log ρ).
Independent repetition can amplify this fixed confidence to the user's δ. -/
theorem exists_regional_fixed_confidence_borel {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (Z : Finset ι) (r : ℝ)
    (hr0 : 0 ≤ r) (hrγ : r < γ) (hZ : IsRCover d Z r) :
    ∃ (N : ℕ) (T : Tester ι), 0 < N ∧ Nonempty T.Ξ ∧ T.HasBorelTrace ∧
      T.IsValid d γ (1/16) ∧
      (∀ ξ ω, T.stopTime ξ ω ≤ (N : ℕ∞)) ∧
      N = ⌈32 * (regionWorkload d γ Z r *
        (16*Real.log (regionRatio d γ Z r)+15*Real.log 32+1))⌉₊ := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let η := γ-r
  let H := regionWorkload d γ Z r
  let ρ := regionRatio d γ Z r
  let D := H*(16*Real.log ρ + 15*Real.log 32 + 1)
  have hn (i j : ι) : 0 ≤ d i j := by
    have hh := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at hh
    linarith
  obtain ⟨hH,_,hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ.1 hrγ hd.1 hn
  have hD : 0 < D := by
    have hlog : 0 ≤ Real.log ρ := Real.log_nonneg hρ
    have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    exact mul_pos hH (by linarith)
  obtain ⟨w,hw,hm,hf⟩ := regionWorkload_attained d γ r Z hd.1 hrγ
  let ord := (Finset.univ : Finset ι).toList
  have hnd : ord.Nodup := Finset.nodup_toList _
  have hall (z : ι) : z ∈ ord := by simp [ord]
  let T := twoPhase d γ (1/32) Z r w ord
  have hδ : (1/32 : ℝ) ∈ Set.Ioc (0 : ℝ) (1/4) := ⟨by norm_num,by norm_num⟩
  obtain ⟨hv,_,hcost⟩ := MetricMinTest.Supplement.theorem_C_1 d hd γ (1/32) hγ hδ r hr0 hrγ Z hZ w hw hm hf ord hnd hall
  let C (P : Instance ι) := ∫⁻ p, (T.stopTime p.1 p.2 : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))
  have hs : (⨆ (P : Instance ι) (_ : IsPositive d γ P), C P) ≤ ENNReal.ofReal D := by
    change (⨆ (P : Instance ι) (_ : IsPositive d γ P), C P) ≤
      ENNReal.ofReal (H*(16*Real.log ρ + 15*Real.log (1/(1/32)) + 1)) at hcost
    simpa [D] using hcost
  have hc : ∀ P : Instance ι, IsPositive d γ P → C P ≤ ENNReal.ofReal D := by
    intro P hp
    have hh : C P ≤ (⨆ (_ : IsPositive d γ P), C P) := le_iSup (fun _ : IsPositive d γ P => C P) hp
    exact (le_iSup_of_le P hh).trans hs
  let N : ℕ := ⌈32*D⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have ht := rejectAtCap_valid_of_mean T N hN d γ (1/32) (1/32)
    (by norm_num) (by norm_num) hv ?_
  · have hNonempty : Nonempty (T.rejectAtCap N).Ξ := ⟨fun _ => Classical.choice inferInstance⟩
    have hTrace : (T.rejectAtCap N).HasBorelTrace :=
      rejectAtCap_hasBorelTrace T N (twoPhase_hasBorelTrace d γ (1/32) Z r w ord)
    refine ⟨N,T.rejectAtCap N,hN,hNonempty,hTrace,?_,rejectAtCap_stopTime_le T N,?_⟩
    · convert ht using 2 <;> norm_num
    · rfl
  · intro P hp
    refine (hc P hp).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/32)]
    apply ENNReal.ofReal_le_ofReal
    have hN' : 32*D ≤ (N : ℝ) := Nat.le_ceil _
    linarith


/-- The budget branch depending on the regional ratio, established by
bounded repeated rounds on the actual adaptive trace. -/
theorem Bstar_le_amplified_screening {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    let C : ℝ := (4/Real.log 4)*(32*(15*Real.log 32+17)+1)
    Bstar d γ δ ≤ ENNReal.ofReal (C * infoWorkload d γ * Real.log (1/δ) *
      (1+Real.log (regionRatio d γ Finset.univ 0))) := by
  classical
  intro C
  have hu : IsRCover d Finset.univ 0 := by
    refine ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ i,?_⟩⟩
    exact (hd.1 i).le
  obtain ⟨N,T,hN,hΞ,hTrace,hvalid,hNt,hcap⟩ :=
    exists_regional_fixed_confidence_borel d hd γ hγ Finset.univ 0 le_rfl hγ.1 hu
  letI : Nonempty T.Ξ := hΞ
  let fallback : ι := Classical.choice inferInstance
  let m : ℕ := ⌈Real.log (1/δ) / Real.log 4⌉₊
  let R := T.repeatPadded N (2*m) fallback
  have hR : R.IsValid d γ δ :=
    repeatPadded_valid_amplified T N hN fallback d γ δ hδ hTrace hvalid hNt
  have he : Bstar d γ δ ≤ ((2*m*N : ℕ) : ℝ≥0∞) := by
    unfold Bstar
    exact iInf_le_of_le (2*m*N) (iInf_le _ ⟨R,hR,repeatPadded_stopTime_le T N (2*m) fallback⟩)
  let H := regionWorkload d γ Finset.univ 0
  let ρ := regionRatio d γ Finset.univ 0
  have hnon (i j : ι) : 0 ≤ d i j := by
    have h := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at h
    linarith
  obtain ⟨Hpos,Hγ,hρ⟩ :=
    regionWorkload_cost_conditions d γ 0 Finset.univ Finset.univ_nonempty hγ.1 hd.1 hnon
  have hH : 1 ≤ H := by
    change 0 < H at Hpos
    change 1 ≤ H*(γ-0)^2 at Hγ
    have hg : (γ-0)^2 ≤ 1 := by
      have hh := mul_le_mul hγ.2 hγ.2 hγ.1.le (by norm_num : (0 : ℝ) ≤ 1/4)
      nlinarith
    have h := mul_le_mul_of_nonneg_left hg Hpos.le
    nlinarith
  let B : ℕ := ⌈32*(H*(16*Real.log ρ + 15*Real.log 32+1))⌉₊
  have hNB : N ≤ B := hcap.le
  have HB : ((2*m*B : ℕ) : ℝ) ≤ C*H*Real.log (1/δ)*(1+Real.log ρ) :=
    amplify_sample_budget H ρ δ hH hρ hδ
  refine he.trans ?_
  rw [← regionWorkload_univ_zero, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact (by exact_mod_cast Nat.mul_le_mul_left (2*m) hNB :
    ((2*m*N : ℕ) : ℝ) ≤ ((2*m*B : ℕ) : ℝ)).trans HB

end MetricMinTest.Supplement
end

section
open MeasureTheory
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem screening_infoWorkload_ge_one {ι : Type} [Fintype ι] [Nonempty ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    1 ≤ infoWorkload d γ := by
  have hn (i j : ι) : 0 ≤ d i j := by
    have h := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at h
    linarith
  obtain ⟨hp,hq,_⟩ :=
    regionWorkload_cost_conditions d γ 0 Finset.univ Finset.univ_nonempty hγ.1 hd.1 hn
  rw [← regionWorkload_univ_zero]
  have hg : (γ-0)^2 ≤ 1 := by
    have hh := mul_le_mul hγ.2 hγ.2 hγ.1.le (by norm_num : (0 : ℝ) ≤ 1/4)
    nlinarith
  exact hq.trans (by simpa using mul_le_mul_of_nonneg_left hg hp.le)

theorem screening_log_card_ge_log_four {ι : Type} [Fintype ι] [Nonempty ι]
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    Real.log 4 ≤ Real.log ((Fintype.card ι : ℝ)/δ) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Real.log_le_log (by norm_num)
  exact (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])

/-- Round the logarithmic sample budget from B.2 into an absolute constant
times H log(k/δ). -/
theorem Bstar_log_card_of_ceiling {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4))
    (hB : Bstar d γ δ ≤ ((⌈24*infoWorkload d γ*Real.log ((Fintype.card ι : ℝ)/δ)⌉₊ : ℕ) : ℝ≥0∞)) :
    Bstar d γ δ ≤
      ENNReal.ofReal ((24+(Real.log 4)⁻¹)*infoWorkload d γ * Real.log ((Fintype.card ι : ℝ)/δ)) := by
  let H := infoWorkload d γ
  let L := Real.log ((Fintype.card ι : ℝ)/δ)
  have hH : 1 ≤ H := screening_infoWorkload_ge_one d hd γ hγ
  have hL : Real.log 4 ≤ L := screening_log_card_ge_log_four (ι:=ι) δ hδ
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ L := h4.le.trans hL
  have hH0 : 0 ≤ H := by linarith
  have hh : Real.log 4 ≤ H*L := hL.trans (by simpa using mul_le_mul_of_nonneg_right hH hL0)
  have h1 : 1 ≤ (Real.log 4)⁻¹*(H*L) := by
    have h := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h4.le)
    rwa [inv_mul_cancel₀ h4.ne'] at h
  have hround : (⌈24*H*L⌉₊ : ℝ) ≤ 24*H*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine hB.trans ?_
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  change (⌈24*H*L⌉₊ : ℝ) ≤ (24+(Real.log 4)⁻¹)*H*L
  nlinarith

end MetricMinTest.Supplement
end

open MeasureTheory MetricMinTest MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

private theorem parent_signedProb (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    IsProbabilityMeasure (signedBernoulli γ) := by
  constructor
  have ha : 0 ≤ (1+γ)/2 := by linarith [hγ.1]
  have hb : 0 ≤ (1-γ)/2 := by linarith [hγ.2]
  simp [signedBernoulli, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add ha hb] <;> congr 1 <;> ring

private theorem parent_signedMean (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    (∫ x, x ∂ signedBernoulli γ) = γ := by
  have ha : 0 ≤ (1+γ)/2 := by linarith [hγ.1]
  have hb : 0 ≤ (1-γ)/2 := by linarith [hγ.2]
  letI : IsFiniteMeasure (ENNReal.ofReal ((1+γ)/2) • Measure.dirac (1:ℝ)) := by
    constructor; simp [Measure.smul_apply, ENNReal.ofReal_lt_top]
  letI : IsFiniteMeasure (ENNReal.ofReal ((1-γ)/2) • Measure.dirac (-1:ℝ)) := by
    constructor; simp [Measure.smul_apply, ENNReal.ofReal_lt_top]
  have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal ((1+γ)/2) • Measure.dirac 1) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have h2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal ((1-γ)/2) • Measure.dirac (-1)) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [signedBernoulli, integral_add_measure h1 h2]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] <;> ring

private theorem parent_signedSupport (γ : ℝ) :
    signedBernoulli γ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  have h : MeasurableSet ((Set.Icc (-1:ℝ) 1)ᶜ) := measurableSet_Icc.compl
  norm_num [signedBernoulli, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ h, Set.mem_Icc]

private theorem parent_Cstar_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    ENNReal.ofReal (infoWorkload d γ * Real.log (1/δ) / 8) ≤ Cstar d γ δ := by
  let P : Instance ι := ⟨fun _ => signedBernoulli γ, fun _ => parent_signedProb γ hγ,
    fun _ => parent_signedSupport γ⟩
  have hm (i : ι) : P.mean i = γ := parent_signedMean γ hγ
  have hP : IsPositive d γ P := by
    refine ⟨?_, fun i => (hm i).ge⟩
    intro i j
    rw [hm, hm, sub_self, abs_zero]
    have hn := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at hn
    linarith
  unfold Cstar
  refine le_iInf fun T => le_iInf fun hT => ?_
  obtain ⟨hcost,hbound⟩ := theorem_3_1 d hd γ δ hγ hδ T hT P (fun _ => rfl)
  let EC (Q : Instance ι) :=
    ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ℝ≥0∞) ∂(T.μξ.prod (streamLaw Q))
  have hs : EC P ≤ ⨆ Q : Instance ι, ⨆ _ : IsPositive d γ Q, EC Q :=
    le_iSup_of_le P (le_iSup (fun _ : IsPositive d γ P => EC P) hP)
  exact (ENNReal.ofReal_le_ofReal hbound).trans (hcost.trans hs)

private theorem parent_budget_second {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    Bstar d γ δ ≤ ENNReal.ofReal ((24+(Real.log 4)⁻¹)*infoWorkload d γ*Real.log ((Fintype.card ι : ℝ)/δ)) := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨w, hw0, _, hw⟩ :=
    regionWorkload_attained d γ 0 Finset.univ hd.1 hγ.1
  have hf (i : ι) : 1 ≤ ∑ j,w j * (max (γ-d i j) 0)^2 := by
    simpa only [sub_zero] using hw i (Finset.mem_univ _)
  exact Bstar_log_card_of_ceiling d hd γ δ hγ hδ
    (theorem_B_2 d hd γ δ hγ hδ w hw0 hf).2.2

end MetricMinTest.Supplement

theorem solution :
    ∃ C₁ c₂ C₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ), IsPseudometric d →
      ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        ENNReal.ofReal (infoWorkload d γ * Real.log (1 / δ) / 8) ≤ Cstar d γ δ ∧
        Cstar d γ δ ≤ ENNReal.ofReal (infoWorkload d γ *
          (15 * Real.log (1 / δ) + 16 * Real.log (regionRatio d γ Finset.univ 0) + 1)) ∧
        Bstar d γ δ ≤ ENNReal.ofReal (C₁ * infoWorkload d γ *
          min (Real.log (1 / δ) * (1 + Real.log (regionRatio d γ Finset.univ 0)))
            (Real.log ((Fintype.card ι : ℝ) / δ))) ∧
        (δ ≤ 1 / regionRatio d γ Finset.univ 0 →
          ENNReal.ofReal (c₂ * infoWorkload d γ * Real.log (1 / δ)) ≤ Cstar d γ δ ∧
          Cstar d γ δ ≤ ENNReal.ofReal (C₂ * infoWorkload d γ * Real.log (1 / δ))) ∧
        ∀ (Z : Finset ι) (r : ℝ), 0 ≤ r → r < γ → IsRCover d Z r →
          Cstar d γ δ ≤ ENNReal.ofReal (regionWorkload d γ Z r *
            (15 * Real.log (1 / δ) + 16 * Real.log (regionRatio d γ Z r) + 1)) := by
  classical
  let A : ℝ := (4/Real.log 4)*(32*(15*Real.log 32+17)+1)
  let B : ℝ := 24 + (Real.log 4)⁻¹
  let C : ℝ := 31 + (Real.log 4)⁻¹
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max A B, 1/8, C, hA.trans_le (le_max_left _ _), by norm_num, hC, ?_⟩
  intro ι _ _ _ d hd γ δ hγ hδ
  have hlo := parent_Cstar_lower d hd γ δ hγ hδ
  have hup := Cstar_le_screening d hd γ δ hγ hδ
  have hfirst := Bstar_le_amplified_screening d hd γ δ hγ hδ
  have hsecond := parent_budget_second d hd γ δ hγ hδ
  let H := infoWorkload d γ
  let L := Real.log (1/δ)
  let S := 1 + Real.log (regionRatio d γ Finset.univ 0)
  let K := Real.log ((Fintype.card ι : ℝ) / δ)
  have hH : 0 ≤ H := zero_le_one.trans (screening_infoWorkload_ge_one d hd γ hγ)
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hK : 0 ≤ K := h4.le.trans (screening_log_card_ge_log_four (ι:=ι) δ hδ)
  have hnon (i j : ι) : 0 ≤ d i j := by
    have hg := hd.2.2 i j i
    rw [hd.1 i, ← hd.2.1 i j] at hg
    linarith
  obtain ⟨_,_,hρ⟩ := regionWorkload_cost_conditions d γ 0 Finset.univ
    Finset.univ_nonempty hγ.1 hd.1 hnon
  have hS : 0 ≤ S := add_nonneg zero_le_one (Real.log_nonneg hρ)
  have hF : Bstar d γ δ ≤ ENNReal.ofReal ((max A B)*H*(L*S)) := by
    refine hfirst.trans (ENNReal.ofReal_le_ofReal ?_)
    change A*H*L*S ≤ (max A B)*H*(L*S)
    rw [mul_assoc (A*H)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)
      (mul_nonneg hL hS)
  have hG : Bstar d γ δ ≤ ENNReal.ofReal ((max A B)*H*K) :=
    hsecond.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hH) hK))
  have hmin : Bstar d γ δ ≤ ENNReal.ofReal ((max A B)*H*min (L*S) K) := by
    rcases le_total (L*S) K with hs | hs
    · simpa only [min_eq_left hs] using hF
    · simpa only [min_eq_right hs] using hG
  refine ⟨hlo, hup, hmin, ?_, ?_⟩
  · intro hs
    refine ⟨?_, Cstar_upper_small_error d hd γ δ hγ hδ hs⟩
    have he : (1/8 : ℝ)*H*L = H*L/8 := by ring
    rw [he]
    exact hlo
  · intro Z r hr0 hrγ hz
    exact Cstar_le_regional_screening d hd γ δ hγ hδ Z r hr0 hrγ hz


#print axioms solution
