-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_H_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T01:15:35.529489+00:00
-- url     : https://prove2.me/submissions/840e3a58-9705-4d1a-a435-3e899f131dd2

import Definitions.hex_50.hex_1c.Def_MetricMinTest_IsViolating
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c5.hex_42.Def_MetricMinTest_signedBernoulli
import Definitions.hex_04.hex_d8.Def_MetricMinTest_Ddelta
import Definitions.hex_d8.hex_f0.Def_MetricMinTest_Supplement_InBlockClass
import Definitions.hex_e1.hex_49.Def_MetricMinTest_Supplement_blockWorkload
import Definitions.hex_2e.hex_72.Def_MetricMinTest_Supplement_IsBlockPositive
import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_03.hex_99.Def_MetricMinTest_Supplement_Cstar
import Definitions.hex_f2.hex_9d.Def_MetricMinTest_Supplement_mixedWorkload
import Definitions.hex_9e.hex_de.Def_MetricMinTest_Supplement_singleCoverInf
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Theorems.hex_3f.hex_d9.Thm_MetricMinTest_lemma_A_1
import Definitions.hex_00.hex_1e.Def_MetricMinTest_Supplement_IsValidOn
import Definitions.hex_8f.hex_df.Def_MetricMinTest_Supplement_IsCertCover
import Definitions.hex_d4.hex_ac.Def_MetricMinTest_Supplement_certCoverCost
import Definitions.hex_aa.hex_a8.Def_MetricMinTest_Supplement_certCoverOpt

section

 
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

 
section
open MeasureTheory ProbabilityTheory

namespace MetricMinTest.Supplement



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

 
section
open MeasureTheory MeasurableEquiv

namespace MetricMinTest.Supplement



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

 
section
namespace MetricMinTest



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

 
section
namespace MetricMinTest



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



theorem next_eq_of_masked_stream {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) (j : ι) (m n : ℕ)
    (agree : ∀ i c, i ≠ j ∨ c < m → ω i c = ω' i c)
    (hbudget : (T.hist ξ ω n).countP (fun p => decide (p.1 = j)) ≤ m) :
    T.next ξ (T.hist ξ ω n) = T.next ξ (T.hist ξ ω' n) :=
  congrArg (T.next ξ) (hist_eq_of_masked_stream T ξ ω ω' j m n agree hbudget)

end MetricMinTest
end

 
section
namespace MetricMinTest

 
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

 
section
namespace MetricMinTest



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

 
section
namespace MetricMinTest

 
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

 
section
open scoped BigOperators

namespace MetricMinTest.Supplement

 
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

 
section
namespace MetricMinTest.Supplement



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

 
section
namespace MetricMinTest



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

 
def consumedVector {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) : ι → ℕ :=
  fun i => streamCount i h

 
def afterVector {ι : Type} (m : ι → ℕ) (ω : Tape ι) : Tape ι :=
  fun i t => ω i (m i + t)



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
namespace MetricMinTest.Supplement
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

end


section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



structure RegionalStage (ι Ω σ : Type) where
  test : Tester ι
  seed : Ω → test.Ξ
  enabled : Ω → σ → Bool
  update : σ → Bool → σ

noncomputable def regionalScan {ι Ω σ : Type} :
    List (RegionalStage ι Ω σ) → Ω → σ → List (ι × ℝ) → σ × Option ι
  | [], _, s, _ => (s,none)
  | a::as, ξ, s, h =>
    if a.enabled ξ s then
      let h₀ := replayUntilStop a.test (a.seed ξ) h
      match a.test.next (a.seed ξ) h₀ with
      | some j => (s,some j)
      | none => regionalScan as ξ (a.update s (a.test.accept (a.seed ξ) h₀))
                  (h.drop h₀.length)
    else regionalScan as ξ s h

noncomputable abbrev regionalTester {ι Ω σ : Type} [MeasurableSpace Ω]
    (program : List (RegionalStage ι Ω σ)) (μ : Measure Ω)
    (start : Ω → σ) (final : σ → Bool) : Tester ι where
  Ξ := Ω
  μξ := μ
  next := fun ξ h => (regionalScan program ξ (start ξ) h).2
  accept := fun ξ h => final (regionalScan program ξ (start ξ) h).1

theorem regionalScan_skip {ι Ω σ : Type} (a : RegionalStage ι Ω σ)
    (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ) (xs : List (ι × ℝ))
    (h : a.enabled ξ s = false) :
    regionalScan (a::as) ξ s xs = regionalScan as ξ s xs := by
  simp [regionalScan,h]

theorem regionalScan_active {ι Ω σ : Type} (a : RegionalStage ι Ω σ)
    (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ) (xs : List (ι × ℝ))
    (he : a.enabled ξ s = true) (hr : replayUntilStop a.test (a.seed ξ) xs = xs)
    (j : ι) (ht : a.test.next (a.seed ξ) xs = some j) :
    regionalScan (a::as) ξ s xs = (s,some j) := by
  simp [regionalScan,he,hr,ht]

theorem regionalScan_complete {ι Ω σ : Type} (a : RegionalStage ι Ω σ)
    (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ) (xs zs : List (ι × ℝ))
    (he : a.enabled ξ s = true) (hr : replayUntilStop a.test (a.seed ξ) xs = xs)
    (ht : a.test.next (a.seed ξ) xs = none) :
    regionalScan (a::as) ξ s (xs++zs) =
      regionalScan as ξ (a.update s (a.test.accept (a.seed ξ) xs)) zs := by
  have E := (replay_append_stopped a.test (a.seed ξ) xs zs
    (by simpa only [hr] using ht)).trans hr
  simp [regionalScan,he,E,ht]



theorem regionalScan_fibre {ι Ω σ X : Type} [Countable ι] [MeasurableSpace X]
    (as : List (RegionalStage ι Ω σ)) (ξ : X → Ω) (ω : X → Tape ι)
    (hω : Measurable ω)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace ∧ Measurable (a.seed ∘ ξ) ∧
       ∀ s, MeasurableSet {p | a.enabled (ξ p) s = true})
    (s : σ) (slots : List (ι × ℕ)) (v : σ × Option ι) :
    MeasurableSet {p | regionalScan as (ξ p) s (slottedTrace (ω p) slots) = v} := by
  classical
  induction as generalizing s slots v with
  | nil =>
    change MeasurableSet {p : X | ((s,none) : σ × Option ι) = v}
    exact MeasurableSet.const _
  | cons a as ih =>
    obtain ⟨hb,hs,he⟩ := ha a (by simp)
    have ht (b : RegionalStage ι Ω σ) (h : b ∈ as) := ha b (by simp [h])
    let h (p : X) := slottedTrace (ω p) slots
    let seed (p : X) := a.seed (ξ p)
    let len (p : X) := (replayUntilStop a.test (seed p) (h p)).length
    have hlen (i : ℕ) : MeasurableSet {p : X | len p = i} := by
      have E : {p : X | len p = i} = {p : X | selectsPrefix a.test (seed p) (h p) i} := by
        ext p
        obtain ⟨j,hj,hrep⟩ := replay_selected_prefix a.test (seed p) (h p)
        have H : len p = j := by
          change (replayUntilStop a.test (seed p) (h p)).length = j
          rw [hrep,List.length_take,min_eq_left hj.1]
        change len p = i ↔ selectsPrefix a.test (seed p) (h p) i
        rw [H]
        exact ⟨fun h => h ▸ hj, fun hi => selected_prefix_unique a.test _ _ _ _ hj hi⟩
      rw [E]
      exact selectsPrefix_trace_measurable a.test hb seed ω hs hω slots i
    have hrep (p : X) : replayUntilStop a.test (seed p) (h p) = (h p).take (len p) := by
      obtain ⟨j,hj,H⟩ := replay_selected_prefix a.test (seed p) (h p)
      have E : len p = j := by
        change (replayUntilStop a.test (seed p) (h p)).length = j
        rw [H,List.length_take,min_eq_left hj.1]
      rwa [E]
    let nextAt (n : ℕ) (p : X) := a.test.next (seed p) ((h p).take n)
    let voteAt (n : ℕ) (p : X) := a.test.accept (seed p) ((h p).take n)
    let restAt (n : ℕ) (b : Bool) (p : X) :=
      regionalScan as (ξ p) (a.update s b) ((h p).drop n)
    let result (n : ℕ) (p : X) : σ × Option ι :=
      match nextAt n p with
      | some j => (s,some j)
      | none => restAt n (voteAt n p) p
    have hn (n : ℕ) (q : Option ι) : MeasurableSet {p | nextAt n p = q} := by
      simpa only [nextAt,h,slottedTrace_take] using (hb X seed ω hs hω (slots.take n)).1 q
    have hv (n : ℕ) (b : Bool) : MeasurableSet {p | voteAt n p = b} := by
      have H : MeasurableSet {p | voteAt n p = true} := by
        simpa only [voteAt,h,slottedTrace_take] using (hb X seed ω hs hω (slots.take n)).2
      cases b
      · have E : {p | voteAt n p = false} = {p | voteAt n p = true}ᶜ := by
          ext p
          cases h' : voteAt n p <;> simp [h']
        rw [E]
        exact H.compl
      · exact H
    have hr (n : ℕ) (z : σ × Option ι) : MeasurableSet {p | result n p = z} := by
      refine fibre_measurable_bind (nextAt n) (fun q p => match q with
        | some j => (s,some j)
        | none => restAt n (voteAt n p) p) (hn n) ?_ z
      intro q z'
      cases q with
      | some j =>
        change MeasurableSet {p : X | ((s,some j) : σ × Option ι) = z'}
        exact MeasurableSet.const _
      | none =>
        apply fibre_measurable_bind (voteAt n) (restAt n) (hv n) ?_ z'
        intro b z''
        simpa only [restAt,h,slottedTrace_drop] using ih ht (a.update s b) (slots.drop n) z''
    have hp : MeasurableSet {p | result (len p) p = v} :=
      fibre_measurable_bind len result hlen hr v
    have hskip : MeasurableSet {p | regionalScan as (ξ p) s (h p) = v} := ih ht s slots v
    have E : {p | regionalScan (a::as) (ξ p) s (h p) = v} =
        ({p | a.enabled (ξ p) s = true} ∩ {p | result (len p) p = v}) ∪
        ({p | a.enabled (ξ p) s = true}ᶜ ∩ {p | regionalScan as (ξ p) s (h p) = v}) := by
      ext p
      cases HE : a.enabled (ξ p) s
      · simp [regionalScan, HE]
      · simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
          HE,true_and,not_true_eq_false,false_and,or_false,regionalScan,if_true]
        change (match a.test.next (seed p) (replayUntilStop a.test (seed p) (h p)) with
          | some j => (s,some j)
          | none => regionalScan as (ξ p)
              (a.update s (a.test.accept (seed p) (replayUntilStop a.test (seed p) (h p))))
              ((h p).drop (replayUntilStop a.test (seed p) (h p)).length)) = v ↔ _
        change ((match a.test.next (seed p) (replayUntilStop a.test (seed p) (h p)) with
          | some j => (s,some j)
          | none => regionalScan as (ξ p)
              (a.update s (a.test.accept (seed p) (replayUntilStop a.test (seed p) (h p))))
              ((h p).drop (len p))) = v) ↔ _
        rw [hrep p]
    rw [E]
    exact ((he s).inter hp).union ((he s).compl.inter hskip)


theorem regionalTester_hasBorelTrace {ι Ω σ : Type} [Countable ι] [Countable σ]
    [MeasurableSpace Ω] (as : List (RegionalStage ι Ω σ)) (μ : Measure Ω)
    (start : Ω → σ) (final : σ → Bool)
    (hstart : ∀ s, MeasurableSet {ξ | start ξ = s})
    (ha : ∀ a ∈ as, a.test.HasBorelTrace ∧ Measurable a.seed ∧
       ∀ s, MeasurableSet {ξ | a.enabled ξ s = true}) :
    (regionalTester as μ start final).HasBorelTrace := by
  intro X _ ξ ω hξ hω slots
  let f (p : X) := regionalScan as (ξ p) (start (ξ p)) (slottedTrace (ω p) slots)
  have hf (v : σ × Option ι) : MeasurableSet {p | f p = v} := by
    refine fibre_measurable_bind (start ∘ ξ)
      (fun s p => regionalScan as (ξ p) s (slottedTrace (ω p) slots))
      (fun s => hξ (hstart s)) (fun s v => ?_) v
    exact regionalScan_fibre as ξ ω hω (fun a h => by
      obtain ⟨hb,hs,he⟩ := ha a h
      exact ⟨hb,hs.comp hξ,fun s => hξ (he s)⟩) s slots v
  constructor
  · intro q
    exact fibre_measurable_comp f Prod.snd hf q
  · exact fibre_measurable_comp f (fun r => final r.1) hf true

theorem Tester.stopMeasurable_of_borelTrace {ι : Type} [DecidableEq ι] [Countable ι]
    (R : Tester ι) (hR : R.HasBorelTrace) :
    Measurable (fun p : R.Ξ × Tape ι => (R.stopTime p.1 p.2 : ℝ≥0∞)) := by
  apply measurable_stopTime_of_fixed_paths R
  intro qs q
  simpa only [fixedHistory_slots,slottedTrace] using
    (hR (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q


theorem Tester.acceptMeasurable_of_borelTrace {ι : Type} [DecidableEq ι] [Countable ι]
    (R : Tester ι) (hR : R.HasBorelTrace) :
    MeasurableSet {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} := by
  have H (qs : List (Option ι)) :=
    hR (R.Ξ × Tape ι) Prod.fst Prod.snd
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

 
noncomputable def regionalAbstract {ι Ω σ : Type} [DecidableEq ι] :
    List (RegionalStage ι Ω σ) → Ω → σ → Tape ι → List (ι × ℝ) × σ
  | [], _, s, _ => ([],s)
  | a::as, ξ, s, ω =>
    if a.enabled ξ s then
      let x := a.seed ξ
      let h := a.test.hist x ω (firstStopIndex a.test x ω)
      let r := regionalAbstract as ξ (a.update s (a.test.accept x h))
                     (afterVector (consumedVector h) ω)
      (h ++ r.1,r.2)
    else regionalAbstract as ξ s ω

theorem regionalAbstract_scan_final {ι Ω σ : Type} [DecidableEq ι]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (ξ : Ω) (s : σ) (ω : Tape ι) :
    let r := regionalAbstract as ξ s ω
    regionalScan as ξ s r.1 = (r.2,none) := by
  induction as generalizing s ω with
  | nil => rfl
  | cons a as ih =>
    have htail (b : RegionalStage ι Ω σ) (h : b ∈ as) := hf b (by simp [h])
    cases he : a.enabled ξ s
    · simpa only [regionalAbstract,he,if_false,Bool.false_eq_true,regionalScan_skip a as ξ s _ he]
        using ih htail s ω
    · let x := a.seed ξ
      have hfin := hf a (by simp) x ω
      let h := a.test.hist x ω (firstStopIndex a.test x ω)
      let s' := a.update s (a.test.accept x h)
      let ω' := afterVector (consumedVector h) ω
      let rr := regionalAbstract as ξ s' ω'
      have ht : a.test.next x h = none := firstStopIndex_terminal a.test x ω hfin
      have hr : replayUntilStop a.test x h = h :=
        hist_replay_before_firstStop a.test x ω hfin _ le_rfl
      simp only [regionalAbstract,he,if_true]
      change regionalScan (a::as) ξ s (h ++ rr.1) = (rr.2,none)
      rw [regionalScan_complete a as ξ s h _ he hr ht]
      exact ih htail s' ω'

theorem regionalAbstract_traceMatches {ι Ω σ : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (μ : Measure Ω) (start : Ω → σ) (final : σ → Bool)
    (ξ : Ω) (ω : Tape ι) :
    TraceMatches (regionalTester as μ start final) ξ ω
      (regionalAbstract as ξ (start ξ) ω).1 := by
  induction as generalizing start ω with
  | nil => intro n hn; simp [regionalAbstract] at hn
  | cons a as ih =>
    let s := start ξ
    have htail (b : RegionalStage ι Ω σ) (h : b ∈ as) := hf b (by simp [h])
    cases he : a.enabled ξ s
    · intro n hn
      simp only [regionalAbstract,show a.enabled ξ (start ξ) = false from he,
        Bool.false_eq_true,if_false] at hn ⊢
      obtain ⟨hl,ho⟩ := ih htail start ω n hn
      refine ⟨?_,ho⟩
      change (regionalScan (a::as) ξ s ((regionalAbstract as ξ s ω).1.take n)).2 = _
      rw [regionalScan_skip a as ξ s _ he]
      exact hl
    · let x := a.seed ξ
      have hfin := hf a (by simp) x ω
      let n₀ := firstStopIndex a.test x ω
      let h := a.test.hist x ω n₀
      let s' := a.update s (a.test.accept x h)
      let ω' := afterVector (consumedVector h) ω
      let rest := (regionalAbstract as ξ s' ω').1
      have ht : a.test.next x h = none := firstStopIndex_terminal a.test x ω hfin
      have hr : replayUntilStop a.test x h = h :=
        hist_replay_before_firstStop a.test x ω hfin _ le_rfl
      simp only [regionalAbstract,show a.enabled ξ (start ξ) = true from he,if_true]
      change TraceMatches (regionalTester (a::as) μ start final) ξ ω (h++rest)
      intro i hi
      by_cases hlt : i < h.length
      · have hp := traceMatches_hist a.test x ω n₀ i hlt
        change a.test.next x (h.take i) = some h[i].1 ∧
          h[i].2 = ω h[i].1 (streamCount h[i].1 (h.take i)) at hp
        rw [List.take_append_of_le_length hlt.le,List.getElem_append_left hlt]
        refine ⟨?_,hp.2⟩
        change (regionalScan (a::as) ξ s (h.take i)).2 = some h[i].1
        have hrep : replayUntilStop a.test x (h.take i) = h.take i := by
          rw [hist_take_eq_hist a.test x ω n₀ i hlt.le]
          apply hist_replay_before_firstStop a.test x ω hfin
          have HH : h.length = n₀ := hist_length_before_firstStop a.test x ω hfin _ le_rfl
          omega
        rw [regionalScan_active a as ξ s _ he hrep _ hp.1]
      · have hge : h.length ≤ i := le_of_not_gt hlt
        have hshort : i-h.length < rest.length := by simp only [List.length_append] at hi; omega
        obtain ⟨hrnext,hrobs⟩ := ih htail (fun _ => s') ω' (i-h.length) hshort
        change (regionalScan as ξ s' (rest.take (i-h.length))).2 = some rest[i-h.length].1 at hrnext
        change rest[i-h.length].2 = ω' rest[i-h.length].1
          (streamCount rest[i-h.length].1 (rest.take (i-h.length))) at hrobs
        rw [List.getElem_append_right hge,List.take_append,List.take_of_length_le hge]
        constructor
        · change (regionalScan (a::as) ξ s (h ++ rest.take (i-h.length))).2 = _
          rw [regionalScan_complete a as ξ s h _ he hr ht]
          exact hrnext
        · rw [hrobs]
          change ω _ (_+_) = ω _ _
          simp [ω',afterVector,consumedVector,streamCount,List.countP_append]

theorem regionalTester_physical {ι Ω σ : Type} [DecidableEq ι] [MeasurableSpace Ω]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (μ : Measure Ω) (start : Ω → σ) (final : σ → Bool) (ξ : Ω) (ω : Tape ι) :
    let R := regionalTester as μ start final
    let r := regionalAbstract as ξ (start ξ) ω
    R.hist ξ ω r.1.length = r.1 ∧
    R.stopTime ξ ω = (r.1.length : ℕ∞) ∧
    (R.Accepts ξ ω ↔ final r.2 = true) := by
  intro R r
  have hh := regionalAbstract_traceMatches as hf μ start final ξ ω
  have hhist (n : ℕ) (hn : n ≤ r.1.length) : R.hist ξ ω n = r.1.take n :=
    hist_eq_take_of_traceMatches R ξ ω r.1 hh n hn
  have hfin : R.hist ξ ω r.1.length = r.1 := by
    rw [hhist r.1.length le_rfl,List.take_length]
  have hscan : regionalScan as ξ (start ξ) r.1 = (r.2,none) :=
    regionalAbstract_scan_final as hf ξ (start ξ) ω
  have ht : R.next ξ (R.hist ξ ω r.1.length) = none := by
    rw [hfin]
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
  refine ⟨hfin,hstop,?_⟩
  have hacc : R.accept ξ (R.hist ξ ω r.1.length) = final r.2 := by
    rw [hfin]
    change final (regionalScan as ξ (start ξ) r.1).1 = _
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
    rwa [he,hacc] at ha
  · intro h
    exact ⟨_,ht,hacc.trans h⟩

end MetricMinTest

end


section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

 
noncomputable def regionalOutcome {ι Ω σ : Type} [DecidableEq ι] :
    List (RegionalStage ι Ω σ) → Ω → σ → Tape ι → ℕ × σ
  | [], _, s, _ => (0,s)
  | a::as, ξ, s, ω =>
    if a.enabled ξ s then
      let x := a.seed ξ
      let o := roundOutput a.test x ω
      let r := regionalOutcome as ξ (a.update s o.2) (roundUnread a.test x ω)
      (o.1 + r.1,r.2)
    else regionalOutcome as ξ s ω

theorem regionalOutcome_eq_abstract {ι Ω σ : Type} [DecidableEq ι]
    (as : List (RegionalStage ι Ω σ))
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (ξ : Ω) (s : σ) (ω : Tape ι) :
    regionalOutcome as ξ s ω =
      ((regionalAbstract as ξ s ω).1.length,(regionalAbstract as ξ s ω).2) := by
  induction as generalizing s ω with
  | nil => rfl
  | cons a as ih =>
    have H (b : RegionalStage ι Ω σ) (hb : b ∈ as) := hf b (by simp [hb])
    cases he : a.enabled ξ s
    · simpa only [regionalOutcome,regionalAbstract,he,Bool.false_eq_true,if_false] using ih H s ω
    · simp only [regionalOutcome,regionalAbstract,he,if_true]
      rw [ih H]
      simp only [roundOutput,roundUnread,List.length_append,Prod.mk.injEq,and_true]
      rw [hist_length_before_firstStop a.test (a.seed ξ) ω (hf a (by simp) _ _) _ le_rfl]

theorem regionalOutcome_iid_measurable {ι Ω σ X : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ] [MeasurableSpace X]
    (as : List (RegionalStage ι Ω σ)) (ξ : X → Ω) (ω : X → Tape ι)
    (hω : Measurable ω)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace ∧ Measurable (a.seed ∘ ξ) ∧
       ∀ s, MeasurableSet {p | a.enabled (ξ p) s = true})
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    (s : σ) : Measurable (fun p => regionalOutcome as (ξ p) s (ω p)) := by
  classical
  induction as generalizing ω s with
  | nil => exact measurable_const
  | cons a as ih =>
    obtain ⟨hb,hs,he⟩ := ha a (by simp)
    have hfin := hf a (by simp)
    have ha' (b : RegionalStage ι Ω σ) (hb' : b ∈ as) := ha b (by simp [hb'])
    have hf' (b : RegionalStage ι Ω σ) (hb' : b ∈ as) := hf b (by simp [hb'])
    let u (p : X) := roundOutput a.test (a.seed (ξ p)) (ω p)
    let w (p : X) := roundUnread a.test (a.seed (ξ p)) (ω p)
    have Hu : Measurable u := (roundOutput_measurable a.test hb hfin).comp (hs.prodMk hω)
    have Hw : Measurable w := (roundUnread_measurable a.test hb hfin).comp (hs.prodMk hω)
    let run (b : Bool) (p : X) := regionalOutcome as (ξ p) (a.update s b) (w p)
    have hr (b : Bool) : Measurable (run b) := ih w Hw ha' hf' _
    have hh : Measurable (fun p => run (u p).2 p) := by
      have E : (fun p => run (u p).2 p) = ({p | (u p).2 = true} : Set X).piecewise (run true) (run false) := by
        funext p
        cases h : (u p).2 <;> simp [h,Set.piecewise]
      rw [E]
      exact (hr true).piecewise ((Hu.snd) (measurableSet_singleton true)) (hr false)
    have Hactive : Measurable (fun p => ((u p).1 + (run (u p).2 p).1,(run (u p).2 p).2)) :=
      (Hu.fst.add hh.fst).prodMk hh.snd
    show Measurable (fun p => if a.enabled (ξ p) s then
         ((u p).1 + (run (u p).2 p).1,(run (u p).2 p).2) else regionalOutcome as (ξ p) s (ω p))
    exact Hactive.piecewise (he s) (ih ω hω ha' hf' s)



theorem regional_enabled_lintegral {ι Ω σ : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ]
    (a : RegionalStage ι Ω σ) (as : List (RegionalStage ι Ω σ)) (ξ : Ω) (s : σ)
    (he : a.enabled ξ s = true)
    (ha : ∀ b ∈ a::as, b.test.HasBorelTrace)
    (hf : ∀ b ∈ a::as, ∀ x ω, b.test.stopTime x ω ≠ ⊤)
    (P : Instance ι) (G : ℕ × σ → ℝ≥0∞) (hG : Measurable G) :
    let mu := streamLaw P
    let x := a.seed ξ
    (∫⁻ ω, G (regionalOutcome (a::as) ξ s ω) ∂mu) =
      ∫⁻ o, (∫⁻ ω, (let r := regionalOutcome as ξ (a.update s o.2) ω
                   G (o.1+r.1,r.2)) ∂mu)
        ∂(mu.map (roundOutput a.test x)) := by
  classical
  intro mu x
  let F (p : (ℕ × Bool) × Tape ι) :=
    let r := regionalOutcome as ξ (a.update s p.1.2) p.2
    G (p.1.1 + r.1,r.2)
  have htail (b : RegionalStage ι Ω σ) (hb : b ∈ as) :
      b.test.HasBorelTrace ∧ Measurable (b.seed ∘ (fun _ : Tape ι => ξ)) ∧
        ∀ s', MeasurableSet {p : Tape ι | b.enabled ξ s' = true} :=
    ⟨ha b (by simp [hb]), measurable_const,fun _ => MeasurableSet.const _⟩
  have htF (o : ℕ × Bool) : Measurable (fun ω : Tape ι => F (o,ω)) := by
    have H := regionalOutcome_iid_measurable as (fun _ : Tape ι => ξ) id measurable_id
      htail (fun b hb => hf b (by simp [hb])) (a.update s o.2)
    exact hG.comp (((measurable_const (a := o.1)).add H.fst).prodMk H.snd)
  have hF : Measurable F := by
    intro S hS
    have H : F ⁻¹' S = ⋃ o : ℕ × Bool, {o} ×ˢ ((fun ω : Tape ι => F (o,ω)) ⁻¹' S) := by
      ext p
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff]
      exact ⟨fun hp => ⟨p.1,rfl,hp⟩,fun ⟨o,h,ho⟩ => by subst o; exact ho⟩
    rw [H]
    exact MeasurableSet.iUnion (fun o => (measurableSet_singleton o).prod (htF o hS))
  have hb := ha a (by simp)
  have ht := hf a (by simp)
  have hpair : Measurable (fun ω : Tape ι => (roundOutput a.test x ω,roundUnread a.test x ω)) :=
    ((roundOutput_measurable a.test hb ht).comp (measurable_const.prodMk measurable_id)).prodMk
      ((roundUnread_measurable a.test hb ht).comp (measurable_const.prodMk measurable_id))
  calc
    _ = ∫⁻ ω, F (roundOutput a.test x ω,roundUnread a.test x ω) ∂mu := by
      simp only [regionalOutcome,he,if_true,F,x]
    _ = ∫⁻ p, F p ∂(mu.map (fun ω => (roundOutput a.test x ω,roundUnread a.test x ω))) :=
      (lintegral_map hF hpair).symm
    _ = ∫⁻ p, F p ∂((mu.map (roundOutput a.test x)).prod mu) := by
      rw [round_fixedSeed_law a.test hb ht P x]
    _ = _ := lintegral_prod _ hF.aemeasurable

end MetricMinTest

end


section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



structure IndependentStage (ι σ : Type) where
  test : Tester ι
  enabled : σ → Bool
  update : σ → Bool → σ

def independentSeed {ι σ : Type} : List (IndependentStage ι σ) → Type
  | [] => Unit
  | a::as => a.test.Ξ × independentSeed as

instance independentSeed.measurableSpace {ι σ : Type} :
    (as : List (IndependentStage ι σ)) → MeasurableSpace (independentSeed as)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | a::as => @Prod.instMeasurableSpace a.test.Ξ (independentSeed as)
        a.test.mΞ (independentSeed.measurableSpace as)

noncomputable def independentSeedLaw {ι σ : Type} :
    (as : List (IndependentStage ι σ)) → Measure (independentSeed as)
  | [] => Measure.dirac ()
  | a::as => a.test.μξ.prod (independentSeedLaw as)

theorem independentSeedLaw_probability {ι σ : Type} (as : List (IndependentStage ι σ))
    (h : ∀ a ∈ as, IsProbabilityMeasure a.test.μξ) :
    IsProbabilityMeasure (independentSeedLaw as) := by
  induction as with
  | nil => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | cons a as ih =>
    letI := h a (by simp)
    letI := ih (fun b hb => h b (by simp [hb]))
    exact inferInstanceAs (IsProbabilityMeasure (a.test.μξ.prod (independentSeedLaw as)))

def RegionalStage.reseed {ι Ω X σ : Type} (a : RegionalStage ι Ω σ) (f : X → Ω) :
    RegionalStage ι X σ :=
  ⟨a.test,a.seed ∘ f,fun x s => a.enabled (f x) s,a.update⟩

noncomputable def independentProgram {ι σ : Type} :
    (as : List (IndependentStage ι σ)) → List (RegionalStage ι (independentSeed as) σ)
  | [] => []
  | a::as => ⟨a.test,Prod.fst,fun _ => a.enabled,a.update⟩ ::
      (independentProgram as).map (fun b => b.reseed Prod.snd)

theorem regionalOutcome_reseed {ι Ω X σ : Type} [DecidableEq ι]
    (as : List (RegionalStage ι Ω σ)) (f : X → Ω)
    (x : X) (s : σ) (ω : Tape ι) :
    regionalOutcome (as.map fun a => a.reseed f) x s ω =
      regionalOutcome as (f x) s ω := by
  induction as generalizing s ω with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,regionalOutcome,RegionalStage.reseed,Function.comp_apply]
    simp only [RegionalStage.reseed] at ih
    split <;> rw [ih]

theorem independentProgram_properties {ι σ : Type} [DecidableEq ι] (as : List (IndependentStage ι σ))
    (ha : ∀ a ∈ as, a.test.HasBorelTrace)
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤)
    :
    (∀ a ∈ independentProgram as, a.test.HasBorelTrace ∧ Measurable a.seed ∧
       ∀ s, MeasurableSet {ξ | a.enabled ξ s = true}) ∧
    (∀ a ∈ independentProgram as, ∀ x ω, a.test.stopTime x ω ≠ ⊤) := by
  induction as with
  | nil => simp [independentProgram]
  | cons a as ih =>
    obtain ⟨H,F⟩ := ih (fun b hb => ha b (by simp [hb])) (fun b hb => hf b (by simp [hb]))
    constructor
    · intro b hb
      simp only [independentProgram,List.mem_cons,List.mem_map] at hb
      rcases hb with rfl | ⟨b,hb,rfl⟩
      · refine ⟨ha a (by simp),measurable_fst,fun s => ?_⟩
        change MeasurableSet {ξ : independentSeed (a::as) | a.enabled s = true}
        exact MeasurableSet.const _
      · obtain ⟨hB,hS,hE⟩ := H b hb
        exact ⟨hB,hS.comp measurable_snd,fun s => measurable_snd (hE s)⟩
    · intro b hb
      simp only [independentProgram,List.mem_cons,List.mem_map] at hb
      rcases hb with rfl | ⟨b,hb,rfl⟩
      · exact hf a (by simp)
      · exact F b hb

noncomputable abbrev independentTester {ι σ : Type} (as : List (IndependentStage ι σ))
    (s : σ) (final : σ → Bool) : Tester ι :=
  regionalTester (independentProgram as) (independentSeedLaw as) (fun _ => s) final

theorem independentTester_hasBorelTrace {ι σ : Type} [DecidableEq ι] [Countable ι] [Countable σ]
    (as : List (IndependentStage ι σ)) (s : σ) (final : σ → Bool)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace)
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤) :
    (independentTester as s final).HasBorelTrace :=
  regionalTester_hasBorelTrace _ _ _ _ (fun _ => MeasurableSet.const _)
    (independentProgram_properties as ha hf).1

theorem independentProgram_outcome_measurable {ι σ : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ]
    (as : List (IndependentStage ι σ)) (s : σ)
    (ha : ∀ a ∈ as, a.test.HasBorelTrace)
    (hf : ∀ a ∈ as, ∀ x ω, a.test.stopTime x ω ≠ ⊤) :
    Measurable (fun p : independentSeed as × Tape ι =>
      regionalOutcome (independentProgram as) p.1 s p.2) := by
  obtain ⟨H,F⟩ := independentProgram_properties as ha hf
  exact regionalOutcome_iid_measurable _ Prod.fst Prod.snd measurable_snd
    (fun a h => by
      obtain ⟨hB,hS,hE⟩ := H a h
      exact ⟨hB,hS.comp measurable_fst,fun q => measurable_fst (hE q)⟩)
    F s

end MetricMinTest

end


section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem independentOutcome_cons {ι σ : Type} [DecidableEq ι]
    (a : IndependentStage ι σ) (as : List (IndependentStage ι σ))
    (p : independentSeed (a::as)) (s : σ) (ω : Tape ι) :
    regionalOutcome (independentProgram (a::as)) p s ω =
      if a.enabled s then
        let o := roundOutput a.test p.1 ω
        let r := regionalOutcome (independentProgram as) p.2
                  (a.update s o.2) (roundUnread a.test p.1 ω)
        (o.1 + r.1,r.2)
      else regionalOutcome (independentProgram as) p.2 s ω := by
  simp only [independentProgram,regionalOutcome]
  have E (q : σ) (v : Tape ι) := regionalOutcome_reseed (independentProgram as)
    (fun z : independentSeed (a::as) => z.2) p q v
  split
  · rw [E]
  · exact E s ω

noncomputable def independentValue {ι σ : Type} [DecidableEq ι]
    (as : List (IndependentStage ι σ)) (P : Instance ι) (s : σ) (G : ℕ × σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : independentSeed as × Tape ι, G (regionalOutcome (independentProgram as) p.1 s p.2)
    ∂((independentSeedLaw as).prod (streamLaw P))



theorem independentValue_cons {ι σ : Type} [DecidableEq ι] [Fintype ι]
    [MeasurableSpace σ] [DiscreteMeasurableSpace σ] [Countable σ]
    (a : IndependentStage ι σ) (as : List (IndependentStage ι σ))
    (P : Instance ι) (s : σ) (G : ℕ × σ → ℝ≥0∞) (hG : Measurable G)
    (ha : ∀ b ∈ a::as, b.test.HasBorelTrace)
    (hf : ∀ b ∈ a::as, ∀ x ω, b.test.stopTime x ω ≠ ⊤)
    (hm : ∀ b ∈ a::as, IsProbabilityMeasure b.test.μξ) :
    independentValue (a::as) P s G =
      if a.enabled s then
        ∫⁻ z : a.test.Ξ × Tape ι, (let o := roundOutput a.test z.1 z.2
          independentValue as P (a.update s o.2) (fun r => G (o.1+r.1,r.2)))
            ∂(a.test.μξ.prod (streamLaw P))
      else independentValue as P s G := by
  classical
  let R := independentSeed as
  let μ := streamLaw P
  let ν := independentSeedLaw as
  haveI : IsProbabilityMeasure a.test.μξ := hm a (by simp)
  haveI : IsProbabilityMeasure ν := independentSeedLaw_probability as (fun b hb => hm b (by simp [hb]))
  let A (p : (a.test.Ξ × R) × Tape ι) :=
    G (regionalOutcome (independentProgram (a::as)) p.1 s p.2)
  have hA : Measurable A := hG.comp (independentProgram_outcome_measurable (a::as) s ha hf)
  change (∫⁻ p, A p ∂((a.test.μξ.prod ν).prod μ)) = _
  rw [lintegral_prod _ hA.aemeasurable]
  have hAA : Measurable (fun p : a.test.Ξ × R => ∫⁻ w, A (p,w) ∂μ) :=
    hA.lintegral_prod_right'
  rw [lintegral_prod _ hAA.aemeasurable]
  by_cases he : a.enabled s = true
  · simp only [he,if_true]
    let B (o : ℕ × Bool) (p : R × Tape ι) :=
      let r := regionalOutcome (independentProgram as) p.1 (a.update s o.2) p.2
      G (o.1+r.1,r.2)
    have hB (o : ℕ × Bool) : Measurable (B o) := by
      have H := independentProgram_outcome_measurable as (a.update s o.2)
        (fun b hb => ha b (by simp [hb])) (fun b hb => hf b (by simp [hb]))
      exact hG.comp (((measurable_const (a := o.1)).add H.fst).prodMk H.snd)
    have I (x : a.test.Ξ) (q : R) :
        (∫⁻ w, A ((x,q),w) ∂μ) =
          ∫⁻ w0, ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ ∂μ := by
      let S : List (RegionalStage ι (independentSeed (a::as)) σ) :=
        (independentProgram as).map (fun b => b.reseed Prod.snd)
      let head : RegionalStage ι (independentSeed (a::as)) σ :=
        ⟨a.test,Prod.fst,fun _ => a.enabled,a.update⟩
      have hprop := independentProgram_properties (a::as) ha hf
      have J := regional_enabled_lintegral head S (x,q) s he
        (fun b hb => (hprop.1 b (by simpa only [independentProgram] using hb)).1)
        (fun b hb => hprop.2 b (by simpa only [independentProgram] using hb)) P G hG
      have K (o : ℕ × Bool) (w : Tape ι) :
          G (o.1+(regionalOutcome S (x,q) (head.update s o.2) w).1,
            (regionalOutcome S (x,q) (head.update s o.2) w).2) = B o (q,w) := by
        have E := regionalOutcome_reseed (independentProgram as)
          (fun z : independentSeed (a::as) => z.2) (x,q) (a.update s o.2) w
        change G (o.1 + (regionalOutcome S (x,q) (a.update s o.2) w).1,
          (regionalOutcome S (x,q) (a.update s o.2) w).2) = _
        rw [show regionalOutcome S (x,q) (a.update s o.2) w =
          regionalOutcome (independentProgram as) q (a.update s o.2) w from E]
      have JJ : (∫⁻ w, A ((x,q),w) ∂μ) =
          ∫⁻ o, ∫⁻ w, G (o.1+(regionalOutcome S (x,q) (head.update s o.2) w).1,
            (regionalOutcome S (x,q) (head.update s o.2) w).2) ∂μ
            ∂(μ.map (roundOutput a.test x)) := J
      rw [JJ]
      simp_rw [K]
      have hO : Measurable (roundOutput a.test x) :=
        (roundOutput_measurable a.test (ha a (by simp)) (hf a (by simp))).comp
          (measurable_const.prodMk measurable_id)
      apply lintegral_map _ hO
      exact measurable_of_countable _
    calc
      _ = ∫⁻ x, ∫⁻ q, ∫⁻ w0, ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ ∂μ ∂ν ∂a.test.μξ :=
        lintegral_congr (fun x => lintegral_congr (I x))
      _ = _ := ?_
    have K (x : a.test.Ξ) :
        (∫⁻ q, ∫⁻ w0, ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ ∂μ ∂ν) =
         ∫⁻ w0, ∫⁻ p, B (roundOutput a.test x w0) p ∂(ν.prod μ) ∂μ := by
      have hF : Measurable (fun p : (ℕ × Bool) × (R × Tape ι) => B p.1 p.2) := by
        intro S hS
        have E : (fun p : (ℕ × Bool) × (R × Tape ι) => B p.1 p.2) ⁻¹' S =
            ⋃ o : ℕ × Bool, {o} ×ˢ ((B o) ⁻¹' S) := by
          ext p
          simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff]
          exact ⟨fun hp => ⟨p.1,rfl,hp⟩,fun ⟨o,h,ho⟩ => by subst o; exact ho⟩
        rw [E]
        exact MeasurableSet.iUnion (fun o => (measurableSet_singleton o).prod (hB o hS))
      have hO : Measurable (roundOutput a.test x) :=
        (roundOutput_measurable a.test (ha a (by simp)) (hf a (by simp))).comp
          (measurable_const.prodMk measurable_id)
      have HS : Measurable (fun p : (R × Tape ι) × Tape ι =>
          B (roundOutput a.test x p.1.2) (p.1.1,p.2)) :=
        hF.comp ((hO.comp measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd))
      have hsm := HS.lintegral_prod_right' (ν := μ)
      have SW := lintegral_lintegral_swap (μ := ν) (ν := μ)
        (f := fun q w0 => ∫⁻ w, B (roundOutput a.test x w0) (q,w) ∂μ) hsm.aemeasurable
      refine SW.trans ?_
      apply lintegral_congr
      intro w0
      exact (lintegral_prod _ (hB (roundOutput a.test x w0)).aemeasurable).symm
    calc
      _ = ∫⁻ x, ∫⁻ w0, ∫⁻ p, B (roundOutput a.test x w0) p ∂(ν.prod μ) ∂μ ∂a.test.μξ :=
        lintegral_congr K
      _ = _ := ?_
    have H (z : a.test.Ξ × Tape ι) :
        (∫⁻ p, B (roundOutput a.test z.1 z.2) p ∂(ν.prod μ)) =
          independentValue as P (a.update s (roundOutput a.test z.1 z.2).2)
            (fun r => G ((roundOutput a.test z.1 z.2).1 + r.1,r.2)) := rfl
    symm
    apply lintegral_prod
    exact ((measurable_of_countable (fun o : ℕ × Bool =>
       independentValue as P (a.update s o.2) (fun r => G (o.1+r.1,r.2)))).comp
      (roundOutput_measurable a.test (ha a (by simp)) (hf a (by simp)))).aemeasurable
  · simp only [he,if_false]
    have I (x : a.test.Ξ) (q : R) (w : Tape ι) :
        A ((x,q),w) = G (regionalOutcome (independentProgram as) q s w) := by
      have E := independentOutcome_cons a as (x,q) s w
      exact congrArg G (E.trans (if_neg he))
    calc
      _ = ∫⁻ _ : a.test.Ξ, ∫⁻ q, ∫⁻ w, G (regionalOutcome (independentProgram as) q s w) ∂μ ∂ν ∂a.test.μξ :=
        lintegral_congr (fun x => lintegral_congr (fun q => lintegral_congr (I x q)))
      _ = _ := ?_
    rw [lintegral_const]
    simp only [measure_univ,mul_one]
    symm
    exact lintegral_prod _ (hG.comp (independentProgram_outcome_measurable as s
      (fun b hb => ha b (by simp [hb])) (fun b hb => hf b (by simp [hb])))).aemeasurable

end MetricMinTest

end


section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

def seriesProgram {ι : Type} (keep : Bool) (ts : List (Tester ι)) : List (IndependentStage ι Bool) :=
  ts.map fun T => ⟨T, fun s => decide (s = keep), fun _ b => b⟩

noncomputable abbrev seriesTester {ι : Type} (keep : Bool) (ts : List (Tester ι)) : Tester ι :=
  independentTester (seriesProgram keep ts) keep id

def TraceReady {ι : Type} [DecidableEq ι] (T : Tester ι) : Prop :=
  T.HasBorelTrace ∧ (∀ x w, T.stopTime x w ≠ ⊤) ∧ IsProbabilityMeasure T.μξ

theorem seriesStage_ready {ι : Type} [DecidableEq ι] (keep : Bool) (ts : List (Tester ι))
    (h : ∀ T ∈ ts, TraceReady T) :
    ∀ a ∈ seriesProgram keep ts, TraceReady a.test := by
  intro a ha
  obtain ⟨T,hT,rfl⟩ := List.mem_map.1 ha
  exact h T hT

theorem seriesTester_ready {ι : Type} [Fintype ι] [DecidableEq ι] (keep : Bool) (ts : List (Tester ι))
    (h : ∀ T ∈ ts, TraceReady T) :
    TraceReady (seriesTester keep ts) := by
  let as := seriesProgram keep ts
  have H := seriesStage_ready keep ts h
  have hf : ∀ a ∈ as, ∀ x w, a.test.stopTime x w ≠ ⊤ := fun a ha => (H a ha).2.1
  have hb : ∀ a ∈ as, a.test.HasBorelTrace := fun a ha => (H a ha).1
  refine ⟨independentTester_hasBorelTrace _ _ _ hb hf,?_,?_⟩
  · intro ξ ω
    have H := (regionalTester_physical (independentProgram as)
        (independentProgram_properties as hb hf).2 (independentSeedLaw as)
        (fun _ => keep) id ξ ω).2.1
    change (seriesTester keep ts).stopTime ξ ω = _ at H
    rw [H]
    exact ENat.coe_ne_top _
  · exact independentSeedLaw_probability _ (fun a ha => (H a ha).2.2)

noncomputable def seriesValue {ι : Type} [DecidableEq ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (s : Bool)
    (G : ℕ × Bool → ℝ≥0∞) :=
  independentValue (seriesProgram keep ts) P s G

noncomputable def seriesMass {ι : Type} [DecidableEq ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (s b : Bool) :=
  seriesValue keep ts P s (fun r => if r.2 = b then 1 else 0)

noncomputable def seriesCost {ι : Type} [DecidableEq ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (s : Bool) :=
  seriesValue keep ts P s (fun r => (r.1 : ℝ≥0∞))

noncomputable def voteMass {ι : Type} [DecidableEq ι] (P : Instance ι) (T : Tester ι) (b : Bool) :=
  (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = b}

noncomputable def stageCost {ι : Type} [DecidableEq ι] (P : Instance ι) (T : Tester ι) :=
  ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ℝ≥0∞) ∂(T.μξ.prod (streamLaw P))

theorem seriesValue_nil {ι : Type} [DecidableEq ι] (keep s : Bool) (P : Instance ι)
    (G : ℕ × Bool → ℝ≥0∞) :
    seriesValue keep [] P s G = G (0,s) := by
  change (∫⁻ _ : Unit × Tape ι, G (0,s) ∂((Measure.dirac ()).prod (streamLaw P))) = _
  rw [lintegral_const, Measure.prod_apply MeasurableSet.univ]
  simp

theorem seriesValue_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι) (s : Bool)
    (G : ℕ × Bool → ℝ≥0∞) (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesValue keep (T::ts) P s G =
      if s = keep then
        ∫⁻ p : T.Ξ × Tape ι, (let o := roundOutput T p.1 p.2
          seriesValue keep ts P o.2 (fun r => G (o.1+r.1,r.2))) ∂(T.μξ.prod (streamLaw P))
      else seriesValue keep ts P s G := by
  let a : IndependentStage ι Bool := ⟨T,fun b => decide (b = keep),fun _ b => b⟩
  let as := seriesProgram keep ts
  have H : ∀ b ∈ a::as, TraceReady b.test := seriesStage_ready keep (T::ts) h
  have R := independentValue_cons a as P s G (measurable_of_countable _)
    (fun b hb => (H b hb).1) (fun b hb => (H b hb).2.1) (fun b hb => (H b hb).2.2)
  simpa only [a,as,decide_eq_true_eq,seriesValue,seriesProgram,List.map_cons] using R

theorem seriesValue_skip {ι : Type} [DecidableEq ι] [Fintype ι] (keep s : Bool)
    (hs : s ≠ keep) (ts : List (Tester ι)) (P : Instance ι)
    (G : ℕ × Bool → ℝ≥0∞) (h : ∀ R ∈ ts, TraceReady R) :
    seriesValue keep ts P s G = G (0,s) := by
  induction ts with
  | nil => exact seriesValue_nil keep s P G
  | cons T ts ih =>
    rw [seriesValue_cons keep T ts P s G h,if_neg hs]
    exact ih (fun R hR => h R (by simp [hR]))

theorem seriesValue_add_cost {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep s : Bool) (ts : List (Tester ι)) (P : Instance ι) (k : ℕ)
    (h : ∀ T ∈ ts, TraceReady T) :
    seriesValue keep ts P s (fun r => ((k+r.1 : ℕ) : ℝ≥0∞)) =
      k + seriesCost keep ts P s := by
  unfold seriesValue seriesCost independentValue
  simp only [Nat.cast_add]
  rw [lintegral_add_left (measurable_const (a := (k : ℝ≥0∞))),lintegral_const]
  haveI := independentSeedLaw_probability (seriesProgram keep ts)
    (fun T hT => (seriesStage_ready keep ts h T hT).2.2)
  simp [seriesValue,independentValue]

theorem voteMass_iff_accept {ι : Type} [DecidableEq ι] (P : Instance ι)
    (T : Tester ι) (hT : TraceReady T) :
    voteMass P T true = (T.μξ.prod (streamLaw P)) {p | T.Accepts p.1 p.2} := by
  unfold voteMass
  congr 1
  ext p
  exact roundOutput_vote_iff_accepts T p.1 p.2 (hT.2.1 _ _)

theorem voteMass_le_one {ι : Type} [DecidableEq ι] (P : Instance ι)
    (T : Tester ι) (hT : TraceReady T) (b : Bool) : voteMass P T b ≤ 1 := by
  letI := hT.2.2
  exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := T.μξ.prod (streamLaw P)))

theorem voteMass_false_add_true {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Instance ι) (T : Tester ι) (hT : TraceReady T) :
    voteMass P T false + voteMass P T true = 1 := by
  letI := hT.2.2
  let μ := T.μξ.prod (streamLaw P)
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = true}
  have hm : MeasurableSet A := (roundOutput_measurable T hT.1 hT.2.1).snd (measurableSet_singleton true)
  have E : {p : T.Ξ × Tape ι | (roundOutput T p.1 p.2).2 = false} = Aᶜ := by
    ext p
    cases H : (roundOutput T p.1 p.2).2 <;> simp [H,A]
  unfold voteMass
  rw [E]
  change μ Aᶜ + μ A = 1
  rw [add_comm]
  exact (measure_add_measure_compl hm).trans measure_univ



theorem seriesMass_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι)
    (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesMass keep (T::ts) P keep keep = voteMass P T keep * seriesMass keep ts P keep keep := by
  classical
  have hT := h T (by simp)
  have ht (R : Tester ι) (hR : R ∈ ts) := h R (by simp [hR])
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = keep}
  have hm : MeasurableSet A := (roundOutput_measurable T hT.1 hT.2.1).snd (measurableSet_singleton keep)
  unfold seriesMass
  rw [seriesValue_cons keep T ts P keep _ h,if_pos rfl]
  have E (p : T.Ξ × Tape ι) :
      seriesValue keep ts P (roundOutput T p.1 p.2).2 (fun r => if r.2 = keep then 1 else 0) =
        A.indicator (fun _ => seriesValue keep ts P keep (fun r => if r.2 = keep then 1 else 0)) p := by
    by_cases Q : (roundOutput T p.1 p.2).2 = keep
    · simp [Q,A]
    · rw [seriesValue_skip keep _ Q ts P _ ht]
      simp [Q,A]
  simp_rw [E]
  rw [lintegral_indicator_const hm,mul_comm]
  rfl

theorem seriesCost_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι)
    (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesCost keep (T::ts) P keep = stageCost P T + voteMass P T keep * seriesCost keep ts P keep := by
  classical
  have hT := h T (by simp)
  have ht (R : Tester ι) (hR : R ∈ ts) := h R (by simp [hR])
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = keep}
  have ho := roundOutput_measurable T hT.1 hT.2.1
  have hm : MeasurableSet A := ho.snd (measurableSet_singleton keep)
  unfold seriesCost
  rw [seriesValue_cons keep T ts P keep _ h,if_pos rfl]
  have E (p : T.Ξ × Tape ι) :
      seriesValue keep ts P (roundOutput T p.1 p.2).2
          (fun r => (((roundOutput T p.1 p.2).1 + r.1 : ℕ) : ℝ≥0∞)) =
        ((roundOutput T p.1 p.2).1 : ℝ≥0∞) +
          A.indicator (fun _ => seriesValue keep ts P keep (fun r => (r.1 : ℝ≥0∞))) p := by
    rw [seriesValue_add_cost _ _ _ _ _ ht]
    congr 1
    unfold seriesCost
    by_cases Q : (roundOutput T p.1 p.2).2 = keep
    · simp [Q,A]
    · rw [seriesValue_skip keep _ Q ts P _ ht]
      simp [Q,A]
  simp_rw [E]
  have hN : Measurable (fun p : T.Ξ × Tape ι => ((roundOutput T p.1 p.2).1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp ho.fst
  rw [lintegral_add_left hN,lintegral_indicator_const hm,mul_comm (seriesValue _ _ _ _ _)]
  congr 1
  unfold stageCost
  apply lintegral_congr
  intro p
  rw [stopTime_eq_firstStopIndex T p.1 p.2 (hT.2.1 _ _)]
  rfl

end MetricMinTest

end


section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem seriesRoundOutput {ι : Type} [DecidableEq ι] (keep : Bool) (ts : List (Tester ι))
    (h : ∀ T ∈ ts, TraceReady T) (x : (seriesTester keep ts).Ξ) (w : Tape ι) :
    roundOutput (seriesTester keep ts) x w =
      regionalOutcome (independentProgram (seriesProgram keep ts)) x keep w := by
  let as := seriesProgram keep ts
  let R := seriesTester keep ts
  have H := seriesStage_ready keep ts h
  have F : ∀ a ∈ independentProgram as, ∀ x w, a.test.stopTime x w ≠ ⊤ :=
    (independentProgram_properties as (fun a ha => (H a ha).1)
      (fun a ha => (H a ha).2.1)).2
  let r := regionalAbstract (independentProgram as) x keep w
  have Hphys := regionalTester_physical (independentProgram as)
    F (independentSeedLaw as) (fun _ => keep) id x w
  have Hstop : R.stopTime x w = (r.1.length : ℕ∞) := Hphys.2.1
  have Hr : regionalScan (independentProgram as) x keep r.1 = (r.2,none) :=
    regionalAbstract_scan_final _ F x keep w
  have Hhist : R.hist x w r.1.length = r.1 := Hphys.1
  have hfin : R.stopTime x w ≠ ⊤ := Hstop.trans_ne (ENat.natCast_ne_top _)
  have HI := stopTime_eq_firstStopIndex R x w hfin
  have HT : firstStopIndex R x w = r.1.length := by
    exact_mod_cast HI.symm.trans Hstop
  change roundOutput R x w = _
  rw [regionalOutcome_eq_abstract _ F]
  change (firstStopIndex R x w, R.accept x (R.hist x w (firstStopIndex R x w))) =
    (r.1.length,r.2)
  rw [HT,Hhist]
  change (r.1.length,(regionalScan (independentProgram as) x keep r.1).1) = _
  rw [Hr]

theorem seriesTester_voteMass {ι : Type} [Fintype ι] [DecidableEq ι] (keep b : Bool)
    (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    voteMass P (seriesTester keep ts) b = seriesMass keep ts P keep b := by
  classical
  let R := seriesTester keep ts
  let μ := R.μξ.prod (streamLaw P)
  let A : Set (R.Ξ × Tape ι) := {p | (roundOutput R p.1 p.2).2 = b}
  have hR := seriesTester_ready keep ts h
  have hm : MeasurableSet A := (roundOutput_measurable R hR.1 hR.2.1).snd (measurableSet_singleton b)
  change μ A = ∫⁻ p, (if (regionalOutcome (independentProgram (seriesProgram keep ts)) p.1 keep p.2).2 = b
       then 1 else 0) ∂μ
  have K (p : R.Ξ × Tape ι) :
     (if (regionalOutcome (independentProgram (seriesProgram keep ts)) p.1 keep p.2).2 = b then (1:ℝ≥0∞) else 0) =
       A.indicator (fun _ => 1) p := by
    rw [← seriesRoundOutput keep ts h]
    change (if (roundOutput R p.1 p.2).2 = b then (1:ℝ≥0∞) else 0) = _
    simp [A,Set.indicator_apply]
  simp_rw [K]
  rw [lintegral_indicator_const hm,one_mul]

theorem seriesTester_cost {ι : Type} [Fintype ι] [DecidableEq ι] (keep : Bool)
    (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    stageCost P (seriesTester keep ts) = seriesCost keep ts P keep := by
  let R := seriesTester keep ts
  let as := seriesProgram keep ts
  let μ := R.μξ.prod (streamLaw P)
  have hR := seriesTester_ready keep ts h
  change (∫⁻ p : R.Ξ × Tape ι, (R.stopTime p.1 p.2 : ℝ≥0∞) ∂μ) =
    ∫⁻ p : R.Ξ × Tape ι, ((regionalOutcome (independentProgram as) p.1 keep p.2).1 : ℝ≥0∞) ∂μ
  apply lintegral_congr
  intro p
  have E := congrArg Prod.fst (seriesRoundOutput keep ts h p.1 p.2)
  rw [stopTime_eq_firstStopIndex R p.1 p.2 (hR.2.1 _ _),ENat.toENNReal_coe]
  exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) E

theorem seriesMass_prod {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    seriesMass keep ts P keep keep = (ts.map fun T => voteMass P T keep).prod := by
  induction ts with
  | nil => simp [seriesMass,seriesValue_nil]
  | cons T ts ih =>
    rw [seriesMass_cons keep T ts P h,ih (fun T hT => h T (by simp [hT]))]
    rfl

theorem seriesMass_exit_cons {ι : Type} [DecidableEq ι] [Fintype ι] (keep : Bool)
    (T : Tester ι) (ts : List (Tester ι)) (P : Instance ι)
    (h : ∀ R ∈ T::ts, TraceReady R) :
    seriesMass keep (T::ts) P keep (!keep) =
      voteMass P T (!keep) + voteMass P T keep * seriesMass keep ts P keep (!keep) := by
  classical
  have hT := h T (by simp)
  have ht (R : Tester ι) (hR : R ∈ ts) := h R (by simp [hR])
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = keep}
  let B : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = !keep}
  have ho := roundOutput_measurable T hT.1 hT.2.1
  have hA : MeasurableSet A := ho.snd (measurableSet_singleton keep)
  have hB : MeasurableSet B := ho.snd (measurableSet_singleton (!keep))
  unfold seriesMass
  rw [seriesValue_cons keep T ts P keep _ h,if_pos rfl]
  let q := seriesValue keep ts P keep (fun r => if r.2 = !keep then 1 else 0)
  have E (p : T.Ξ × Tape ι) :
      seriesValue keep ts P (roundOutput T p.1 p.2).2 (fun r => if r.2 = !keep then 1 else 0) =
        B.indicator (fun _ => 1) p + A.indicator (fun _ => q) p := by
    by_cases C : (roundOutput T p.1 p.2).2 = keep
    · have D : (roundOutput T p.1 p.2).2 ≠ !keep := by
        cases keep <;> simp_all
      simp [C,D,A,B,q]
    · have D : (roundOutput T p.1 p.2).2 = !keep := by
        cases keep <;> cases H : (roundOutput T p.1 p.2).2 <;> simp_all
      rw [seriesValue_skip keep _ C ts P _ ht]
      simp [C,D,A,B]
  simp_rw [E]
  rw [lintegral_add_left (measurable_const.indicator hB),lintegral_indicator_const hB,
    lintegral_indicator_const hA,one_mul,mul_comm q]
  rfl

theorem seriesMass_exit_le_sum {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    seriesMass keep ts P keep (!keep) ≤ (ts.map fun T => voteMass P T (!keep)).sum := by
  induction ts with
  | nil => cases keep <;> simp [seriesMass,seriesValue_nil]
  | cons T ts ih =>
    rw [seriesMass_exit_cons keep T ts P h,List.map_cons,List.sum_cons]
    have H := ih (fun R hR => h R (by simp [hR]))
    have M := voteMass_le_one P T (h T (by simp)) keep
    gcongr
    exact (by
      calc
        voteMass P T keep * seriesMass keep ts P keep (!keep) ≤
          1 * (ts.map fun R => voteMass P R (!keep)).sum := by gcongr
        _ = _ := one_mul _)

theorem seriesCost_le_sum {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T) :
    seriesCost keep ts P keep ≤ (ts.map (stageCost P)).sum := by
  induction ts with
  | nil => simp [seriesCost,seriesValue_nil]
  | cons T ts ih =>
    rw [seriesCost_cons keep T ts P h,List.map_cons,List.sum_cons]
    have H := ih (fun R hR => h R (by simp [hR]))
    have M := voteMass_le_one P T (h T (by simp)) keep
    gcongr
    calc
      voteMass P T keep * seriesCost keep ts P keep ≤
        1 * (ts.map (stageCost P)).sum := by gcongr
      _ = _ := one_mul _

theorem seriesMass_le_each {ι : Type} [DecidableEq ι] [Fintype ι]
    (keep : Bool) (ts : List (Tester ι)) (P : Instance ι) (h : ∀ T ∈ ts, TraceReady T)
    (T : Tester ι) (hT : T ∈ ts) :
    seriesMass keep ts P keep keep ≤ voteMass P T keep := by
  induction ts with
  | nil => simp at hT
  | cons J ts ih =>
    rw [seriesMass_cons keep J ts P h]
    have H (U : Tester ι) (hU : U ∈ ts) := h U (by simp [hU])
    rcases List.mem_cons.1 hT with rfl | inTail
    · have hJ : seriesMass keep ts P keep keep ≤ 1 := by
        simpa only [seriesTester_voteMass keep keep ts P H] using
          voteMass_le_one P (seriesTester keep ts) (seriesTester_ready keep ts H) keep
      calc
        voteMass P T keep * seriesMass keep ts P keep keep ≤ voteMass P T keep * 1 := by gcongr
        _ = _ := mul_one _
    · have hJ := voteMass_le_one P J (h J (by simp)) keep
      calc
        voteMass P J keep * seriesMass keep ts P keep keep ≤
          1 * seriesMass keep ts P keep keep := by gcongr
        _ = _ := one_mul _
        _ ≤ _ := ih H inTail

end MetricMinTest

end


section
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionalRetryError (i : ℕ) : ℝ := (1/32)*(1/2)^i

theorem regional_retry_error_total (m : ℕ) :
    ∑ i ∈ Finset.range m, regionalRetryError i ≤ 1 / 16 := by
  unfold regionalRetryError
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  norm_num
  have H : 0 ≤ (1/2:ℝ)^m := by positivity
  linarith

theorem regional_retry_error_mem (i : ℕ) :
    regionalRetryError i ∈ Set.Ioc (0:ℝ) (1/4) := by
  have p := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=i)
  refine ⟨by unfold regionalRetryError; positivity,?_⟩
  unfold regionalRetryError
  linarith

theorem regional_retry_cost_bound {H ρ : ℝ} (hH : 0 ≤ H) (hρ : 1 ≤ ρ) (i : ℕ) :
    H*(16*Real.log ρ + 15*Real.log (1/regionalRetryError i) + 1) ≤
      (54+11*(i:ℝ))*(H*(1+Real.log ρ)) := by
  have h2u : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log (1/regionalRetryError i) = (5+(i:ℝ))*Real.log 2 := by
    unfold regionalRetryError
    rw [show (1:ℝ)/((1/32)*(1/2)^i) = 2^(5+i) by
      rw [pow_add]
      norm_num
      rw [one_div_pow]
      field_simp, Real.log_pow]
    push_cast
    ring
  have hL : Real.log (1/regionalRetryError i) ≤ (5+(i:ℝ))*(7/10) := by
    rw [hlog]
    exact mul_le_mul_of_nonneg_left h2u (by positivity)
  have hhρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ
  have I : 0 ≤ (i:ℝ) := by positivity
  have A : 0 ≤ (54+11*(i:ℝ)-16)*Real.log ρ := mul_nonneg (by linarith) hhρ
  calc
    _ ≤ H*((54+11*(i:ℝ))*(1+Real.log ρ)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      nlinarith only [A,hL,I]
    _ = _ := by ring

theorem regional_retry_expected_factor (m : ℕ) :
    ∑ i ∈ Finset.range m, (1/32:ℝ)^i*(54+11*(i:ℝ)) ≤ 58 := by
  have P (i : ℕ) : 54+11*(i:ℝ) ≤ 54*(2:ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ]
      push_cast
      have I : 0 ≤ (i:ℝ) := by positivity
      linarith
  calc
    _ ≤ ∑ i ∈ Finset.range m,(1/32:ℝ)^i*(54*(2:ℝ)^i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P i) (by positivity)
    _ = 54*(∑ i ∈ Finset.range m,(1/16:ℝ)^i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (1/16:ℝ) = (1/32)*2 by norm_num,mul_pow]
      ring
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1/16:ℝ) ≠ 1)]
      norm_num
      have H : 0 ≤ (1/16:ℝ)^m := by positivity
      linarith

theorem regional_base_errors {C : ℝ} (hC : 0 < C) :
    Real.exp (-3) + 1/16 ≤ (3/20:ℝ) ∧
    174*C/(1300*C) + 1/128 ≤ (3/20:ℝ) := by
  have E : (8/3:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have EE : (16:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (16:ℝ) ≤ (8/3)^3).trans
      (pow_le_pow_left₀ (by norm_num) E.le _)
  have H : Real.exp (-3) ≤ (1/16:ℝ) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 EE
  refine ⟨by linarith,?_⟩
  rw [show 174*C/(1300*C) = (174:ℝ)/1300 by field_simp [hC.ne']]
  norm_num

theorem regional_cap_totals {C L : ℝ} (hC : 1 ≤ C) (hL : (4/3:ℝ) ≤ L) :
    ((⌈1300*C⌉₊ : ℕ) : ℝ)*((⌈3*L⌉₊ : ℕ) : ℝ) ≤ 8500*C*L ∧
    174*C*((⌈3*L⌉₊ : ℕ) : ℝ) ≤ 1100*C*L := by
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hL0 : 0 ≤ L := by linarith
  have A : ((⌈1300*C⌉₊ : ℕ) : ℝ) ≤ 1301*C := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 1300*C by positivity)
    linarith
  have B : ((⌈3*L⌉₊ : ℕ) : ℝ) ≤ (15/4:ℝ)*L := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 3*L by positivity)
    linarith
  constructor
  · have H := mul_le_mul A B (Nat.cast_nonneg _) (show 0 ≤ 1301*C by positivity)
    refine H.trans ?_
    have K := mul_nonneg h0 hL0
    nlinarith only [K]
  · have H := mul_le_mul_of_nonneg_left B (show 0 ≤ 174*C by positivity)
    refine H.trans ?_
    have K := mul_nonneg h0 hL0
    nlinarith only [K]

end MetricMinTest.Supplement

end


section
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem regional_retry_depth (M : ℕ) :
    ∃ n : ℕ, (M : ℝ)*(1/32)^n ≤ 1/128 := by
  by_cases h : M = 0
  · subst M; exact ⟨0,by norm_num⟩
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0:ℝ) < 1/128) hM) (by norm_num : (1/32:ℝ) < 1)
  exact ⟨n,by rw [mul_comm]; exact (le_div_iff₀ hM).1 hn.le⟩

theorem regional_no_cover_probability {α : Type} (s : Finset α) (y : α → ℝ)
    (hy : 1 ≤ ∑ a ∈ s,y a) :
    (∏ a ∈ s,Real.exp (-(3*y a))) ≤ Real.exp (-3) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [show (∑ a ∈ s, -(3*y a)) = -(3*∑ a ∈ s,y a) by
    simp [Finset.mul_sum]]
  linarith

theorem regional_sample_price {α : Type} (s : Finset α) (y c : α → ℝ)
    (hc : ∀ a ∈ s, 0 ≤ c a) :
    (∑ a ∈ s,(1-Real.exp (-(3*y a)))*c a) ≤ 3*(∑ a ∈ s,y a*c a) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have H := Real.add_one_le_exp (-(3*y a))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (hc a ha)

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


end MetricMinTest.Supplement

end


section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem voteMass_false_le_of_true_ge {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Instance ι) (T : Tester ι) (hT : TraceReady T) {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (h : ENNReal.ofReal (1-δ) ≤ voteMass P T true) :
    voteMass P T false ≤ ENNReal.ofReal δ := by
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1-δ)) (by simp)
  have K : ENNReal.ofReal δ + ENNReal.ofReal (1-δ) = 1 := by
    rw [← ENNReal.ofReal_add hd.1 (sub_nonneg.mpr hd.2)]
    norm_num
  rw [K,← voteMass_false_add_true P T hT]
  gcongr

theorem voteMass_true_ge_of_false_le {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : Instance ι) (T : Tester ι) (hT : TraceReady T) {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (h : voteMass P T false ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1-δ) ≤ voteMass P T true := by
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal δ) (by simp)
  have K : ENNReal.ofReal (1-δ) + ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hd.2) hd.1]
    norm_num
  rw [K]
  calc
    1 = voteMass P T true + voteMass P T false := by rw [add_comm,voteMass_false_add_true P T hT]
    _ ≤ _ := by gcongr

noncomputable def retryList {ι : Type} (T : ℕ → Tester ι) (i n : ℕ) :=
  (List.range' i n).map T

theorem retryList_ready {ι : Type} [DecidableEq ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) :
    ∀ A ∈ retryList T i n, TraceReady A := by
  intro A h
  obtain ⟨j,_,rfl⟩ := List.mem_map.1 h
  exact hT j

theorem retryList_reject {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) (P : Instance ι)
    (h : ∀ j, voteMass P (T j) false ≤ ENNReal.ofReal (1/32)) :
    voteMass P (seriesTester false (retryList T i n)) false ≤ ENNReal.ofReal ((1/32)^n) := by
  rw [seriesTester_voteMass _ _ _ _ (retryList_ready T hT i n)]
  induction n generalizing i with
  | zero => norm_num [retryList,seriesMass,seriesValue_nil]
  | succ n ih =>
    have H := retryList_ready T hT i (n+1)
    simp only [retryList,List.range'_succ,List.map_cons,Nat.add_one] at H ⊢
    change seriesMass false (T i :: retryList T (i+1) n) P false false ≤ _
    rw [seriesMass_cons false (T i) (retryList T (i+1) n) P H]
    calc
      _ ≤ ENNReal.ofReal (1/32) * ENNReal.ofReal ((1/32)^n) := by
        gcongr
        · exact h i
        · exact ih (i+1)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/32),pow_succ,mul_comm]

theorem retryList_bad_accept {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) (P : Instance ι)
    (h : ∀ j, voteMass P (T j) true ≤ ENNReal.ofReal (regionalRetryError j)) :
    voteMass P (seriesTester false (retryList T i n)) true ≤ ENNReal.ofReal ((1/16)*(1/2)^i) := by
  rw [seriesTester_voteMass _ _ _ _ (retryList_ready T hT i n)]
  induction n generalizing i with
  | zero => simp [retryList,seriesMass,seriesValue_nil]
  | succ n ih =>
    have H := retryList_ready T hT i (n+1)
    simp only [retryList,List.range'_succ,List.map_cons,Nat.add_one] at H ⊢
    change seriesMass false (T i :: retryList T (i+1) n) P false (!false) ≤ _
    rw [seriesMass_exit_cons false (T i) (retryList T (i+1) n) P H]
    calc
      _ ≤ ENNReal.ofReal (regionalRetryError i) + 1 * ENNReal.ofReal ((1/16)*(1/2)^(i+1)) := by
        gcongr
        · exact h i
        · exact voteMass_le_one P (T i) (hT i) false
        · exact ih (i+1)
      _ = _ := by
        rw [one_mul,← ENNReal.ofReal_add (regional_retry_error_mem i).1.le (by positivity)]
        congr 1
        unfold regionalRetryError
        rw [pow_succ]
        ring

theorem retryList_mean {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : ℕ → Tester ι) (hT : ∀ i, TraceReady (T i)) (i n : ℕ) (P : Instance ι)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, voteMass P (T j) false ≤ ENNReal.ofReal (1/32))
    (hmean : ∀ j, stageCost P (T j) ≤ ENNReal.ofReal ((54+11*(j:ℝ))*C)) :
    stageCost P (seriesTester false (retryList T i n)) ≤ ENNReal.ofReal ((58+12*(i:ℝ))*C) := by
  rw [seriesTester_cost _ _ _ (retryList_ready T hT i n)]
  induction n generalizing i with
  | zero => simp [retryList,seriesCost,seriesValue_nil]
  | succ n ih =>
    have H := retryList_ready T hT i (n+1)
    simp only [retryList,List.range'_succ,List.map_cons,Nat.add_one] at H ⊢
    change seriesCost false (T i :: retryList T (i+1) n) P false ≤ _
    rw [seriesCost_cons false (T i) (retryList T (i+1) n) P H]
    calc
      _ ≤ ENNReal.ofReal ((54+11*(i:ℝ))*C) +
          ENNReal.ofReal (1/32) * ENNReal.ofReal ((58+12*((i+1:ℕ):ℝ))*C) := by
        gcongr
        · exact hmean i
        · exact h i
        · exact ih (i+1)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/32),
           ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        have hi : 0 ≤ (i:ℝ) := by positivity
        have K : (54+11*(i:ℝ))+(1/32)*(58+12*((i:ℝ)+1)) ≤ 58+12*(i:ℝ) := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right K hC]


end MetricMinTest.Supplement
end

section

open MeasureTheory MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest



noncomputable abbrev mixtureTester {ι K : Type} [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) : Tester ι where
  Ξ := K × ((k : K) → (T k).Ξ)
  μξ := ν.prod (Measure.pi (fun k => (T k).μξ))
  next := fun x h => (T x.1).next (x.2 x.1) h
  accept := fun x h => (T x.1).accept (x.2 x.1) h

theorem mixture_hist {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) (x : (mixtureTester T ν).Ξ) (ω : Tape ι) (n : ℕ) :
    (mixtureTester T ν).hist x ω n = (T x.1).hist (x.2 x.1) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tester.hist,Tester.hist,ih]

theorem mixture_stopTime {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) (x : (mixtureTester T ν).Ξ) (ω : Tape ι) :
    (mixtureTester T ν).stopTime x ω = (T x.1).stopTime (x.2 x.1) ω := by
  unfold Tester.stopTime
  simp only [mixture_hist]

theorem mixture_roundOutput {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    (T : K → Tester ι) (ν : Measure K) (x : (mixtureTester T ν).Ξ) (ω : Tape ι)
    (hf : (T x.1).stopTime (x.2 x.1) ω ≠ ⊤) :
    roundOutput (mixtureTester T ν) x ω = roundOutput (T x.1) (x.2 x.1) ω := by
  have hm : (mixtureTester T ν).stopTime x ω ≠ ⊤ := (mixture_stopTime T ν x ω).trans_ne hf
  have E : firstStopIndex (mixtureTester T ν) x ω = firstStopIndex (T x.1) (x.2 x.1) ω := by
    exact_mod_cast (stopTime_eq_firstStopIndex _ _ _ hm).symm.trans
      ((mixture_stopTime T ν x ω).trans (stopTime_eq_firstStopIndex _ _ _ hf))
  simp only [roundOutput,E,mixture_hist]

theorem mixture_ready {ι K : Type} [DecidableEq ι] [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (T : K → Tester ι) (ν : Measure K)
    [IsProbabilityMeasure ν] (hT : ∀ k, TraceReady (T k)) :
    TraceReady (mixtureTester T ν) := by
  haveI (k : K) : IsProbabilityMeasure ((T k).μξ) := (hT k).2.2
  refine ⟨?_,?_,inferInstanceAs (IsProbabilityMeasure (ν.prod (Measure.pi (fun k => (T k).μξ))))⟩
  · intro Ω _ ξ ω hξ hω slots
    have H (k : K) := (hT k).1 Ω (fun x => (ξ x).2 k) ω
      (hξ.snd.eval) hω slots
    constructor
    · intro q
      exact fibre_measurable_bind (fun p => (ξ p).1)
        (fun k p => (T k).next ((ξ p).2 k) (slottedTrace (ω p) slots))
        (fun k => hξ.fst (measurableSet_singleton k)) (fun k q => (H k).1 q) q
    · exact fibre_measurable_bind (fun p => (ξ p).1)
        (fun k p => (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots))
        (fun k => hξ.fst (measurableSet_singleton k)) (fun k q =>
          by
            cases q
            · have E : {p | (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots) = false} =
                {p | (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots) = true}ᶜ := by
                  ext p
                  cases J : (T k).accept ((ξ p).2 k) (slottedTrace (ω p) slots) <;> simp [J]
              rw [E]
              exact (H k).2.compl
            · exact (H k).2) true
  · intro x w
    rw [mixture_stopTime]
    exact (hT x.1).2.1 _ _

theorem mixture_roundOutput_integral {ι K : Type} [DecidableEq ι] [Fintype ι]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (T : K → Tester ι) (ν : Measure K) [IsProbabilityMeasure ν]
    (hT : ∀ k, TraceReady (T k)) (P : Instance ι) (G : ℕ × Bool → ℝ≥0∞) :
    let R := mixtureTester T ν
    (∫⁻ p, G (roundOutput R p.1 p.2) ∂(R.μξ.prod (streamLaw P))) =
      ∫⁻ k, ∫⁻ p, G (roundOutput (T k) p.1 p.2) ∂((T k).μξ.prod (streamLaw P)) ∂ν := by
  classical
  intro R
  let Ξ := (k : K) → (T k).Ξ
  let law : Measure Ξ := Measure.pi (fun k => (T k).μξ)
  let μ := streamLaw P
  haveI (k : K) : IsProbabilityMeasure ((T k).μξ) := (hT k).2.2
  haveI : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun k => (T k).μξ)))
  let F (p : (K × Ξ) × Tape ι) := G (roundOutput R p.1 p.2)
  have ha := mixture_ready T ν hT
  have hF : Measurable F := (measurable_of_countable G).comp (roundOutput_measurable R ha.1 ha.2.1)
  change (∫⁻ p, F p ∂((ν.prod law).prod μ)) = _
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro k
  let H (z : (T k).Ξ × Tape ι) := G (roundOutput (T k) z.1 z.2)
  have hH : Measurable H := (measurable_of_countable G).comp
    (roundOutput_measurable (T k) (hT k).1 (hT k).2.1)
  have E (u : Ξ) (w : Tape ι) : F ((k,u),w) = H (u k,w) :=
    congrArg G (mixture_roundOutput T ν (k,u) w ((hT k).2.1 _ _))
  simp_rw [E]
  have J := lintegral_map (μ := law) (f := fun z : (T k).Ξ => ∫⁻ w, H (z,w) ∂μ)
    hH.lintegral_prod_right' (measurable_pi_apply k)
  have heval : law.map (Function.eval k) = (T k).μξ :=
    (measurePreserving_eval (fun k => (T k).μξ) k).map_eq
  change (∫⁻ u, ∫⁻ w, H (u k,w) ∂μ ∂law) = _
  exact J.symm.trans (by
    change (∫⁻ z, ∫⁻ w, H (z,w) ∂μ ∂(law.map (Function.eval k))) = _
    rw [heval]
    exact (lintegral_prod H hH.aemeasurable).symm)

theorem mixture_voteMass {ι K : Type} [DecidableEq ι] [Fintype ι]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] (T : K → Tester ι) (ν : Measure K)
    [IsProbabilityMeasure ν] (hT : ∀ k, TraceReady (T k)) (P : Instance ι) (b : Bool) :
    voteMass P (mixtureTester T ν) b = ∫⁻ k, voteMass P (T k) b ∂ν := by
  classical
  have H (R : Tester ι) (h : TraceReady R) :
      voteMass P R b = ∫⁻ p, (if (roundOutput R p.1 p.2).2 = b then (1:ℝ≥0∞) else 0)
          ∂(R.μξ.prod (streamLaw P)) := by
    let A : Set (R.Ξ × Tape ι) := {p | (roundOutput R p.1 p.2).2 = b}
    have hA : MeasurableSet A := (roundOutput_measurable R h.1 h.2.1).snd (measurableSet_singleton b)
    have E (p : R.Ξ × Tape ι) : (if (roundOutput R p.1 p.2).2 = b then (1:ℝ≥0∞) else 0) =
        A.indicator (fun _ => 1) p := by simp [A,Set.indicator_apply]
    simp_rw [E]
    rw [lintegral_indicator_const hA,one_mul]
    rfl
  rw [H _ (mixture_ready T ν hT)]
  exact (mixture_roundOutput_integral T ν hT P (fun o => if o.2 = b then 1 else 0)).trans
    (lintegral_congr (fun k => (H (T k) (hT k)).symm))

theorem mixture_stageCost {ι K : Type} [DecidableEq ι] [Fintype ι]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] (T : K → Tester ι) (ν : Measure K)
    [IsProbabilityMeasure ν] (hT : ∀ k, TraceReady (T k)) (P : Instance ι) :
    stageCost P (mixtureTester T ν) = ∫⁻ k, stageCost P (T k) ∂ν := by
  have H (R : Tester ι) (h : TraceReady R) :
      stageCost P R = ∫⁻ p, ((roundOutput R p.1 p.2).1 : ℝ≥0∞) ∂(R.μξ.prod (streamLaw P)) := by
    unfold stageCost
    apply lintegral_congr
    intro p
    rw [stopTime_eq_firstStopIndex R p.1 p.2 (h.2.1 _ _),ENat.toENNReal_coe]
    rfl
  rw [H _ (mixture_ready T ν hT)]
  exact (mixture_roundOutput_integral T ν hT P (fun o => (o.1 : ℝ≥0∞))).trans
    (lintegral_congr (fun k => (H (T k) (hT k)).symm))

end MetricMinTest

end


section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem regionalBit_true (p : ℝ) :
    randBallBitLaw p {true} = ENNReal.ofReal p := by
  simp [randBallBitLaw,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rfl

theorem regionalBit_false (p : ℝ) :
    randBallBitLaw p {false} = ENNReal.ofReal (1-p) := by
  simp [randBallBitLaw,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rfl

noncomputable def regionSelectProb {K : Type} (y : K → ℝ) (k : K) :=
  1-Real.exp (-(3*y k))

theorem regionSelectProb_unit {K : Type} (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (k : K) :
    regionSelectProb y k ∈ Set.Icc (0:ℝ) 1 := by
  have E := Real.exp_le_one_iff.mpr (show -(3*y k) ≤ 0 by linarith [hy k])
  unfold regionSelectProb
  exact ⟨by linarith, by linarith [Real.exp_pos (-(3*y k))]⟩

noncomputable def regionSelectLaw {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) :
    Measure (K → Bool) := Measure.pi (fun k => randBallBitLaw (regionSelectProb y k))

theorem regionSelectLaw_prob {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) :
    IsProbabilityMeasure (regionSelectLaw y) := by
  letI (k : K) := randBallBitLaw_probability (regionSelectProb_unit y hy k)
  unfold regionSelectLaw
  infer_instance

theorem regionSelectLaw_hit {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (k : K) :
    regionSelectLaw y {x | x k = true} = ENNReal.ofReal (regionSelectProb y k) := by
  letI (j : K) := randBallBitLaw_probability (regionSelectProb_unit y hy j)
  change Measure.pi (fun j => randBallBitLaw (regionSelectProb y j))
    ((Function.eval k) ⁻¹' ({true} : Set Bool)) = _
  rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
    (measurePreserving_eval (fun j => randBallBitLaw (regionSelectProb y j)) k).map_eq]
  exact regionalBit_true _

theorem regionSelectLaw_miss {K : Type} [Fintype K] [DecidableEq K] (y : K → ℝ) (hy : ∀ k, 0 ≤ y k)
    (S : Finset K) (hS : 1 ≤ ∑ k ∈ S, y k) :
    regionSelectLaw y {x | ∀ k ∈ S, x k = false} ≤ ENNReal.ofReal (Real.exp (-3)) := by
  letI (k : K) := randBallBitLaw_probability (regionSelectProb_unit y hy k)
  change Measure.pi (fun k => randBallBitLaw (regionSelectProb y k))
       ((S : Set K).pi (fun _ => ({false} : Set Bool))) ≤ _
  rw [Measure.pi_pi_finset]
  have E (k : K) : randBallBitLaw (regionSelectProb y k) {false} =
      ENNReal.ofReal (Real.exp (-(3*y k))) := by
    rw [regionalBit_false (regionSelectProb y k)]
    unfold regionSelectProb
    ring_nf
  simp_rw [E]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (regional_no_cover_probability S y hS)

noncomputable def maskSelected {K : Type} [Fintype K] [DecidableEq K] (x : K → Bool) : Finset K := by
  classical
  exact Finset.univ.filter (fun k => x k = true)

noncomputable abbrev selectedTesters {ι K : Type} [Fintype K] [DecidableEq K] (T : K → Tester ι) (x : K → Bool) :=
  (maskSelected x).toList.map T

noncomputable abbrev regionalSelectedTester {ι K : Type} [Fintype K] [DecidableEq K] (T : K → Tester ι) (y : K → ℝ) :=
  mixtureTester (fun x => seriesTester true (selectedTesters T x)) (regionSelectLaw y)

theorem selectedReady {ι K : Type} [Fintype K] [DecidableEq K] [DecidableEq ι] (T : K → Tester ι) (x : K → Bool)
    (hT : ∀ k, TraceReady (T k)) :
    ∀ A ∈ selectedTesters T x, TraceReady A := by
  intro A h
  obtain ⟨k,_,rfl⟩ := List.mem_map.1 h
  exact hT k

theorem regionalSelectedTester_ready {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hT : ∀ k, TraceReady (T k)) :
    TraceReady (regionalSelectedTester T y) := by
  letI := regionSelectLaw_prob y hy
  exact mixture_ready _ _ (fun x => seriesTester_ready true _ (selectedReady T x hT))

theorem regionalSelectedTester_reject {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hT : ∀ k, TraceReady (T k))
    (P : Instance ι) (ε : ℝ≥0∞) (he : ∀ k, voteMass P (T k) false ≤ ε) :
    voteMass P (regionalSelectedTester T y) false ≤ (Fintype.card K : ℝ≥0∞)*ε := by
  classical
  letI := regionSelectLaw_prob y hy
  rw [mixture_voteMass _ (regionSelectLaw y) (fun x => seriesTester_ready true _ (selectedReady T x hT)) P false]
  calc
    _ ≤ ∫⁻ _ : K → Bool, (Fintype.card K : ℝ≥0∞)*ε ∂(regionSelectLaw y) := by
      apply lintegral_mono
      intro x
      have H := selectedReady T x hT
      change voteMass P (seriesTester true (selectedTesters T x)) false ≤ (Fintype.card K : ℝ≥0∞)*ε
      rw [seriesTester_voteMass _ _ _ _ H]
      refine (seriesMass_exit_le_sum true _ P H).trans ?_
      change (((maskSelected x).toList.map T).map (fun R => voteMass P R false)).sum ≤ _
      simp only [List.map_map,Function.comp_def,Finset.sum_map_toList]
      refine (Finset.sum_le_sum (fun k _ => he k)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ _
    _ = _ := by simp

theorem regionalSelectedTester_bad_accept {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hT : ∀ k, TraceReady (T k))
    (P : Instance ι) (S : Finset K) (hS : 1 ≤ ∑ k ∈ S, y k)
    (hbad : ∀ k ∈ S, voteMass P (T k) true ≤ ENNReal.ofReal (1/16)) :
    voteMass P (regionalSelectedTester T y) true ≤ ENNReal.ofReal (Real.exp (-3) + 1/16) := by
  classical
  letI := regionSelectLaw_prob y hy
  rw [mixture_voteMass _ (regionSelectLaw y) (fun x => seriesTester_ready true _ (selectedReady T x hT)) P true]
  let miss : Set (K → Bool) := {x | ∀ k ∈ S, x k = false}
  have hm : MeasurableSet miss := MeasurableSet.of_discrete
  let U := ENNReal.ofReal (1/16)
  have H (x : K → Bool) : voteMass P (seriesTester true (selectedTesters T x)) true ≤
      miss.indicator (fun _ => 1) x + U := by
    have H := selectedReady T x hT
    by_cases hx : x ∈ miss
    · simp only [Set.indicator_of_mem hx]
      exact (voteMass_le_one P _ (seriesTester_ready true _ H) true).trans (le_self_add)
    · have E : ∃ k ∈ S, x k = true := by
        by_contra! h
        apply hx
        intro k hk
        have J := h k hk
        cases Hb : x k <;> simp_all
      obtain ⟨k,hk,hxk⟩ := E
      have G : T k ∈ selectedTesters T x := by
        apply List.mem_map.2
        exact ⟨k,by simp [maskSelected,hxk],rfl⟩
      simp only [Set.indicator_of_notMem hx,zero_add,seriesTester_voteMass _ _ _ _ H]
      exact (seriesMass_le_each true _ P H _ G).trans (hbad k hk)
  refine (lintegral_mono H).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hm),lintegral_indicator_const hm,lintegral_const]
  simp only [measure_univ,mul_one,one_mul]
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1/16)]
  exact add_le_add (regionSelectLaw_miss y hy S hS) le_rfl

theorem regionalSelectedTester_mean {ι K : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (T : K → Tester ι) (y c : K → ℝ) (hy : ∀ k, 0 ≤ y k) (hc : ∀ k, 0 ≤ c k)
    (hT : ∀ k, TraceReady (T k)) (P : Instance ι)
    (hm : ∀ k, stageCost P (T k) ≤ ENNReal.ofReal (58*c k)) :
    stageCost P (regionalSelectedTester T y) ≤ ENNReal.ofReal (174*∑ k, y k*c k) := by
  classical
  letI := regionSelectLaw_prob y hy
  rw [mixture_stageCost _ (regionSelectLaw y) (fun x => seriesTester_ready true _ (selectedReady T x hT)) P]
  let A (k : K) : Set (K → Bool) := {x | x k = true}
  let f (k : K) := (A k).indicator (fun _ => ENNReal.ofReal (58*c k))
  have hs (k : K) : MeasurableSet (A k) := MeasurableSet.of_discrete
  have hf (k : K) : Measurable (f k) := measurable_const.indicator (hs k)
  have H (x : K → Bool) : stageCost P (seriesTester true (selectedTesters T x)) ≤ ∑ k, f k x := by
    have hr := selectedReady T x hT
    rw [seriesTester_cost _ _ _ hr]
    refine (seriesCost_le_sum true _ P hr).trans ?_
    change (((maskSelected x).toList.map T).map (stageCost P)).sum ≤ _
    simp only [List.map_map,Function.comp_def,Finset.sum_map_toList]
    refine (Finset.sum_le_sum (fun k _ => hm k)).trans_eq ?_
    unfold maskSelected
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f,A,Set.indicator_apply]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_finsetSum _ (fun k _ => hf k)]
  have I (k : K) : (∫⁻ x, f k x ∂(regionSelectLaw y)) =
      ENNReal.ofReal (58*(regionSelectProb y k*c k)) := by
    rw [show (∫⁻ x, f k x ∂(regionSelectLaw y)) =
      ENNReal.ofReal (58*c k) * regionSelectLaw y (A k) from lintegral_indicator_const (hs k) _]
    rw [regionSelectLaw_hit y hy k,← ENNReal.ofReal_mul (by positivity [hc k])]
    congr 1
    ring
  simp_rw [I]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity [(regionSelectProb_unit y hy k).1,hc k]),
    ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have H' := regional_sample_price Finset.univ y c (fun k _ => hc k)
  have W := mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ) ≤ 58)
  change 58*(∑ k,regionSelectProb y k*c k) ≤ 174*∑ k,y k*c k
  change 58*(∑ k,regionSelectProb y k*c k) ≤ 58*(3*(∑ k,y k*c k)) at W
  simpa only [← mul_assoc,show (58:ℝ)*3=174 by norm_num] using W

end MetricMinTest.Supplement

end


section

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators

namespace MetricMinTest.Supplement

theorem voteMass_iff_reject {ι : Type} [DecidableEq ι] (P : Instance ι)
    (T : Tester ι) (hT : TraceReady T) :
    voteMass P T false = (T.μξ.prod (streamLaw P)) {p | ¬ T.Accepts p.1 p.2} := by
  unfold voteMass
  congr 1
  ext p
  have E := roundOutput_vote_iff_accepts T p.1 p.2 (hT.2.1 _ _)
  change (roundOutput T p.1 p.2).2 = false ↔ ¬ T.Accepts p.1 p.2
  rw [← E]
  cases H : (roundOutput T p.1 p.2).2 <;> simp [H]


end MetricMinTest.Supplement
end

section

open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest

theorem list_weighted_tilt_one_le (L : List Bool) (bad : Bool) (r : ℝ)
    (hr : 1 ≤ r) (a b : ℕ)
    (hbad : b*((L.filter (fun t => !(decide (t = bad)))).length) ≤
      a*((L.filter (fun t => decide (t = bad))).length)) :
    1 ≤ (L.map (fun t => ENNReal.ofReal (if t = bad then r^a else (r^b)⁻¹))).prod := by
  let f (t : Bool) : Bool := decide (t = bad)
  have he (K : List Bool) : (K.map (fun t => ENNReal.ofReal
      (if t = bad then r^a else (r^b)⁻¹))).prod =
      (ENNReal.ofReal (r^a)) ^ (K.filter f).length *
        (ENNReal.ofReal (r^b)⁻¹) ^ (K.filter (fun t => !(f t))).length := by
    induction K with
    | nil => simp
    | cons t K ih =>
      by_cases h : t = bad <;>
        simp [List.filter, f, h, ih, pow_succ, mul_assoc,mul_left_comm,mul_comm]
  rw [he]
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [← ENNReal.ofReal_pow (pow_nonneg hr0.le _),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (pow_nonneg hr0.le _)),
    ← ENNReal.ofReal_mul (pow_nonneg (pow_nonneg hr0.le _) _), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (pow_pos hr0 _) _),
    one_mul, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ hr hbad

open Classical in
theorem lintegral_indicator_weighted_tilt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ ω, (if ω ∈ A then ENNReal.ofReal u else ENNReal.ofReal v) ∂μ =
      ENNReal.ofReal ((1-(μ A).toReal)*v + (μ A).toReal*u) := by
  classical
  let f := A.indicator (fun _ => ENNReal.ofReal u)
  let g := Aᶜ.indicator (fun _ => ENNReal.ofReal v)
  have he : (fun ω => if ω ∈ A then ENNReal.ofReal u else ENNReal.ofReal v) = fun ω => f ω + g ω := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h,f,g,Set.indicator]
  rw [he,lintegral_add_left (measurable_const.indicator hA)]
  change (∫⁻ ω, f ω ∂μ) + (∫⁻ ω, g ω ∂μ) = _
  rw [show (∫⁻ ω, f ω ∂μ) = ENNReal.ofReal u * μ A from lintegral_indicator_const hA _,
    show (∫⁻ ω, g ω ∂μ) = ENNReal.ofReal v * μ Aᶜ from lintegral_indicator_const hA.compl _]
  have h1 : μ A ≤ 1 := by rw [← measure_univ (μ:=μ)]; exact measure_mono (subset_univ _)
  have ha : ENNReal.ofReal (μ A).toReal = μ A := ENNReal.ofReal_toReal (measure_ne_top μ _)
  have hc : ENNReal.ofReal (1-(μ A).toReal) = μ Aᶜ := by
    rw [measure_compl hA (measure_ne_top μ _),measure_univ]
    have h : (μ A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h1
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,ha,ENNReal.ofReal_one]
  rw [← ha, ← hc, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hv,
    ← ENNReal.ofReal_add (by positivity) (by
      have hh : 0 ≤ 1-(μ A).toReal := by
        have h : (μ A).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) h1
        linarith
      positivity)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

theorem unpadded_weighted_error_bound {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (hν : IsProbabilityMeasure T.μξ) (P : Instance ι) (k : ℕ)
    (bad : Bool) (a b : ℕ) (ε r c : ℝ) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (hbase : (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = bad} ≤ ENNReal.ofReal ε)
    (hc : ∀ q : ℝ, q ≤ ε → (1-q)*(r^b)⁻¹ + q*r^a ≤ c) :
    let R := T.repeatUnpadded k
    (R.μξ.prod (streamLaw P))
      {p | b * (((abstractRounds T k p.1 p.2).2.filter (fun t => !(decide (t = bad)))).length) ≤ a * (((abstractRounds T k p.1 p.2).2.filter (fun t => decide (t = bad))).length)}
        ≤ (ENNReal.ofReal c)^k := by
  classical
  intro R
  letI : IsProbabilityMeasure T.μξ := hν
  let μ := T.μξ.prod (streamLaw P)
  let A : Set (T.Ξ × Tape ι) := {p | (roundOutput T p.1 p.2).2 = bad}
  let g (t : Bool) := ENNReal.ofReal (if t = bad then r^a else (r^b)⁻¹)
  have hA : MeasurableSet A := (roundOutput_measurable T hT hfin).snd (measurableSet_singleton _)
  have hq : (μ A).toReal ≤ ε := by
    have H := ENNReal.toReal_mono (by simp : ENNReal.ofReal ε ≠ ⊤) hbase
    rwa [ENNReal.toReal_ofReal hε] at H
  have hg : (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂μ) ≤ ENNReal.ofReal c := by
    have he := lintegral_indicator_weighted_tilt μ A hA (r^a) (r^b)⁻¹ (pow_nonneg (zero_le_one.trans hr) _) (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hr) _))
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
      exact list_weighted_tilt_one_le (abstractRounds T k p.1 p.2).2 bad r hr a b hp
    _ = (∫⁻ p, g (roundOutput T p.1 p.2).2 ∂μ)^k :=
      repeatUnpadded_product_expectation T hT hfin hν P g k
    _ ≤ _ := pow_le_pow_left' hg _


end MetricMinTest

end

section

open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators

namespace MetricMinTest
set_option maxHeartbeats 800000

/-- Only the decision changes: the sample stream and stop time remain identical. -/
noncomputable def Tester.repeatWeighted {ι : Type} [DecidableEq ι] (T : Tester ι) (a b k : ℕ) :
    Tester ι :=
  { T.repeatUnpadded k with
    accept := fun ξ h => decide (b*k < (a+b) * ((scanRounds T k ξ h).1.filter id).length) }

theorem repeatWeighted_physical {ι : Type} [DecidableEq ι] (T : Tester ι)
    (hfin : ∀ s ω, T.stopTime s ω ≠ ⊤)
    (a b k : ℕ) (ξ : ℕ → T.Ξ) (ω : Tape ι) :
    let R := T.repeatWeighted a b k
    let r := abstractRounds T k ξ ω
    R.hist ξ ω r.1.length = r.1 ∧
    R.stopTime ξ ω = (r.1.length : ℕ∞) ∧
    (R.Accepts ξ ω ↔ b*k < (a+b) * (r.2.filter id).length) := by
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
        rw [hhist n hn.le] at hno
        change (T.repeatUnpadded k).next ξ (r.1.take n) = none at hno
        rw [(hh n hn).1] at hno
        cases hno)
  refine ⟨hf,hstop,?_⟩
  have hacc : R.accept ξ (R.hist ξ ω r.1.length) = decide (b*k < (a+b) * (r.2.filter id).length) := by
    rw [hf]
    change decide (b*k < (a+b) * ((scanRounds T k ξ r.1).1.filter id).length) = _
    rw [hscan]
  have hlater (m : ℕ) : R.hist ξ ω (r.1.length + m) = R.hist ξ ω r.1.length := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ]
      change (match R.next ξ (R.hist ξ ω (r.1.length + m)) with
        | none => R.hist ξ ω (r.1.length + m)
        | some j => R.hist ξ ω (r.1.length + m) ++
          [(j, ω j ((R.hist ξ ω (r.1.length + m)).countP (fun p => decide (p.1 = j))))]) =
        R.hist ξ ω r.1.length
      rw [ih,ht]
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


theorem repeatWeighted_hasBorelTrace {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (a b k : ℕ) :
    (T.repeatWeighted a b k).HasBorelTrace := by
  intro Ω _ ξ ω hξ hω slots
  let f (p : Ω) := scanRounds T k (ξ p) (slottedTrace (ω p) slots)
  have hf (v : List Bool × Option ι) : MeasurableSet {p | f p = v} :=
    scanRounds_fibre_measurable T hT k ξ ω hξ hω slots v
  constructor
  · intro q
    exact fibre_measurable_comp f Prod.snd hf q
  · exact fibre_measurable_comp f (fun r => decide (b*k < (a+b)*(r.1.filter id).length)) hf true

theorem repeatWeighted_AcceptsMeasurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (a b k : ℕ) :
    let R := T.repeatWeighted a b k
    MeasurableSet {p : R.Ξ × Tape ι | R.Accepts p.1 p.2} := by
  intro R
  have H (qs : List (Option ι)) :=
    repeatWeighted_hasBorelTrace T hT a b k (R.Ξ × Tape ι) Prod.fst Prod.snd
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

theorem repeatWeighted_StopMeasurable {ι : Type} [DecidableEq ι] [Countable ι]
    (T : Tester ι) (hT : T.HasBorelTrace) (a b k : ℕ) :
    let R := T.repeatWeighted a b k
    Measurable (fun p : R.Ξ × Tape ι => (R.stopTime p.1 p.2 : ℝ≥0∞)) := by
  intro R
  apply measurable_stopTime_of_fixed_paths R
  intro qs q
  simpa only [fixedHistory_slots,slottedTrace] using
    (repeatWeighted_hasBorelTrace T hT a b k (R.Ξ × Tape ι) Prod.fst Prod.snd
      measurable_fst measurable_snd (fixedSlots qs)).1 q

theorem repeatWeighted_valid {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : TraceReady T) (d : ι → ι → ℝ) (γ δ : ℝ) (a b k : ℕ) (u v c : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ε₀ ε₁ : ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hcu : ∀ q : ℝ, q ≤ ε₀ → (1-q)*(u^b)⁻¹ + q*u^a ≤ c)
    (hcv : ∀ q : ℝ, q ≤ ε₁ → (1-q)*(v^a)⁻¹ + q*v^b ≤ c)
    (hδ : 0 ≤ δ)
    (hbad : ∀ P : Instance ι, InClass d P → IsViolating P →
      voteMass P T true ≤ ENNReal.ofReal ε₀)
    (hgood : ∀ P : Instance ι, IsPositive d γ P →
      voteMass P T false ≤ ENNReal.ofReal ε₁)
    (hpow : (ENNReal.ofReal c)^k ≤ ENNReal.ofReal δ) :
    (T.repeatWeighted a b k).IsValid d γ δ := by
  classical
  let R := T.repeatWeighted a b k
  have hν := hT.2.2
  have htrace := hT.1
  have hfin := hT.2.1
  letI : IsProbabilityMeasure T.μξ := hν
  have hR : IsProbabilityMeasure R.μξ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => T.μξ))
    infer_instance
  letI : IsProbabilityMeasure R.μξ := hR
  have hRA := repeatWeighted_AcceptsMeasurable T htrace a b k
  refine ⟨hR,hRA,repeatWeighted_StopMeasurable T htrace a b k,fun P hP => ⟨?_,?_,?_⟩⟩
  · have he : {p : R.Ξ × Tape ι | R.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      have hh := (repeatWeighted_physical T hfin a b k p.1 p.2).2.1
      change R.stopTime p.1 p.2 = _ at hh
      change R.stopTime p.1 p.2 = ⊤ at hp
      rw [hh] at hp
      exact ENat.natCast_ne_top _ hp
    change (R.μξ.prod (streamLaw P)) _ = 0
    rw [he,measure_empty]
  · intro hn
    have H := hbad P hP hn
    change (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = true} ≤ _ at H
    have hb := unpadded_weighted_error_bound T htrace hfin hν P k true a b ε₀ u c hε₀ hu H hcu
    refine (measure_mono ?_).trans (hb.trans hpow)
    intro p hp
    let L := (abstractRounds T k p.1 p.2).2
    have h := (repeatWeighted_physical T hfin a b k p.1 p.2).2.2.mp hp
    have ht : (fun b : Bool => decide (b = true)) = id := by funext b; cases b <;> rfl
    have hf := List.length_eq_length_filter_add (l:=L) id
    have hl : L.length = k := abstractRounds_votes_length T k p.1 p.2
    change b * (L.filter (fun t => !(decide (t = true)))).length ≤
      a * (L.filter (fun t => decide (t = true))).length
    have HN : (fun t : Bool => !decide (t = true)) = (fun t => !id t) := by
      funext t
      cases t <;> rfl
    rw [ht, HN]
    change b*k < (a+b)*(L.filter id).length at h
    have Hk : k = (L.filter id).length + (L.filter (fun t => !id t)).length := hl.symm.trans hf
    rw [Hk, Nat.mul_add, Nat.add_mul] at h
    omega
  · intro hp
    let μ' := R.μξ.prod (streamLaw P)
    let A' : Set (R.Ξ × Tape ι) := {p | R.Accepts p.1 p.2}
    have H := hgood P hp
    change (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = false} ≤ _ at H
    have hb := unpadded_weighted_error_bound T htrace hfin hν P k false b a ε₁ v c hε₁ hv H hcv
    have hcA : μ' A'ᶜ ≤ ENNReal.ofReal δ := by
      refine (measure_mono ?_).trans (hb.trans hpow)
      intro p hn
      let L := (abstractRounds T k p.1 p.2).2
      have hv : ¬ (b*k < (a+b)*(L.filter id).length) :=
        fun h => hn ((repeatWeighted_physical T hfin a b k p.1 p.2).2.2.mpr h)
      have ht : (fun b : Bool => decide (b = false)) = fun b => !b := by funext b; cases b <;> rfl
      have hf := List.length_eq_length_filter_add (l:=L) id
      have hl : L.length = k := abstractRounds_votes_length T k p.1 p.2
      change a*(L.filter (fun t => !(decide (t = false)))).length ≤
        b*(L.filter (fun t => decide (t = false))).length
      have HE : (fun t : Bool => !decide (t = false)) = id := by
        funext t
        cases t <;> rfl
      have HF : (fun t : Bool => decide (t = false)) = (fun t => !id t) := by
        funext t
        cases t <;> rfl
      rw [HE,HF]
      have Hk : k = (L.filter id).length + (L.filter (fun t => !id t)).length := hl.symm.trans hf
      rw [Hk, Nat.mul_add, Nat.add_mul] at hv
      omega
    have hcmp : μ' A' = 1 - μ' A'ᶜ := by
      calc
        _ = μ' (A'ᶜ)ᶜ := by rw [compl_compl]
        _ = 1 - μ' A'ᶜ := by
          rw [measure_compl (show MeasurableSet A'ᶜ from hRA.compl) (measure_ne_top μ' _), measure_univ]
    change ENNReal.ofReal (1-δ) ≤ μ' A'
    rw [hcmp,ENNReal.ofReal_sub 1 hδ,ENNReal.ofReal_one]
    exact tsub_le_tsub_left hcA _

end MetricMinTest

end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem exp_neg_three_le_one_twentieth : Real.exp (-3) ≤ (1/20 : ℝ) := by
  have E : (1359/500:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have EE : (20:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (20:ℝ) ≤ (1359/500)^3).trans
      (pow_le_pow_left₀ (by norm_num) E _)
  rw [Real.exp_neg,one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 EE


end MetricMinTest.Supplement

end

section
open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem exp_sixth_le_rate : Real.exp (1/6 : ℝ) ≤ 32/27 := by
  refine (Real.exp_bound' (x := (1/6 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem asymmetric_round_power (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    let L := Real.log (1/δ)
    let M := ⌈6*L⌉₊
    (ENNReal.ofReal (27/32))^M ≤ ENNReal.ofReal δ ∧ (4/3:ℝ) ≤ L := by
  intro L M
  have hL : (4/3:ℝ) ≤ L := (d3_probability_rounding δ hδ).2.2
  have hδeq : Real.exp (-L) = δ := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  refine ⟨?_,hL⟩
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 27/32)]
  apply ENNReal.ofReal_le_ofReal
  have he : (27/32 : ℝ) ≤ Real.exp (-(1/6:ℝ)) := by
    rw [Real.exp_neg,show (27/32:ℝ) = (32/27:ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).2 exp_sixth_le_rate
  have hm : 6*L ≤ (M:ℝ) := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(1/6:ℝ))^M := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp ((M:ℝ)*(-(1/6:ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := hδeq

theorem exp_five_sixths_le_rate : Real.exp (5/6 : ℝ) ≤ 7/3 := by
  refine (Real.exp_bound' (x := (5/6 : ℝ)) (by norm_num) (by norm_num)
    (n := 6) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem asymmetric_expected_power (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    let L := Real.log (1/δ)
    let M := ⌈(6/5)*L⌉₊
    (ENNReal.ofReal (3/7))^M ≤ ENNReal.ofReal δ ∧ (4/3:ℝ) ≤ L := by
  intro L M
  have hL : (4/3:ℝ) ≤ L := (d3_probability_rounding δ hδ).2.2
  have hδeq : Real.exp (-L) = δ := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  refine ⟨?_,hL⟩
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3/7)]
  apply ENNReal.ofReal_le_ofReal
  have he : (3/7 : ℝ) ≤ Real.exp (-(5/6:ℝ)) := by
    rw [Real.exp_neg,show (3/7:ℝ) = (7/3:ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).2 exp_five_sixths_le_rate
  have hm : (6/5)*L ≤ (M:ℝ) := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(5/6:ℝ))^M := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp ((M:ℝ)*(-(5/6:ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := hδeq


end MetricMinTest.Supplement

end

section
open MeasureTheory ProbabilityTheory Set Function MetricMinTest.Supplement
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
set_option maxHeartbeats 800000
theorem repeatWeighted_valid_on {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Tester ι) (hT : TraceReady T) (cls neg pos : Set (Instance ι)) (δ : ℝ) (a b k : ℕ) (u v c : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ε₀ ε₁ : ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hcu : ∀ q : ℝ, q ≤ ε₀ → (1-q)*(u^b)⁻¹ + q*u^a ≤ c)
    (hcv : ∀ q : ℝ, q ≤ ε₁ → (1-q)*(v^a)⁻¹ + q*v^b ≤ c)
    (hδ : 0 ≤ δ)
    (hbad : ∀ P : Instance ι, P ∈ neg →
      voteMass P T true ≤ ENNReal.ofReal ε₀)
    (hgood : ∀ P : Instance ι, P ∈ pos →
      voteMass P T false ≤ ENNReal.ofReal ε₁)
    (hpow : (ENNReal.ofReal c)^k ≤ ENNReal.ofReal δ) :
    IsValidOn (T.repeatWeighted a b k) cls neg pos δ := by
  classical
  let R := T.repeatWeighted a b k
  have hν := hT.2.2
  have htrace := hT.1
  have hfin := hT.2.1
  letI : IsProbabilityMeasure T.μξ := hν
  have hR : IsProbabilityMeasure R.μξ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => T.μξ))
    infer_instance
  letI : IsProbabilityMeasure R.μξ := hR
  have hRA := repeatWeighted_AcceptsMeasurable T htrace a b k
  refine ⟨hR,hRA,repeatWeighted_StopMeasurable T htrace a b k,fun P _ => ⟨?_,?_,?_⟩⟩
  · have he : {p : R.Ξ × Tape ι | R.stopTime p.1 p.2 = ⊤} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      have hh := (repeatWeighted_physical T hfin a b k p.1 p.2).2.1
      change R.stopTime p.1 p.2 = _ at hh
      change R.stopTime p.1 p.2 = ⊤ at hp
      rw [hh] at hp
      exact ENat.natCast_ne_top _ hp
    change (R.μξ.prod (streamLaw P)) _ = 0
    rw [he,measure_empty]
  · intro hn
    have H := hbad P hn
    change (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = true} ≤ _ at H
    have hb := unpadded_weighted_error_bound T htrace hfin hν P k true a b ε₀ u c hε₀ hu H hcu
    refine (measure_mono ?_).trans (hb.trans hpow)
    intro p hp
    let L := (abstractRounds T k p.1 p.2).2
    have h := (repeatWeighted_physical T hfin a b k p.1 p.2).2.2.mp hp
    have ht : (fun b : Bool => decide (b = true)) = id := by funext b; cases b <;> rfl
    have hf := List.length_eq_length_filter_add (l:=L) id
    have hl : L.length = k := abstractRounds_votes_length T k p.1 p.2
    change b * (L.filter (fun t => !(decide (t = true)))).length ≤
      a * (L.filter (fun t => decide (t = true))).length
    have HN : (fun t : Bool => !decide (t = true)) = (fun t => !id t) := by
      funext t
      cases t <;> rfl
    rw [ht, HN]
    change b*k < (a+b)*(L.filter id).length at h
    have Hk : k = (L.filter id).length + (L.filter (fun t => !id t)).length := hl.symm.trans hf
    rw [Hk, Nat.mul_add, Nat.add_mul] at h
    omega
  · intro hp
    let μ' := R.μξ.prod (streamLaw P)
    let A' : Set (R.Ξ × Tape ι) := {p | R.Accepts p.1 p.2}
    have H := hgood P hp
    change (T.μξ.prod (streamLaw P)) {p | (roundOutput T p.1 p.2).2 = false} ≤ _ at H
    have hb := unpadded_weighted_error_bound T htrace hfin hν P k false b a ε₁ v c hε₁ hv H hcv
    have hcA : μ' A'ᶜ ≤ ENNReal.ofReal δ := by
      refine (measure_mono ?_).trans (hb.trans hpow)
      intro p hn
      let L := (abstractRounds T k p.1 p.2).2
      have hv : ¬ (b*k < (a+b)*(L.filter id).length) :=
        fun h => hn ((repeatWeighted_physical T hfin a b k p.1 p.2).2.2.mpr h)
      have ht : (fun b : Bool => decide (b = false)) = fun b => !b := by funext b; cases b <;> rfl
      have hf := List.length_eq_length_filter_add (l:=L) id
      have hl : L.length = k := abstractRounds_votes_length T k p.1 p.2
      change a*(L.filter (fun t => !(decide (t = false)))).length ≤
        b*(L.filter (fun t => decide (t = false))).length
      have HE : (fun t : Bool => !decide (t = false)) = id := by
        funext t
        cases t <;> rfl
      have HF : (fun t : Bool => decide (t = false)) = (fun t => !id t) := by
        funext t
        cases t <;> rfl
      rw [HE,HF]
      have Hk : k = (L.filter id).length + (L.filter (fun t => !id t)).length := hl.symm.trans hf
      rw [Hk, Nat.mul_add, Nat.add_mul] at hv
      omega
    have hcmp : μ' A' = 1 - μ' A'ᶜ := by
      calc
        _ = μ' (A'ᶜ)ᶜ := by rw [compl_compl]
        _ = 1 - μ' A'ᶜ := by
          rw [measure_compl (show MeasurableSet A'ᶜ from hRA.compl) (measure_ne_top μ' _), measure_univ]
    change ENNReal.ofReal (1-δ) ≤ μ' A'
    rw [hcmp,ENNReal.ofReal_sub 1 hδ,ENNReal.ofReal_one]
    exact tsub_le_tsub_left hcA _

theorem cert_asymmetric_cap {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (neg pos : Set (Instance ι)) (C : ℝ) (hC : 0 < C)
    (hbad : ∀ P : Instance ι, P ∈ neg →
      voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16))
    (hgood : ∀ P : Instance ι, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal (1/128))
    (hmean : ∀ P : Instance ι, P ∈ pos → stageCost P T ≤ ENNReal.ofReal (174*C)) :
    let N := ⌈470*C⌉₊
    let V := T.rejectAtCap N
    TraceReady V ∧ (∀ s ω, V.stopTime s ω ≤ (N:ℕ∞)) ∧
      (∀ P : Instance ι, P ∈ neg → voteMass P V true ≤ ENNReal.ofReal (9/80)) ∧
      (∀ P : Instance ι, P ∈ pos →
        voteMass P V false ≤ ENNReal.ofReal (1/128 + 174/470)) := by
  intro N V
  have hC0 := hC
  have hN : 470*C ≤ (N : ℝ) := Nat.le_ceil _
  have hNp : 0 < N := by
    exact_mod_cast (show (0:ℝ) < (N:ℝ) from (by positivity : 0 < 470*C).trans_le hN)
  have hcap (s : V.Ξ) (ω : Tape ι) : V.stopTime s ω ≤ (N:ℕ∞) :=
    rejectAtCap_stopTime_le T N s ω
  have hV : TraceReady V := ⟨rejectAtCap_hasBorelTrace T hT.1 N,
    fun s ω => ((hcap s ω).trans_lt (ENat.natCast_lt_top N)).ne,hT.2.2⟩
  refine ⟨hV,hcap,?_,?_⟩
  · intro P hn
    rw [voteMass_iff_accept P V hV]
    have hb := hbad P hn
    rw [voteMass_iff_accept P T hT] at hb
    refine (measure_mono (fun p h => ((rejectAtCap_accepts_iff T N p.1 p.2).1 h).1)).trans ?_
    exact hb.trans (ENNReal.ofReal_le_ofReal (by linarith [exp_neg_three_le_one_twentieth]))
  · intro P hp
    rw [voteMass_iff_reject P V hV]
    let μ := T.μξ.prod (streamLaw P)
    let A : Set (T.Ξ × Tape ι) := {p | ¬ T.Accepts p.1 p.2}
    let S : Set (T.Ξ × Tape ι) := {p | (N : ℕ∞) < T.stopTime p.1 p.2}
    have H : {p : T.Ξ × Tape ι | ¬ V.Accepts p.1 p.2} ⊆ A ∪ S := by
      intro p hp'
      have e := rejectAtCap_accepts_iff T N p.1 p.2
      exact (not_and_or.mp (mt e.mpr hp')).imp id (fun h => lt_of_not_ge h)
    have hA : μ A ≤ ENNReal.ofReal (1/128) := by
      rw [← voteMass_iff_reject P T hT]
      exact hgood P hp
    have hS : μ S ≤ ENNReal.ofReal (174*C/(470*C)) := by
      let f (p : T.Ξ × Tape ι) : ℝ≥0∞ := (T.stopTime p.1 p.2 : ℝ≥0∞)
      have hf : Measurable f := Tester.stopMeasurable_of_borelTrace T hT.1
      have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNp.ne'
      have hntop : (N : ℝ≥0∞) ≠ ⊤ := by simp
      have hsub : S ⊆ {p | (N : ℝ≥0∞) ≤ f p} := fun p h =>
        ENat.toENNReal_mono (show (N : ℕ∞) ≤ T.stopTime p.1 p.2 from h.le)
      refine ((measure_mono hsub).trans
        (meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable hn0 hntop)).trans ?_
      apply (ENNReal.div_le_iff hn0 hntop).mpr
      refine (hmean P hp).trans ?_
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0 ≤ 174*C/(470*C))]
      apply ENNReal.ofReal_le_ofReal
      have J := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 174*C/(470*C))
      rwa [div_mul_cancel₀ _ (by positivity : 470*C ≠ 0)] at J
    change μ {p : T.Ξ × Tape ι | ¬ V.Accepts p.1 p.2} ≤ _
    refine ((measure_mono H).trans (measure_union_le _ _)).trans ((add_le_add hA hS).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/128) (by positivity)]
    rw [show 174*C/(470*C) = (174:ℝ)/470 by field_simp [hC0.ne']]

theorem cert_budget_of_base_on {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (cls neg pos : Set (Instance ι)) (δ C : ℝ) (hC : (1/4:ℝ) ≤ C)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4))
    (hbad : ∀ P : Instance ι, P ∈ neg →
      voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16))
    (hgood : ∀ P : Instance ι, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal (1/128))
    (hmean : ∀ P : Instance ι, P ∈ pos → stageCost P T ≤ ENNReal.ofReal (174*C)) :
    ∃ R : Tester ι, IsValidOn R cls neg pos δ ∧ ∀ ξ ω, (R.stopTime ξ ω : ℝ≥0∞) ≤
        ENNReal.ofReal (3200*C*Real.log (1/δ)) := by
  let L := Real.log (1/δ)
  let N := ⌈470*C⌉₊
  let M := ⌈6*L⌉₊
  let V := T.rejectAtCap N
  let R := V.repeatWeighted 2 1 M
  obtain ⟨hV,hcap,hVbad,hVgood⟩ := cert_asymmetric_cap T hT neg pos C (by linarith) hbad hgood hmean
  obtain ⟨hpow,hL⟩ := asymmetric_round_power δ hδ
  have hR : IsValidOn R cls neg pos δ := repeatWeighted_valid_on V hV cls neg pos δ 2 1 M
    (8/5) (3/2) (27/32) (by norm_num) (by norm_num)
    (9/80) (1/128 + 174/470) (by norm_num) (by norm_num)
    (by intro q hq; norm_num; linarith) (by intro q hq; norm_num; linarith)
    hδ.1.le hVbad hVgood hpow
  have hrstop (ξ : R.Ξ) (ω : Tape ι) : R.stopTime ξ ω ≤ ((M*N : ℕ) : ℕ∞) := by
    rw [(repeatWeighted_physical V hV.2.1 2 1 M ξ ω).2.1]
    exact_mod_cast abstractRounds_len_bound V N hV.2.1 hcap M ξ ω
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 ≤ L := by linarith
  have HN : (N : ℝ) ≤ 474*C := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 470*C by positivity)
    dsimp [N]
    linarith
  have HM : (M : ℝ) ≤ (27/4:ℝ)*L := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 6*L by positivity)
    dsimp [M]
    linarith
  have hcast : ((M*N : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (3200*C*L) := by
    rw [← ENNReal.ofReal_natCast,Nat.cast_mul,mul_comm]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul HN HM (Nat.cast_nonneg _) (by positivity)).trans ?_
    have Hb := mul_nonneg hC0 hL0
    nlinarith only [Hb]
  refine ⟨R,hR,?_⟩
  intro ξ ω
  exact (ENat.toENNReal_mono (hrstop ξ ω)).trans (by simpa only [ENat.toENNReal_coe] using hcast)

theorem cert_expected_of_base_on {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (cls neg pos : Set (Instance ι)) (δ C : ℝ) (hC : 0 ≤ C)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4))
    (hbad : ∀ P : Instance ι, P ∈ neg →
      voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16))
    (hgood : ∀ P : Instance ι, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal (1/128))
    (hmean : ∀ P : Instance ι, P ∈ pos → stageCost P T ≤ ENNReal.ofReal (174*C)) :
    ∃ R : Tester ι, IsValidOn R cls neg pos δ ∧ (∀ ξ ω, R.stopTime ξ ω ≠ ⊤) ∧
      ∀ P ∈ pos, stageCost P R ≤ ENNReal.ofReal (400*C*Real.log (1/δ)) := by
  let L := Real.log (1/δ)
  let M := ⌈(6/5)*L⌉₊
  let R := T.repeatWeighted 1 2 M
  obtain ⟨hpow,hL⟩ := asymmetric_expected_power δ hδ
  have hR : IsValidOn R cls neg pos δ := repeatWeighted_valid_on T hT cls neg pos δ 1 2 M
    (5/2) 4 (3/7) (by norm_num) (by norm_num)
    (9/80) (1/128) (by norm_num) (by norm_num)
    (by intro q hq; norm_num; linarith) (by intro q hq; norm_num; linarith)
    hδ.1.le (fun P hn => (hbad P hn).trans
      (ENNReal.ofReal_le_ofReal (by linarith [exp_neg_three_le_one_twentieth]))) hgood hpow
  have hC0 : 0 ≤ C := hC
  have hL0 : 0 ≤ L := by linarith
  have HM : (M : ℝ) ≤ (39/20:ℝ)*L := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ (6/5)*L by positivity)
    dsimp [M]
    linarith
  have HB : 174*C*(M : ℝ) ≤ 400*C*L := by
    have H := mul_le_mul_of_nonneg_left HM (by positivity : 0 ≤ 174*C)
    have Hb := mul_nonneg hC0 hL0
    nlinarith only [H,Hb]
  refine ⟨R,hR,?_,?_⟩
  · intro ξ ω
    rw [(repeatWeighted_physical T hT.2.1 1 2 M ξ ω).2.1]
    exact ENat.natCast_ne_top _
  · intro P hp
    have Heq (ξ : R.Ξ) (ω : Tape ι) : R.stopTime ξ ω = (T.repeatUnpadded M).stopTime ξ ω := by
      rw [(repeatWeighted_physical T hT.2.1 1 2 M ξ ω).2.1,
        (repeatUnpadded_physical T hT.2.1 M ξ ω).2.1]
    unfold stageCost
    simp_rw [Heq]
    change (∫⁻ p : (T.repeatUnpadded M).Ξ × Tape ι,
      ((T.repeatUnpadded M).stopTime p.1 p.2 : ℝ≥0∞) ∂((T.repeatUnpadded M).μξ.prod (streamLaw P))) ≤ _
    rw [repeatUnpadded_length_expectation T hT.1 hT.2.1 hT.2.2 P M]
    change (M:ℝ≥0∞) * stageCost P T ≤ _
    refine (show (M:ℝ≥0∞) * stageCost P T ≤ (M:ℝ≥0∞)*ENNReal.ofReal (174*C) by gcongr; exact hmean P hp).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rwa [mul_comm]

end MetricMinTest.Supplement

end

section
open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem cert_cover_opt_attained {C X : Type} [Fintype C]
    (inst : X → Instance C) (neg : Set X) (a η : C → ℝ)
    (hη : ∀ c, 0 < η c) (feas : ∃ y, IsCertCover inst neg a y) :
    ∃ y, IsCertCover inst neg a y ∧ certCoverCost η y = certCoverOpt inst neg a η := by
  classical
  let c (j : C) := (η j ^ 2)⁻¹
  have hc (j) : 0 < c j := by dsimp [c]; exact inv_pos.mpr (pow_pos (hη j) _)
  let A (x : neg) (j : C) := if (inst x.1).mean j ≤ a j then (c j)⁻¹ else 0
  let w (y : C → ℝ) (j : C) := y j*c j
  let v (z : C → ℝ) (j : C) := z j*(c j)⁻¹
  have E1 (y : C → ℝ) (x : neg) :
      ∑ j,w y j*A x j = ∑ j ∈ Finset.univ.filter (fun j => (inst x.1).mean j ≤ a j),y j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (inst x.1).mean j ≤ a j <;> simp [w,A,h,(hc j).ne']
  have E2 (z : C → ℝ) (x : neg) :
      ∑ j,z j*A x j = ∑ j ∈ Finset.univ.filter (fun j => (inst x.1).mean j ≤ a j),v z j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (inst x.1).mean j ≤ a j <;> simp [A,v,h]
  have hW (y : C → ℝ) (hy : IsCertCover inst neg a y) (j) : 0 ≤ w y j :=
    mul_nonneg (hy.1 j) (hc j).le
  have hF (y : C → ℝ) (hy : IsCertCover inst neg a y) (x : neg) :
      1 ≤ ∑ j,w y j*A x j := (E1 y x).symm ▸ hy.2 x.1 x.2
  have hV (z : C → ℝ) (hz : ∀ j, 0 ≤ z j) (hf : ∀ x : neg, 1 ≤ ∑ j,z j*A x j) :
      IsCertCover inst neg a (v z) :=
    ⟨fun j => mul_nonneg (hz j) (inv_nonneg.mpr (hc j).le),fun x hx => E2 z ⟨x,hx⟩ ▸ hf ⟨x,hx⟩⟩
  have hcost (z : C → ℝ) : certCoverCost η (v z) = ∑ j,z j := by
    unfold certCoverCost
    refine Finset.sum_congr rfl fun j _ => ?_
    change (z j*(c j)⁻¹)*c j = z j
    rw [mul_assoc,inv_mul_cancel₀ (hc j).ne',mul_one]
  obtain ⟨y,hy⟩ := feas
  obtain ⟨z,hz,hzf,hmin⟩ := compact_cover_minimum_rows A (w y) (hW y hy) (hF y hy)
  refine ⟨v z,hV z hz hzf,?_⟩
  rw [hcost,hmin]
  unfold certCoverOpt
  congr 1
  ext r
  constructor
  · rintro ⟨u,hu,hur,huf⟩
    exact ⟨v u,hV u hu huf,(hcost u).trans hur⟩
  · rintro ⟨u,hu,hur⟩
    exact ⟨w u,hW u hu,hur,hF u hu⟩

theorem cert_cover_cost_ge_quarter {C X : Type} [Fintype C]
    (inst : X → Instance C) (neg : Set X) (a η y : C → ℝ)
    (hη : ∀ j, η j ∈ Set.Ioc (0:ℝ) 2)
    (hn : neg.Nonempty) (hy : IsCertCover inst neg a y) :
    (1/4:ℝ) ≤ certCoverCost η y := by
  classical
  obtain ⟨x,hx⟩ := hn
  let D := Finset.univ.filter (fun j => (inst x).mean j ≤ a j)
  have hsum : 1 ≤ ∑ j,y j := (hy.2 x hx).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) (fun j _ _ => hy.1 j))
  calc
    (1/4:ℝ) ≤ (1/4:ℝ)*(∑ j,y j) := by linarith
    _ = ∑ j,(1/4:ℝ)*y j := by rw [Finset.mul_sum]
    _ ≤ certCoverCost η y := by
      unfold certCoverCost
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm (1/4:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (hy.1 j)
      rw [← one_div,le_div_iff₀ (sq_pos_of_pos (hη j).1)]
      have H := pow_le_pow_left₀ (hη j).1.le (hη j).2 2
      linarith

end MetricMinTest.Supplement

end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem affine_oneStream_stat (η a : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    oneStreamStat (η/2) ((a+1)/2) (fun t => (x t+1)/2) k =
      oneStreamStat η a x k / 4 := by
  unfold oneStreamStat
  simp_rw [show ∀ t, (x t+1)/2-(a+1)/2=(x t-a)*(1/2) by intro t; ring,← Finset.sum_mul]
  ring

theorem affine_oneStream_time (η a β : ℝ) (x : ℕ → ℝ) :
    oneStreamTime (η/2) ((a+1)/2) β (fun t => (x t+1)/2) =
      oneStreamTime η a (4*β) x := by
  unfold oneStreamTime
  simp_rw [affine_oneStream_stat,show ∀ n : ℕ, β ≤ oneStreamStat η a x n/4 ↔
    4*β ≤ oneStreamStat η a x n by intro n; constructor <;> intro H <;> linarith]

theorem certificate_axial_probability {ι : Type} (P : Instance ι) (j : ι)
    (a η β : ℝ) (ha : -1 ≤ a) (hη : 0 < η) (hβ : 0 < β) (N : ℕ) :
    let μ := Measure.infinitePi (fun _ : ℕ => P.law j)
    (P.mean j ≤ a →
      μ {xs | oneStreamTime η a (4*β) xs ≤ (N : ℕ∞)} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a+η ≤ P.mean j → 128*β ≤ (N:ℝ)*η^2 →
      μ {xs | (N : ℕ∞) < oneStreamTime η a (4*β) xs} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a+η ≤ P.mean j →
      (∫⁻ xs, ((min (oneStreamTime η a (4*β) xs) (N : ℕ∞) : ℕ∞) : ENNReal) ∂μ) ≤
        ENNReal.ofReal (8*(β+η/2)/(η^2))) := by
  intro μ
  let f (z : ℝ) := (z+1)/2
  let X (t : ℕ) (xs : ℕ → ℝ) := f (xs t)
  have hf : Measurable f := by unfold f; fun_prop
  have hm (t : ℕ) : Measurable (X t) := hf.comp (measurable_pi_apply t)
  have H (t : ℕ) : μ.map (fun xs => xs t) = P.law j := Measure.infinitePi_map_eval _ t
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P.law j) (X := fun _ => f) (fun _ => hf)
  have hs : ∀ᵐ z ∂P.law j, z ∈ Set.Icc (-1:ℝ) 1 := by
    rw [ae_iff]
    exact P.support j
  have hX (t : ℕ) : ∀ᵐ xs ∂μ, X t xs ∈ Set.Icc (-1 : ℝ) 1 := by
    have H' : ∀ᵐ xs ∂μ, xs t ∈ Set.Icc (-1:ℝ) 1 := by
      rw [ae_iff]
      change μ ((fun xs => xs t) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply t) measurableSet_Icc.compl,H t]
      exact P.support j
    filter_upwards [H'] with xs h
    change (xs t+1)/2 ∈ Set.Icc (-1:ℝ) 1
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hi : Integrable (fun z : ℝ => z) (P.law j) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hs] with z h
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr h)
  have hmean (t : ℕ) : ∫ xs, X t xs ∂μ = (P.mean j+1)/2 := by
    change (∫ xs, f (xs t) ∂μ) = _
    rw [← integral_map (measurable_pi_apply t).aemeasurable hf.aestronglyMeasurable,H t]
    unfold f
    simp only [div_eq_mul_inv,integral_mul_const]
    rw [integral_add hi (integrable_const 1),integral_const]
    simp [Instance.mean]
  have he (xs) :
      oneStreamTime (η/2) ((a+1)/2) β (fun t => X t xs) =
        oneStreamTime η a (4*β) xs := affine_oneStream_time η a β xs
  have hh := lemma_A_1 μ X hm hind hX ((P.mean j+1)/2) hmean ((a+1)/2) (η/2) β
    (by linarith) (by linarith) hβ
  refine ⟨?_,?_,?_⟩
  · intro hn
    have E := hh.1 (by linarith) N
    simpa only [he] using E
  · intro hp hcap
    have E := hh.2.1 (by linarith) N (Real.exp (-β)) (Real.exp_pos _) ?_
    · simpa only [he] using E
    rw [one_div,← Real.exp_neg,neg_neg,Real.log_exp]
    apply max_le <;> nlinarith only [hcap,hβ.le]
  · intro hp
    have E := hh.2.2.1 (by linarith) N
    rw [show 2*(β+η/2)/(η/2)^2 = 8*(β+η/2)/η^2 by ring] at E
    simpa only [he] using E

end MetricMinTest.Supplement

end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
attribute [local instance] Classical.propDecidable
private def CertHit (η a β : ℝ) (x : ℕ → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ β ≤ oneStreamStat η a x k

private theorem cert_time_from_first (η a β : ℝ) (x : ℕ → ℝ) (h : ∃ k, CertHit η a β x k) :
    oneStreamTime η a β x = (Nat.find h : ℕ∞) := by
  classical
  unfold oneStreamTime
  exact le_antisymm ((iInf_le _ (Nat.find h)).trans (iInf_le _ (Nat.find_spec h)))
    (le_iInf fun k => le_iInf fun hk => by exact_mod_cast Nat.find_min' h hk)

private theorem cert_time_top (η a β : ℝ) (x : ℕ → ℝ) (h : ¬∃ k, CertHit η a β x k) :
    oneStreamTime η a β x = ⊤ := by
  unfold oneStreamTime
  exact top_le_iff.mp (le_iInf fun k => le_iInf fun hk => (h ⟨k,hk⟩).elim)

private theorem cert_time_le_iff (η a β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oneStreamTime η a β x ≤ n ↔ ∃ k ≤ n, CertHit η a β x k := by
  classical
  by_cases H : ∃ k, CertHit η a β x k
  · rw [cert_time_from_first η a β x H]
    constructor
    · intro h
      exact ⟨Nat.find H,by exact_mod_cast h,Nat.find_spec H⟩
    · rintro ⟨k,hk,h⟩
      exact_mod_cast (Nat.find_min' H h).trans hk
  · rw [cert_time_top η a β x H]
    constructor
    · intro K
      exact ((not_le_of_gt (show (n : ℕ∞) < ⊤ by simp)) K).elim
    · rintro ⟨k,_,hk⟩
      exact (H ⟨k,hk⟩).elim

private noncomputable def certCappedTime (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, CertHit η a β x k then min (Nat.find h) N else N

private theorem cert_cap_cast (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (certCappedTime η a β x N : ℕ∞) = min (oneStreamTime η a β x) N := by
  classical
  unfold certCappedTime
  split
  · rw [cert_time_from_first _ _ _ _ (by assumption)]
    have M : Monotone (fun k : ℕ => (k : ℕ∞)) := fun i j h => ENat.natCast_le_natCast.mpr h
    exact M.map_min
  · rw [cert_time_top _ _ _ _ (by assumption),min_eq_right le_top]

private theorem cert_cap_le (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) : certCappedTime η a β x N ≤ N := by
  have H := (cert_cap_cast η a β x N).le.trans (min_le_right _ _)
  exact_mod_cast H

private theorem cert_cap_gt_iff (η a β : ℝ) (x : ℕ → ℝ) {k N : ℕ} (hk : k < N) :
    k < certCappedTime η a β x N ↔ ¬∃ u ≤ k, CertHit η a β x u := by
  rw [← cert_time_le_iff]
  have H : ((k : ℕ) : ℕ∞) < (certCappedTime η a β x N : ℕ∞) ↔
      k < certCappedTime η a β x N := ENat.natCast_lt_natCast
  rw [← H,cert_cap_cast,lt_min_iff,not_le]
  have hn : (k : ℕ∞) < N := by exact_mod_cast hk
  simp [hn]

noncomputable def certScore {ι : Type} (η a : ℝ) (h : List (ι × ℝ)) : ℝ :=
  (h.map (fun p => η*(p.2-a)-η^2/2)).sum

noncomputable def certSingle {ι : Type} (j : ι) (η a B : ℝ) (N : ℕ) : Tester ι := by
  classical
  exact {
    Ξ := Unit
    μξ := Measure.dirac ()
    next := fun _ h => if h.length < N ∧ certScore η a h < B then some j else none
    accept := fun _ h => decide (B ≤ certScore η a h)
  }

def certPrefix {ι : Type} (j : ι) (ω : Tape ι) (n : ℕ) : List (ι × ℝ) :=
  (List.range n).map (fun i => (j,ω j i))

theorem certPrefix_length {ι : Type} (j : ι) (ω : Tape ι) (n : ℕ) :
    (certPrefix j ω n).length = n := by simp [certPrefix]

theorem certPrefix_take {ι : Type} (j : ι) (ω : Tape ι) {k n : ℕ} (h : k ≤ n) :
    (certPrefix j ω n).take k = certPrefix j ω k := by
  rw [certPrefix, ← List.map_take, List.take_range, min_eq_left h]
  rfl

theorem certPrefix_stat {ι : Type} (j : ι) (ω : Tape ι) (η a : ℝ) (n : ℕ) :
    certScore η a (certPrefix j ω n) = oneStreamStat η a (ω j) n := by
  induction n with
  | zero => simp [certScore,certPrefix,oneStreamStat]
  | succ n ih =>
    rw [show certPrefix j ω (n+1) = certPrefix j ω n ++ [(j,ω j n)] by
      simp [certPrefix,List.range_succ]]
    unfold certScore at *
    rw [List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    unfold oneStreamStat
    rw [Finset.sum_range_succ,Nat.cast_succ]
    ring

theorem certSingle_borel {ι : Type} (j : ι) (η a B : ℝ) (N : ℕ) :
    (certSingle j η a B N).HasBorelTrace := by
  classical
  intro Ω _ ξ ω hξ hω slots
  let f (z : Ω) := certScore η a (slottedTrace (ω z) slots)
  have hf : Measurable f := by
    have H := slottedTrace_score_measurable ω hω slots slots.length
      (fun (_ : ι) (x : ℝ) => η*(x-a)-η^2/2) (fun _ => by fun_prop)
    have E (z : Ω) : (slottedTrace (ω z) slots).take slots.length = slottedTrace (ω z) slots :=
      List.take_of_length_le (by rw [slottedTrace_length])
    simpa only [E,f,certScore] using H
  have H (z : Ω) : (slottedTrace (ω z) slots).length = slots.length := slottedTrace_length _ _
  constructor
  · intro q
    change MeasurableSet {z : Ω | (if (slottedTrace (ω z) slots).length < N ∧ f z < B
      then some j else none) = q}
    simp_rw [H]
    by_cases h : slots.length < N
    · simp only [h,true_and]
      have hset : MeasurableSet {z : Ω | f z < B} := measurableSet_lt hf measurable_const
      by_cases hj : some j = q <;> by_cases hn : (none : Option ι) = q
      · have E : {z : Ω | (if f z < B then some j else none) = q} = Set.univ := by
          ext z; by_cases hz : f z < B <;> simp [hz,hj,hn,le_of_not_gt]
        rw [E]; exact MeasurableSet.univ
      · have E : {z : Ω | (if f z < B then some j else none) = q} = {z | f z < B} := by
          ext z; by_cases hz : f z < B <;> simp [hz,hj,hn,le_of_not_gt]
        rw [E]; exact hset
      · have E : {z : Ω | (if f z < B then some j else none) = q} = {z | f z < B}ᶜ := by
          ext z; by_cases hz : f z < B <;> simp [hz,hj,hn,le_of_not_gt]
        rw [E]; exact hset.compl
      · have E : {z : Ω | (if f z < B then some j else none) = q} = ∅ := by
          ext z; by_cases hz : f z < B <;> simp [hz,hj,hn,le_of_not_gt]
        rw [E]; exact MeasurableSet.empty
    · simp [h]
  · change MeasurableSet {z : Ω | decide (B ≤ f z) = true}
    simpa only [decide_eq_true_eq] using measurableSet_le measurable_const hf

theorem certSingle_physical {ι : Type} [DecidableEq ι] (j : ι) (ω : Tape ι)
    (η a B : ℝ) (hB : 0 < B) (N : ℕ) :
    let T := certSingle j η a B N
    T.stopTime () ω = min (oneStreamTime η a B (ω j)) (N:ℕ∞) ∧
    (T.Accepts () ω ↔ oneStreamTime η a B (ω j) ≤ (N:ℕ∞)) := by
  classical
  intro T
  let k := certCappedTime η a B (ω j) N
  let h := certPrefix j ω k
  have hk : k ≤ N := cert_cap_le η a B (ω j) N
  have hl : h.length = k := certPrefix_length j ω k
  have nobefore (n : ℕ) (hn : n < k) : oneStreamStat η a (ω j) n < B := by
    have hNo := (cert_cap_gt_iff η a B (ω j) (hn.trans_le hk)).mp hn
    cases n with
    | zero => simpa [oneStreamStat] using hB
    | succ n =>
      exact lt_of_not_ge (fun H => hNo ⟨n+1,le_rfl,by omega,H⟩)
  have htrace : TraceMatches T () ω h := by
    intro n hn
    have hn' : n < k := by rwa [hl] at hn
    have hprefix : h.take n = certPrefix j ω n := certPrefix_take j ω hn'.le
    have E : h[n] = (j,ω j n) := by simp [h,certPrefix,List.getElem_map,List.getElem_range]
    rw [hprefix,E]
    constructor
    · change (if (certPrefix j ω n).length < N ∧ certScore η a (certPrefix j ω n) < B
        then some j else none) = some j
      simp [certPrefix_length,certPrefix_stat,hn'.trans_le hk,nobefore n hn']
    · congr 1
      simp [streamCount,certPrefix,List.countP_map,Function.comp_def]
  have hHist (n : ℕ) (hn : n ≤ k) : T.hist () ω n = h.take n :=
    hist_eq_take_of_traceMatches T () ω h htrace n (by rwa [hl])
  have HF : T.hist () ω k = h := by rw [hHist k le_rfl,← hl,List.take_length]
  have hx : k < N → CertHit η a B (ω j) k := by
    intro H
    by_cases ht : ∃ n, CertHit η a B (ω j) n
    · have hN : Nat.find ht < N := by
        simpa [k,certCappedTime,ht, min_lt_iff] using H
      have hk' : k = Nat.find ht := by
        unfold k certCappedTime
        rw [dif_pos ht, min_eq_left hN.le]
      rw [hk']
      exact Nat.find_spec ht
    · simp [k,certCappedTime,ht] at H
  have hstop : T.next () (T.hist () ω k) = none := by
    rw [HF]
    change (if h.length < N ∧ certScore η a h < B then some j else none) = none
    rw [hl, if_neg]
    intro H
    exact (not_lt_of_ge (hx H.1).2) (by have H' := H.2; rwa [certPrefix_stat] at H')
  have hval : T.stopTime () ω = (k:ℕ∞) := by
    apply le_antisymm
    · exact iInf_le_of_le _ (iInf_le _ hstop)
    · apply le_iInf; intro n; apply le_iInf; intro ht
      exact_mod_cast Nat.le_of_not_gt (fun H => by
        rw [hHist n H.le,(htrace n (by rwa [hl])).1] at ht
        cases ht)
  have hlater (m : ℕ) : T.hist () ω (k+m) = T.hist () ω k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ]
      change (match T.next () (T.hist () ω (k+m)) with
        | none => T.hist () ω (k+m)
        | some z => T.hist () ω (k+m) ++
          [(z,ω z ((T.hist () ω (k+m)).countP (fun p => decide (p.1 = z))))]) =
        T.hist () ω k
      rw [ih,hstop]
  have hacc : T.accept () (T.hist () ω k) = true ↔ B ≤ oneStreamStat η a (ω j) k := by
    rw [HF]
    change decide (B ≤ certScore η a (certPrefix j ω k)) = true ↔ _
    rw [certPrefix_stat,decide_eq_true_eq]
  refine ⟨hval.trans (cert_cap_cast η a B (ω j) N),?_⟩
  rw [cert_time_le_iff]
  constructor
  · rintro ⟨n,hn,ha⟩
    have H : T.stopTime () ω ≤ (n:ℕ∞) := iInf_le_of_le _ (iInf_le _ hn)
    rw [hval] at H
    have hkn : k ≤ n := by exact_mod_cast H
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [hlater] at ha
    have hpass := hacc.mp ha
    have hk1 : 1 ≤ k := by
      by_contra hn
      have E : k = 0 := by omega
      rw [E] at hpass
      simp [oneStreamStat] at hpass
      linarith
    exact ⟨k,hk,hk1,hpass⟩
  · rintro ⟨n,hn,ht⟩
    have ex : ∃ t, CertHit η a B (ω j) t := ⟨n,ht⟩
    have H : Nat.find ex ≤ N := (Nat.find_min' ex ht).trans hn
    have E : k = Nat.find ex := by
      unfold k certCappedTime
      rw [dif_pos ex,min_eq_left H]
    exact ⟨k,hstop,hacc.mpr (E ▸ (Nat.find_spec ex).2)⟩

end MetricMinTest.Supplement

end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem certSingle_ready {ι : Type} [DecidableEq ι] (j : ι) (η a B : ℝ)
    (hB : 0 < B) (N : ℕ) : TraceReady (certSingle j η a B N) := by
  refine ⟨certSingle_borel j η a B N,?_,?_⟩
  · intro s ω
    cases s
    rw [(certSingle_physical j ω η a B hB N).1]
    exact ((min_le_right _ _).trans_lt (ENat.natCast_lt_top N)).ne
  · change IsProbabilityMeasure (Measure.dirac ())
    infer_instance

theorem cert_oneStreamTime_measurable (η a β : ℝ) :
    Measurable (fun xs : ℕ → ℝ => (oneStreamTime η a β xs : ℝ≥0∞)) := by
  classical
  simp only [oneStreamTime, ENat.toENNReal_iInf]
  apply Measurable.iInf
  intro n
  have he : (fun xs : ℕ → ℝ => ⨅ (_ : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n),
      ((n : ℕ∞) : ℝ≥0∞)) =
      (fun xs : ℕ → ℝ => if 1 ≤ n ∧ β ≤ oneStreamStat η a xs n then
        ((n : ℕ∞) : ℝ≥0∞) else ⊤) := by
    funext xs
    by_cases h : 1 ≤ n ∧ β ≤ oneStreamStat η a xs n <;> simp [h]
  rw [he]
  apply Measurable.ite _ measurable_const measurable_const
  have hh : Measurable (fun xs => oneStreamStat η a xs n) := by
    unfold oneStreamStat
    fun_prop
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const hh)

theorem certRow_law {ι : Type} (P : Instance ι) (j : ι) :
    ((Measure.dirac ()).prod (streamLaw P)).map (fun p : Unit × Tape ι => p.2 j) =
      Measure.infinitePi (fun _ : ℕ => P.law j) := by
  change ((Measure.dirac ()).prod (streamLaw P)).map
    ((fun ω : Tape ι => ω j) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod]
  rw [show (Measure.dirac () : Measure Unit) Set.univ = 1 from measure_univ,one_smul]
  exact Measure.infinitePi_map_eval (fun i : ι =>
    Measure.infinitePi (fun _ : ℕ => P.law i)) j

theorem certSingle_law_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (η a β : ℝ) (hη : 0 < η) (ha : -1 ≤ a) (hβ : 0 < β) (N : ℕ)
    (hcap : 128*β ≤ (N:ℝ)*η^2) :
    let T := certSingle j η a (4*β) N
    TraceReady T ∧
    (∀ P : Instance ι, P.mean j ≤ a → voteMass P T true ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (∀ P : Instance ι, a+η ≤ P.mean j → voteMass P T false ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (∀ P : Instance ι, a+η ≤ P.mean j → stageCost P T ≤ ENNReal.ofReal (8*(β+η/2)/(η^2))) := by
  intro T
  have hB : 0 < 4*β := by positivity
  have hT : TraceReady T := certSingle_ready j η a _ hB N
  let row (p : T.Ξ × Tape ι) := p.2 j
  have hr : Measurable row := (measurable_pi_apply j).comp measurable_snd
  have hmap (P : Instance ι) : (T.μξ.prod (streamLaw P)).map row =
      Measure.infinitePi (fun _ : ℕ => P.law j) := certRow_law P j
  have hacc (p : T.Ξ × Tape ι) : T.Accepts p.1 p.2 ↔
      oneStreamTime η a (4*β) (row p) ≤ (N:ℕ∞) := by
    rcases p with ⟨⟨⟩,ω⟩
    exact (certSingle_physical j ω η a _ hB N).2
  have hs : Measurable (fun xs : ℕ → ℝ => (oneStreamTime η a (4*β) xs : ENNReal)) :=
    cert_oneStreamTime_measurable η a (4*β)
  have he : MeasurableSet {xs | oneStreamTime η a (4*β) xs ≤ (N:ℕ∞)} := by
    simpa only [ENat.toENNReal_le] using (measurableSet_le hs
      (measurable_const (a:=((N:ℕ∞):ENNReal))))
  have hfail : MeasurableSet {xs | (N:ℕ∞) < oneStreamTime η a (4*β) xs} := by
    have H := he.compl
    simpa only [Set.compl_ofPred,not_le] using H
  refine ⟨hT,?_,?_,?_⟩
  · intro P hn
    rw [voteMass_iff_accept P T hT]
    have H : {p : T.Ξ × Tape ι | T.Accepts p.1 p.2} =
        row ⁻¹' {xs | oneStreamTime η a (4*β) xs ≤ (N:ℕ∞)} := by
      ext p; exact hacc p
    rw [H,← Measure.map_apply hr he,hmap]
    exact (certificate_axial_probability P j a η β ha hη hβ N).1 hn
  · intro P hp
    rw [voteMass_iff_reject P T hT]
    have H : {p : T.Ξ × Tape ι | ¬ T.Accepts p.1 p.2} =
        row ⁻¹' {xs | (N:ℕ∞) < oneStreamTime η a (4*β) xs} := by
      ext p
      change ¬ T.Accepts p.1 p.2 ↔ (N:ℕ∞) < oneStreamTime η a (4*β) (row p)
      rw [hacc,not_le]
    rw [H,← Measure.map_apply hr hfail,hmap]
    exact (certificate_axial_probability P j a η β ha hη hβ N).2.1 hp hcap
  · intro P hp
    let F (xs : ℕ → ℝ) : ENNReal := (min (oneStreamTime η a (4*β) xs) (N:ℕ∞):ℕ∞)
    have hF : Measurable F := by
      simp only [F,ENat.toENNReal_min]
      exact hs.min measurable_const
    have H (p : T.Ξ × Tape ι) : (T.stopTime p.1 p.2 : ENNReal) = F (row p) := by
      rcases p with ⟨⟨⟩,ω⟩
      exact congrArg ENat.toENNReal (certSingle_physical j ω η a _ hB N).1
    unfold stageCost
    simp_rw [H]
    rw [← lintegral_map hF hr,hmap]
    exact (certificate_axial_probability P j a η β ha hη hβ N).2.2 hp

end MetricMinTest.Supplement

end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem cert_retry_parameters (i : ℕ) :
    let β := ((i:ℝ)+5)*Real.log 2
    0 < β ∧ β ≤ (i:ℝ)+5 ∧ Real.exp (-β) = regionalRetryError i ∧
      Real.exp (-β) ≤ 1/32 := by
  intro β
  have H := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have HB : β ≤ (i:ℝ)+5 := by
    have H2 : Real.log 2 ≤ 1 := by
      have H' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    dsimp [β]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H2 (by positivity : 0 ≤ (i:ℝ)+5)
  have E : Real.exp (-β) = regionalRetryError i := by
    unfold β regionalRetryError
    rw [show -(((i:ℝ)+5)*Real.log 2) = -((i:ℝ)*Real.log 2)+ -(5*Real.log 2) by ring,
      Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_nat_mul,
      show (5:ℝ)*Real.log 2 = (5:ℕ)*Real.log 2 by norm_num,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),← inv_pow]
    norm_num
    ring
  have hErr : regionalRetryError i ≤ 1/32 := by
    unfold regionalRetryError
    have H := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=i)
    linarith
  exact ⟨by dsimp [β]; positivity,HB,E,E.le.trans hErr⟩

theorem cert_retry_stage {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (a η : ℝ)
    (ha : -1 ≤ a) (hη : η ∈ Set.Ioc (0:ℝ) 2) (n : ℕ) :
    ∃ T : Tester ι, TraceReady T ∧
      (∀ P : Instance ι, P.mean j ≤ a → voteMass P T true ≤ ENNReal.ofReal (1/16)) ∧
      (∀ P : Instance ι, a+η ≤ P.mean j → voteMass P T false ≤ ENNReal.ofReal ((1/32)^n)) ∧
      (∀ P : Instance ι, a+η ≤ P.mean j → stageCost P T ≤ ENNReal.ofReal (58*(η^2)⁻¹)) := by
  let β (i : ℕ) : ℝ := ((i:ℝ)+5)*Real.log 2
  let N (i : ℕ) : ℕ := ⌈128*β i*(η^2)⁻¹⌉₊
  let U (i : ℕ) := certSingle j η a (4*β i) (N i)
  have hN (i : ℕ) : 128*β i ≤ (N i:ℝ)*η^2 := by
    have H := mul_le_mul_of_nonneg_right (Nat.le_ceil (128*β i*(η^2)⁻¹)) (sq_nonneg η)
    change 128*β i*(η^2)⁻¹*η^2 ≤ (N i:ℝ)*η^2 at H
    simpa [mul_assoc,hη.1.ne'] using H
  have hU (i : ℕ) := certSingle_law_bounds j η a (β i) hη.1 ha
    (cert_retry_parameters i).1 (N i) (hN i)
  have hUT (i : ℕ) : TraceReady (U i) := (hU i).1
  refine ⟨_,seriesTester_ready false _ (retryList_ready U hUT 0 n),?_,?_,?_⟩
  · intro P hn
    have H (i : ℕ) : voteMass P (U i) true ≤ ENNReal.ofReal (regionalRetryError i) := by
      rw [← (cert_retry_parameters i).2.2.1]
      exact (hU i).2.1 P hn
    simpa using retryList_bad_accept U hUT 0 n P H
  · intro P hp
    exact retryList_reject U hUT 0 n P fun i =>
      ((hU i).2.2.1 P hp).trans (ENNReal.ofReal_le_ofReal (cert_retry_parameters i).2.2.2)
  · intro P hp
    have H (i : ℕ) : stageCost P (U i) ≤ ENNReal.ofReal ((54+11*(i:ℝ))*(η^2)⁻¹) := by
      refine ((hU i).2.2.2 P hp).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sq_nonneg η))
      have Hi := (cert_retry_parameters i).2.1
      change β i ≤ (i:ℝ)+5 at Hi
      have hI : 0 ≤ (i:ℝ) := by positivity
      linarith [hη.2]
    have K (i : ℕ) : voteMass P (U i) false ≤ ENNReal.ofReal (1/32) :=
      ((hU i).2.2.1 P hp).trans (ENNReal.ofReal_le_ofReal (cert_retry_parameters i).2.2.2)
    simpa using retryList_mean U hUT 0 n P ((η^2)⁻¹) (inv_nonneg.mpr (sq_nonneg η)) K H

theorem cert_base_of_cover {C X : Type} [Fintype C] [DecidableEq C]
    (inst : X → Instance C) (Ppos Pneg : Set X) (a η : C → ℝ)
    (ha : ∀ c, a c ∈ Set.Icc (-1:ℝ) 1) (hη : ∀ c, η c ∈ Set.Ioc (0:ℝ) 2)
    (hgap : ∀ x ∈ Ppos, ∀ c, a c + η c ≤ (inst x).mean c)
    (y : C → ℝ) (hy : IsCertCover inst Pneg a y) :
    ∃ T : Tester C, TraceReady T ∧
      (∀ P ∈ inst '' Pneg, voteMass P T true ≤ ENNReal.ofReal (Real.exp (-3)+1/16)) ∧
      (∀ P ∈ inst '' Ppos, voteMass P T false ≤ ENNReal.ofReal (1/128)) ∧
      (∀ P ∈ inst '' Ppos, stageCost P T ≤ ENNReal.ofReal (174*certCoverCost η y)) := by
  classical
  obtain ⟨n,hn⟩ := regional_retry_depth (Fintype.card C)
  have H (j : C) := cert_retry_stage j (a j) (η j) (ha j).1 (hη j) n
  choose T hT hnT hpT hcT using H
  refine ⟨regionalSelectedTester T y,regionalSelectedTester_ready T y hy.1 hT,?_,?_,?_⟩
  · rintro P ⟨x,hx,rfl⟩
    let bad := Finset.univ.filter (fun j => (inst x).mean j ≤ a j)
    exact regionalSelectedTester_bad_accept T y hy.1 hT (inst x) bad (hy.2 x hx)
      (fun j hj => hnT j _ (Finset.mem_filter.mp hj).2)
  · rintro P ⟨x,hx,rfl⟩
    refine (regionalSelectedTester_reject T y hy.1 hT (inst x) _ 
      (fun j => hpT j _ (hgap x hx j))).trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn
  · rintro P ⟨x,hx,rfl⟩
    exact regionalSelectedTester_mean T y (fun j => (η j ^2)⁻¹) hy.1
      (fun j => inv_nonneg.mpr (sq_nonneg _)) hT (inst x) (fun j => hcT j _ (hgap x hx j))

end MetricMinTest.Supplement

end

open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem exp_two_fifths_le_three_halves : Real.exp (2/5 : ℝ) ≤ 3/2 := by
  refine (Real.exp_bound' (x := (2/5 : ℝ)) (by norm_num) (by norm_num)
    (n := 7) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cover_weighted_power (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    let L := Real.log (1/δ)
    let M := ⌈(5/2)*L⌉₊
    (ENNReal.ofReal (2/3))^M ≤ ENNReal.ofReal δ ∧ (4/3:ℝ) ≤ L := by
  intro L M
  have hL : (4/3:ℝ) ≤ L := (d3_probability_rounding δ hδ).2.2
  have hδeq : Real.exp (-L) = δ := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  refine ⟨?_,hL⟩
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2/3)]
  apply ENNReal.ofReal_le_ofReal
  have he : (2/3 : ℝ) ≤ Real.exp (-(2/5:ℝ)) := by
    rw [Real.exp_neg,show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).2 exp_two_fifths_le_three_halves
  have hm : (5/2)*L ≤ (M:ℝ) := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(2/5:ℝ))^M := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp ((M:ℝ)*(-(2/5:ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := hδeq

theorem twoLaw_instance_ext {ι : Type} (P Q : Instance ι) (h : ∀ i, P.law i = Q.law i) : P = Q := by
  cases P with
  | mk p hp hs =>
    cases Q with
    | mk q hq ht =>
      change ∀ i, p i = q i at h
      cases funext h
      rfl


end MetricMinTest.Supplement
section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem certificate_direct_probability {ι : Type} (P : Instance ι) (j : ι)
    (a η β : ℝ) (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let μ := Measure.infinitePi (fun _ : ℕ => P.law j)
    (P.mean j ≤ a →
      μ {xs | oneStreamTime η a β xs ≤ (N : ℕ∞)} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a+η ≤ P.mean j → max (4*β) (32*Real.log (1/ε)) ≤ (N:ℝ)*η^2 →
      μ {xs | (N : ℕ∞) < oneStreamTime η a β xs} ≤ ENNReal.ofReal ε) ∧
    (a+η ≤ P.mean j →
      (∫⁻ xs, ((min (oneStreamTime η a β xs) (N : ℕ∞) : ℕ∞) : ENNReal) ∂μ) ≤
        ENNReal.ofReal (2*(β+η)/(η^2))) := by
  intro μ
  let X (t : ℕ) (xs : ℕ → ℝ) := xs t
  have hm (t : ℕ) : Measurable (X t) := measurable_pi_apply t
  have H (t : ℕ) : μ.map (X t) = P.law j := Measure.infinitePi_map_eval _ t
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P.law j) (X := fun _ x => x) (fun _ => measurable_id)
  have hX (t : ℕ) : ∀ᵐ xs ∂μ, X t xs ∈ Set.Icc (-1:ℝ) 1 := by
    rw [ae_iff]
    change μ ((X t) ⁻¹' (Set.Icc (-1:ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply (hm t) measurableSet_Icc.compl,H t]
    exact P.support j
  have hmean (t : ℕ) : ∫ xs, X t xs ∂μ = P.mean j := by
    have H' := integral_map (μ := μ) (hm t).aemeasurable
      (f := fun x : ℝ => x) (measurable_id.aestronglyMeasurable)
    rw [H t] at H'
    exact H'.symm
  have hh := lemma_A_1 μ X hm hind hX (P.mean j) hmean a η β ha hη hβ
  exact ⟨fun hn => hh.1 hn N,fun hg hcap => hh.2.1 hg N ε hε hcap,fun hg => hh.2.2.1 hg N⟩

theorem certDirect_law_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (η a β : ℝ) (hη : 0 < η) (ha : 0 ≤ a) (hβ : 0 < β) (N : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hcap : max (4*β) (32*Real.log (1/ε)) ≤ (N:ℝ)*η^2) :
    let T := certSingle j η a β N
    TraceReady T ∧
    (∀ P : Instance ι, P.mean j ≤ a → voteMass P T true ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (∀ P : Instance ι, a+η ≤ P.mean j → voteMass P T false ≤ ENNReal.ofReal ε) ∧
    (∀ P : Instance ι, a+η ≤ P.mean j → stageCost P T ≤ ENNReal.ofReal (2*(β+η)/(η^2))) := by
  intro T
  have hB : 0 < β := hβ
  have hT : TraceReady T := certSingle_ready j η a _ hB N
  let row (p : T.Ξ × Tape ι) := p.2 j
  have hr : Measurable row := (measurable_pi_apply j).comp measurable_snd
  have hmap (P : Instance ι) : (T.μξ.prod (streamLaw P)).map row =
      Measure.infinitePi (fun _ : ℕ => P.law j) := certRow_law P j
  have hacc (p : T.Ξ × Tape ι) : T.Accepts p.1 p.2 ↔
      oneStreamTime η a β (row p) ≤ (N:ℕ∞) := by
    rcases p with ⟨⟨⟩,ω⟩
    exact (certSingle_physical j ω η a _ hB N).2
  have hs : Measurable (fun xs : ℕ → ℝ => (oneStreamTime η a β xs : ENNReal)) :=
    cert_oneStreamTime_measurable η a β
  have he : MeasurableSet {xs | oneStreamTime η a β xs ≤ (N:ℕ∞)} := by
    simpa only [ENat.toENNReal_le] using (measurableSet_le hs
      (measurable_const (a:=((N:ℕ∞):ENNReal))))
  have hfail : MeasurableSet {xs | (N:ℕ∞) < oneStreamTime η a β xs} := by
    have H := he.compl
    simpa only [Set.compl_ofPred,not_le] using H
  refine ⟨hT,?_,?_,?_⟩
  · intro P hn
    rw [voteMass_iff_accept P T hT]
    have H : {p : T.Ξ × Tape ι | T.Accepts p.1 p.2} =
        row ⁻¹' {xs | oneStreamTime η a β xs ≤ (N:ℕ∞)} := by
      ext p; exact hacc p
    rw [H,← Measure.map_apply hr he,hmap]
    exact (certificate_direct_probability P j a η β ha hη hβ N ε hε).1 hn
  · intro P hp
    rw [voteMass_iff_reject P T hT]
    have H : {p : T.Ξ × Tape ι | ¬ T.Accepts p.1 p.2} =
        row ⁻¹' {xs | (N:ℕ∞) < oneStreamTime η a β xs} := by
      ext p
      change ¬ T.Accepts p.1 p.2 ↔ (N:ℕ∞) < oneStreamTime η a β (row p)
      rw [hacc,not_le]
    rw [H,← Measure.map_apply hr hfail,hmap]
    exact (certificate_direct_probability P j a η β ha hη hβ N ε hε).2.1 hp hcap
  · intro P hp
    let F (xs : ℕ → ℝ) : ENNReal := (min (oneStreamTime η a β xs) (N:ℕ∞):ℕ∞)
    have hF : Measurable F := by
      simp only [F,ENat.toENNReal_min]
      exact hs.min measurable_const
    have H (p : T.Ξ × Tape ι) : (T.stopTime p.1 p.2 : ENNReal) = F (row p) := by
      rcases p with ⟨⟨⟩,ω⟩
      exact congrArg ENat.toENNReal (certSingle_physical j ω η a _ hB N).1
    unfold stageCost
    simp_rw [H]
    rw [← lintegral_map hF hr,hmap]
    exact (certificate_direct_probability P j a η β ha hη hβ N ε hε).2.2 hp


end MetricMinTest.Supplement

end

section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

noncomputable def thresholdSeriesCost {ι : Type} (cov : List (ι × ℝ × ℝ)) : ℝ :=
  (cov.map (fun q => ((q.2.2)^2)⁻¹)).sum

noncomputable def thresholdSeriesTester {ι : Type} (β : ℝ) (cov : List (ι × ℝ × ℝ)) : Tester ι :=
  seriesTester true (cov.map fun q => certSingle q.1 (q.2.2) q.2.1 β
    ⌈32*((q.2.2)^2)⁻¹*(β+Real.log (cov.length:ℝ))⌉₊)

theorem thresholdSeries_prob_cost {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (β G : ℝ) (hβ : 0 < β) (hG : 0 ≤ G)
    (cov : List (ι × ℝ × ℝ)) (hcov : cov ≠ [])
    (hr : ∀ q ∈ cov, 0 ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ G)
    (cls neg pos : Set (Instance ι))
    (hbad : ∀ P ∈ cls, P ∈ neg → ∃ q ∈ cov, P.mean q.1 ≤ q.2.1)
    (hgood : ∀ P ∈ cls, P ∈ pos → ∀ q ∈ cov, q.2.1+q.2.2 ≤ P.mean q.1) :
    let T := thresholdSeriesTester β cov
    TraceReady T ∧
    (∀ P ∈ cls, P ∈ neg → voteMass P T true ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (∀ P ∈ cls, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (∀ P ∈ cls, P ∈ pos →
      stageCost P T ≤ ENNReal.ofReal (2*(β+G)*thresholdSeriesCost cov)) := by
  classical
  intro T
  let m := cov.length
  have hm : 0 < m := List.length_pos_iff.mpr hcov
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let ε := Real.exp (-β)/(m:ℝ)
  have he : 0 < ε := div_pos (Real.exp_pos _) hmR
  have hlog : Real.log (1/ε) = β+Real.log (m:ℝ) := by
    dsimp [ε]
    rw [one_div_div,Real.log_div hmR.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  let Tq (q : ι × ℝ × ℝ) := certSingle q.1 (q.2.2) q.2.1 β
    ⌈32*((q.2.2)^2)⁻¹*(β+Real.log (m:ℝ))⌉₊
  let ts := cov.map Tq
  have hstage (q : ι × ℝ × ℝ) (hq : q ∈ cov) :
      TraceReady (Tq q) ∧
      (∀ P : Instance ι, P.mean q.1 ≤ q.2.1 → voteMass P (Tq q) true ≤ ENNReal.ofReal (Real.exp (-β))) ∧
      (∀ P : Instance ι, q.2.1+q.2.2 ≤ P.mean q.1 → voteMass P (Tq q) false ≤ ENNReal.ofReal ε) ∧
      (∀ P : Instance ι, q.2.1+q.2.2 ≤ P.mean q.1 →
        stageCost P (Tq q) ≤ ENNReal.ofReal (2*(β+G)*((q.2.2)^2)⁻¹)) := by
    obtain ⟨h0,h1,h2⟩ := hr q hq
    let a := q.2.2
    have ha : 0 < a := h1
    let N := ⌈32*(a^2)⁻¹*(β+Real.log (m:ℝ))⌉₊
    have hN : 32*(β+Real.log (m:ℝ)) ≤ (N:ℝ)*a^2 := by
      have K := mul_le_mul_of_nonneg_right (Nat.le_ceil (32*(a^2)⁻¹*(β+Real.log (m:ℝ)))) (sq_nonneg a)
      change 32*(a^2)⁻¹*(β+Real.log (m:ℝ))*a^2 ≤ (N:ℝ)*a^2 at K
      calc
        _ = 32*(a^2)⁻¹*(β+Real.log (m:ℝ))*a^2 := by field_simp [ha.ne']
        _ ≤ _ := K
    have hN' : max (4*β) (32*Real.log (1/ε)) ≤ (N:ℝ)*a^2 := by
      rw [hlog]
      exact max_le (by linarith [Real.log_nonneg hm1]) hN
    obtain ⟨ht,hbad,hgood,hmean⟩ :=
      certDirect_law_bounds q.1 a q.2.1 β ha h0 hβ N ε he hN'
    refine ⟨ht,hbad,fun P hp => hgood P (by dsimp [a]; linarith),?_⟩
    intro P hp
    refine (hmean P (by dsimp [a]; linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (inv_nonneg.mpr (sq_nonneg _))
  have hts : ∀ t ∈ ts, TraceReady t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 ht
    exact (hstage q hq).1
  refine ⟨seriesTester_ready true _ hts,?_,?_,?_⟩
  · intro P hP hn
    obtain ⟨q,hq,hbad⟩ := hbad P hP hn
    change voteMass P (seriesTester true ts) true ≤ _
    rw [seriesTester_voteMass _ _ _ _ hts]
    exact (seriesMass_le_each true ts P hts (Tq q) (List.mem_map.2 ⟨q,hq,rfl⟩)).trans
      ((hstage q hq).2.1 P hbad)
  · intro P hP hp
    change voteMass P (seriesTester true ts) false ≤ _
    rw [seriesTester_voteMass _ _ _ _ hts]
    refine (seriesMass_exit_le_sum true ts P hts).trans ?_
    have H (q : ι × ℝ × ℝ) (hq : q ∈ cov) : voteMass P (Tq q) false ≤ ENNReal.ofReal ε :=
      (hstage q hq).2.2.1 P (hgood P hP hp q hq)
    have S : (ts.map (fun R => voteMass P R false)).sum ≤ (m:ENNReal)*ENNReal.ofReal ε := by
      simp only [ts,List.map_map,Function.comp_def]
      have S' (c : List (ι × ℝ × ℝ)) (hc : ∀ q ∈ c, q ∈ cov) :
          (c.map (fun q => voteMass P (Tq q) false)).sum ≤ (c.length:ENNReal)*ENNReal.ofReal ε := by
        induction c with
        | nil => simp
        | cons q c ih =>
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
          rw [add_comm]
          exact add_le_add (ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))) (H q (hc q (by simp)))
      exact S' cov (fun _ H => H)
    refine S.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [ε]
    rw [mul_comm,div_mul_cancel₀ _ hmR.ne']

  · intro P hP hp
    change stageCost P (seriesTester true ts) ≤ _
    rw [seriesTester_cost _ _ _ hts]
    refine (seriesCost_le_sum true ts P hts).trans ?_
    simp only [ts,List.map_map,Function.comp_def]
    let B := 2*(β+G)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsum (c : List (ι × ℝ × ℝ)) : 0 ≤ thresholdSeriesCost c := by
      unfold thresholdSeriesCost
      apply List.sum_nonneg
      intro x hx
      obtain ⟨q,_,rfl⟩ := List.mem_map.1 hx
      exact inv_nonneg.mpr (sq_nonneg _)
    have H (c : List (ι × ℝ × ℝ)) (hc : ∀ q ∈ c, q ∈ cov) :
        (c.map (fun q => stageCost P (Tq q))).sum ≤ ENNReal.ofReal (B*thresholdSeriesCost c) := by
      induction c with
      | nil => simp [thresholdSeriesCost]
      | cons q c ih =>
        simp only [List.map_cons,List.sum_cons,thresholdSeriesCost,mul_add]
        change _ ≤ ENNReal.ofReal (B*((q.2.2)^2)⁻¹ + B*thresholdSeriesCost c)
        rw [ENNReal.ofReal_add (mul_nonneg hB (inv_nonneg.mpr (sq_nonneg (q.2.2))))
          (mul_nonneg hB (hsum c))]
        exact add_le_add ((hstage q (hc q (by simp))).2.2.2 P (hgood P hP hp q (hc q (by simp))))
          (ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)))
    exact H cov (fun _ H => H)

end MetricMinTest.Supplement

end

section
set_option autoImplicit false
section
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

def binaryMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
noncomputable def binaryRatio (p q : ℝ) (b : Bool) : ℝ := binaryMass q b / binaryMass p b

theorem single_binary_likelihood_product {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (q r : ℝ) :
    (∑ b : Bool, binaryMass p b * binaryRatio p q b * binaryRatio p r b) =
      1+(q-p)*(r-p)/(p*(1-p)) := by
  rw [Fintype.sum_bool]
  simp [binaryMass,binaryRatio]
  field_simp [hp.ne', (sub_pos.mpr hp1).ne'] <;> ring

def productBinaryMass {ι : Type} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, binaryMass (p i) (x i)

noncomputable def productBinaryRatio {ι : Type} [Fintype ι] (p q : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, binaryRatio (p i) (q i) (x i)

/-- The cross moment of two likelihood ratios for any fixed finite vector of observations. -/
theorem finite_binary_likelihood_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (p q r : ι → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    (∑ x : ι → Bool, productBinaryMass p x * productBinaryRatio p q x * productBinaryRatio p r x) =
      ∏ i, (1+(q i-p i)*(r i-p i)/(p i*(1-p i))) := by
  classical
  simp only [productBinaryMass,productBinaryRatio,←Finset.prod_mul_distrib]
  calc
    _ = ∏ i, ∑ b : Bool, binaryMass (p i) b *
        binaryRatio (p i) (q i) b * binaryRatio (p i) (r i) b := by
      simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
        (fun i b => binaryMass (p i) b * binaryRatio (p i) (q i) b * binaryRatio (p i) (r i) b)
    _ = _ := Finset.prod_congr rfl fun i _ =>
      single_binary_likelihood_product (hp i) (hp1 i) (q i) (r i)

/-- For alternatives on the same side of each null mean, the product admits an exponential upper bound. -/
theorem finite_binary_likelihood_product_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (p q r : ι → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hqr : ∀ i, 0 ≤ (q i-p i)*(r i-p i)) :
    (∑ x : ι → Bool, productBinaryMass p x * productBinaryRatio p q x * productBinaryRatio p r x) ≤
      Real.exp (∑ i, (q i-p i)*(r i-p i)/(p i*(1-p i))) := by
  rw [finite_binary_likelihood_product p q r hp hp1,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    have H := div_nonneg (hqr i) (mul_nonneg (hp i).le (sub_nonneg.mpr (hp1 i).le))
    linarith
  · intro i _
    simpa [add_comm] using Real.add_one_le_exp ((q i-p i)*(r i-p i)/(p i*(1-p i)))

theorem mixture_likelihood_cross {I X : Type} [Fintype I] [Fintype X]
    (P : X → ℝ) (w : I → ℝ) (L : I → X → ℝ) :
    (∑ x, P x * (∑ i, w i*L i x)^2) =
      ∑ i, ∑ j, w i*w j * ∑ x, P x*L i x*L j x := by
  classical
  simp only [pow_two]
  calc
    _ = ∑ x, ∑ i, ∑ j, (P x*(w i*L i x))*(w j*L j x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [←mul_assoc]
      have E : P x * (∑ i, w i*L i x) = ∑ i, P x*(w i*L i x) := Finset.mul_sum _ _ _
      rw [E,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ j, ∑ x, (P x*(w i*L i x))*(w j*L j x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

end MetricMinTest
end


section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem product_mass_sums_one {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    (∑ obs : I → Bool, productBinaryMass p obs) = 1 := by
  calc
    _ = ∏ i, ∑ b : Bool, binaryMass (p i) b := by
      simpa only [productBinaryMass,Fintype.piFinset_univ] using
        Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i b => binaryMass (p i) b)
    _ = _ := by
      have E (i : I) : (∑ b : Bool, binaryMass (p i) b)=1 := by
        rw [Fintype.sum_bool]
        simp [binaryMass]
      simp_rw [E,Finset.prod_const_one]

theorem product_mass_nonneg {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (obs : I → Bool) : 0 ≤ productBinaryMass p obs := by
  apply Finset.prod_nonneg
  intro i _
  cases E : obs i
  · simpa [binaryMass,E] using sub_nonneg.mpr (hp i).2
  · simpa [binaryMass,E] using (hp i).1

theorem product_mass_mul_ratio {I : Type} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (obs : I → Bool) :
    productBinaryMass p obs * productBinaryRatio p q obs = productBinaryMass q obs := by
  simp only [productBinaryMass,productBinaryRatio,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold binaryRatio
  have B : 0 < binaryMass (p i) (obs i) := by
    cases E : obs i
    · simpa [binaryMass,E] using sub_pos.mpr (hp i).2
    · simpa [binaryMass,E] using (hp i).1
  field_simp [B.ne']

theorem weighted_centered_square {X : Type} [Fintype X] (P L : X → ℝ)
    (hn : ∑ x, P x = 1) (hL : ∑ x, P x*L x = 1) :
    (∑ x, P x*(1-L x)^2) = (∑ x, P x*(L x)^2)-1 := by
  calc
    _ = ∑ x, (P x - 2*(P x*L x) + P x*(L x)^2) :=
      Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hn,hL]; ring

/-- If the mixture likelihood's second moment is at most 13/9, it
decreases the expectation of any [0,1]-valued test by at most 1/3. -/
theorem finite_test_loss {X : Type} [Fintype X] (P L f : X → ℝ)
    (hp : ∀ x, 0 ≤ P x) (hn : ∑ x, P x = 1) (hL : ∑ x, P x*L x = 1)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (h2 : ∑ x, P x*(L x)^2 ≤ 13/9) :
    (∑ x, P x*f x) - (∑ x, P x*L x*f x) ≤ 1/3 := by
  have sq : (∑ x, P x*(1-L x)^2) ≤ 4/9 := by
    rw [weighted_centered_square P L hn hL]
    linarith
  have quad (v : ℝ) : |v| ≤ 1/3+(3/4)*v^2 := by
    nlinarith [sq_nonneg (|v|-2/3), sq_abs v]
  have H : (∑ x, P x*|1-L x|) ≤ 2/3 := by
    calc
      _ ≤ ∑ x, ((1/3)*P x+(3/4)*(P x*(1-L x)^2)) := by
        apply Finset.sum_le_sum
        intro x _
        have J := mul_le_mul_of_nonneg_left (quad (1-L x)) (hp x)
        exact J.trans_eq (by ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hn]
        linarith
  have absB (x : X) : (1-L x)*(2*f x-1) ≤ |1-L x| := by
    have X : |2*f x-1| ≤ 1 := abs_le.2 ⟨by linarith [(hf x).1],by linarith [(hf x).2]⟩
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) X)
  have D : ∑ x, P x*((1-L x)*(2*f x-1)) ≤ 2/3 :=
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (absB x) (hp x)).trans H
  have E : (∑ x, P x*((1-L x)*(2*f x-1))) =
      2*((∑ x, P x*f x)-(∑ x, P x*L x*f x)) := by
    calc
      _ = ∑ x, (2*(P x*f x)-2*(P x*L x*f x) - P x + P x*L x) :=
        Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
          ←Finset.mul_sum, ←Finset.mul_sum,hn,hL]
        ring
  linarith

end MetricMinTest
end


namespace MetricMinTest
abbrev Observations {V : Type} (n : V → ℕ) := (i : V) × Fin (n i)
end MetricMinTest

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem finite_variational_lower {X : Type} [Fintype X] [Nonempty X] (P Q f : X → ℝ)
    (hp : ∀ x, 0 < P x) (hq : ∀ x, 0 < Q x) (hP : ∑ x, P x=1) :
    (∑ x, P x*f x) - Real.log (∑ x, Q x*Real.exp (f x)) ≤
      ∑ x, P x*Real.log (P x/Q x) := by
  let R := ∑ x, Q x*Real.exp (f x)
  have Rp : 0 < R := Finset.sum_pos (fun x _ => mul_pos (hq x) (Real.exp_pos _)) Finset.univ_nonempty
  have E (x : X) :
      P x*f x-P x*Real.log (P x/Q x)-P x*Real.log R ≤ (Q x*Real.exp (f x))/R-P x := by
    let a := Q x*Real.exp (f x)/(R*P x)
    have ap : 0 < a := div_pos (mul_pos (hq x) (Real.exp_pos _)) (mul_pos Rp (hp x))
    have L := Real.log_le_sub_one_of_pos ap
    have H := mul_le_mul_of_nonneg_left L (hp x).le
    have F : Real.log a = f x - Real.log (P x/Q x)-Real.log R := by
      unfold a
      rw [Real.log_div (mul_ne_zero (hq x).ne' (Real.exp_ne_zero _)) (mul_ne_zero Rp.ne' (hp x).ne'),
        Real.log_mul (hq x).ne' (Real.exp_ne_zero _),Real.log_mul Rp.ne' (hp x).ne',
        Real.log_exp,Real.log_div (hp x).ne' (hq x).ne']
      ring
    rw [F] at H
    have A : P x*(a-1) = (Q x*Real.exp (f x))/R-P x := by
      unfold a
      field_simp [Rp.ne',(hp x).ne']
    rw [A] at H
    linarith only [H]
  have S := Finset.sum_le_sum (s := Finset.univ) (fun x _ => E x)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hP,one_mul,
    Finset.sum_sub_distrib,←Finset.sum_div,hP] at S
  change _ ≤ R/R-1 at S
  rw [div_self Rp.ne'] at S
  linarith

noncomputable def bitKL (p q : ℝ) : ℝ :=
  ∑ b : Bool, binaryMass p b * Real.log (binaryMass p b / binaryMass q b)

theorem binary_mass_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (b : Bool) : 0 < binaryMass p b := by
  cases b <;> simp [binaryMass,hp.1,sub_pos.mpr hp.2]

theorem bitKL_chi_upper {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    bitKL p q ≤ (p-q)^2/(q*(1-q)) := by
  unfold bitKL
  rw [Fintype.sum_bool]
  simp only [binaryMass,if_true,Bool.false_eq_true,if_false]
  have X := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp.1 hq.1)) hp.1.le
  have Y := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))) (sub_nonneg.mpr hp.2.le)
  calc
    _ ≤ p*(p/q-1)+(1-p)*((1-p)/(1-q)-1) := add_le_add X Y
    _ = _ := by field_simp [hq.1.ne',(sub_pos.mpr hq.2).ne'] <;> ring

theorem mean_bit_at_slot {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (j : I) (F : Bool → ℝ) :
    (∑ obs : I → Bool, productBinaryMass p obs * F (obs j)) =
      ∑ b : Bool, binaryMass (p j) b*F b := by
  let W (i : I) (b : Bool) := if i=j then F b else 1
  have E (obs : I → Bool) : (∏ i, W i (obs i))=F (obs j) := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [W]
    · intro i _ h
      simp [W,h]
  calc
    _ = ∑ obs : I → Bool, ∏ i, binaryMass (p i) (obs i)*W i (obs i) := by
      apply Finset.sum_congr rfl
      intro obs _
      rw [Finset.prod_mul_distrib,E]
      rfl
    _ = ∏ i, ∑ b : Bool, binaryMass (p i) b*W i b := by
      simpa only [Fintype.piFinset_univ] using
        Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i b => binaryMass (p i) b*W i b)
    _ = _ := by
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [W]
      · intro i _ h
        rw [Fintype.sum_bool]
        simp [W,h,binaryMass]

theorem finite_product_KL {I : Type} [Fintype I] [DecidableEq I] (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i, q i ∈ Ioo (0:ℝ) 1) :
    (∑ obs : I → Bool, productBinaryMass p obs * Real.log (productBinaryMass p obs/productBinaryMass q obs)) =
      ∑ i, bitKL (p i) (q i) := by
  have R (obs : I → Bool) :
      Real.log (productBinaryMass p obs/productBinaryMass q obs) =
        ∑ i, Real.log (binaryMass (p i) (obs i)/binaryMass (q i) (obs i)) := by
    unfold productBinaryMass
    rw [←Finset.prod_div_distrib,Real.log_prod]
    intro i _
    exact (div_pos (binary_mass_pos (hp i) _) (binary_mass_pos (hq i) _)).ne'
  simp_rw [R,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact mean_bit_at_slot p i (fun b => Real.log (binaryMass (p i) b / binaryMass (q i) b))

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

def Tree (ι : Type) : ℕ → Type
  | 0 => Bool
  | n+1 => Bool ⊕ ι × (Bool → Tree ι n)

instance {ι : Type} [Fintype ι] (n : ℕ) : Fintype (Tree ι n) := by
  induction n with
  | zero => change Fintype Bool; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (Bool ⊕ ι × (Bool → Tree ι n))
    infer_instance

abbrev Path (n : ℕ) := Fin n → Bool

def bitHead {n : ℕ} (a : Path (n+1)) : Bool := a 0
def bitTail {n : ℕ} (a : Path (n+1)) : Path n := fun i => a i.succ

@[simp] theorem tail_cons {n : ℕ} (b : Bool) (z : Path n) : bitTail (Fin.cons b z) = z := by
  funext i; simp [bitTail]

theorem path_split {n : ℕ} (F : Path (n+1) → ℝ) :
    ∑ a, F a = ∑ b : Bool, ∑ z : Path n, F (Fin.cons b z) := by
  let e : Path (n+1) ≃ Bool × Path n :=
    { toFun := fun a => (bitHead a, bitTail a)
      invFun := fun a => Fin.cons a.1 a.2
      left_inv := by
        intro a
        ext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> simp [bitHead,bitTail]
      right_inv := by rintro ⟨b,z⟩; simp [bitHead] }
  calc
    _ = ∑ a : Bool × Path n, F (e.symm a) := (e.symm.sum_comp F).symm
    _ = ∑ a : Bool × Path n, F (Fin.cons a.1 a.2) := by
      apply Finset.sum_congr rfl
      intro a _
      rfl
    _ = _ := Fintype.sum_prod_type _

noncomputable def mass {ι : Type} (p : ι → ℝ) :
    (n : ℕ) → Tree ι n → Path n → ℝ
  | 0, _, _ => 1
  | n+1, .inl _, _ => (1/2)^(n+1)
  | n+1, .inr (i,t), a => binaryMass (p i) (bitHead a) * mass p n (t (bitHead a)) (bitTail a)

def accepted {ι : Type} : (n : ℕ) → Tree ι n → Path n → Bool
  | 0, b, _ => b
  | _+1, .inl b, _ => b
  | n+1, .inr (_,t), a => accepted n (t (bitHead a)) (bitTail a)

def count {ι : Type} [DecidableEq ι] (j : ι) :
    (n : ℕ) → Tree ι n → Path n → ℕ
  | 0, _, _ => 0
  | _+1, .inl _, _ => 0
  | n+1, .inr (i,t), a => (if i = j then 1 else 0) + count j n (t (bitHead a)) (bitTail a)

theorem mass_pos {ι : Type} {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) :
    ∀ (n : ℕ) (t : Tree ι n) (a : Path n), 0 < mass p n t a := by
  intro n
  induction n with
  | zero => intro t a; norm_num [mass]
  | succ n ih =>
    intro t a
    rcases t with b | ⟨i,t⟩
    · simp [mass]
    · exact mul_pos (binary_mass_pos (hp i) _) (ih _ _)

theorem binary_sum (x : ℝ) : (∑ b : Bool, binaryMass x b) = 1 := by
  rw [Fintype.sum_bool]
  simp [binaryMass]

theorem mass_total {ι : Type} (p : ι → ℝ) :
    ∀ (n : ℕ) (t : Tree ι n), (∑ a, mass p n t a) = 1 := by
  intro n
  induction n with
  | zero => intro t; simp [mass]
  | succ n ih =>
    intro t
    rcases t with b | ⟨i,t⟩
    · simp [mass,Fintype.card_fin,Fintype.card_bool]
    · rw [path_split]
      simp only [mass,bitHead,tail_cons,Fin.cons_zero]
      simp only [← Finset.mul_sum,ih,mul_one,binary_sum]

noncomputable def divergence {ι : Type} (p q : ι → ℝ) (n : ℕ) (t : Tree ι n) : ℝ :=
  ∑ a, mass p n t a * Real.log (mass p n t a / mass q n t a)

theorem divergence_step {ι : Type} {p q : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (i : ι) (t : Bool → Tree ι n) :
    divergence p q (n+1) (.inr (i,t)) =
      bitKL (p i) (q i) + ∑ b, binaryMass (p i) b * divergence p q n (t b) := by
  unfold divergence bitKL
  rw [path_split, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mass,bitHead,tail_cons,Fin.cons_zero]
  let P := binaryMass (p i) b
  let Q := binaryMass (q i) b
  have hp0 : 0 < P := binary_mass_pos (hp i) b
  have hq0 : 0 < Q := binary_mass_pos (hq i) b
  calc
    _ = ∑ a : Path n, ((P*mass p n (t b) a)*Real.log (P/Q) +
          P * (mass p n (t b) a * Real.log (mass p n (t b) a / mass q n (t b) a))) := by
      apply Finset.sum_congr rfl
      intro a _
      change (P*mass p n (t b) a) * Real.log ((P*mass p n (t b) a)/(Q*mass q n (t b) a)) = _
      rw [mul_div_mul_comm, Real.log_mul (div_pos hp0 hq0).ne'
        (div_pos (mass_pos hp n (t b) a) (mass_pos hq n (t b) a)).ne']
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp_rw [mul_right_comm P]
      rw [← Finset.mul_sum, mass_total, mul_one]

noncomputable def expectedCount {ι : Type} [DecidableEq ι] (p : ι → ℝ) (j : ι)
    (n : ℕ) (t : Tree ι n) : ℝ :=
  ∑ a, mass p n t a * (count j n t a : ℝ)

theorem expectedCount_step {ι : Type} [DecidableEq ι] (p : ι → ℝ)
    (j i : ι) (n : ℕ) (t : Bool → Tree ι n) :
    expectedCount p j (n+1) (.inr (i,t)) =
      (if i = j then 1 else 0) + ∑ b, binaryMass (p i) b * expectedCount p j n (t b) := by
  unfold expectedCount
  rw [path_split]
  simp only [mass,count,bitHead,tail_cons,Fin.cons_zero,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let C : ℝ := if i = j then 1 else 0
  calc
    _ = ∑ b : Bool, binaryMass (p i) b *
          (C * (∑ a, mass p n (t b) a) + ∑ a, mass p n (t b) a * (count j n (t b) a : ℝ)) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [mass_total, mul_one, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, binary_sum, one_mul]

theorem divergence_eq_counts {ι : Type} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1) :
    ∀ (n : ℕ) (t : Tree ι n),
    divergence p q n t = ∑ j, expectedCount p j n t * bitKL (p j) (q j) := by
  intro n
  induction n with
  | zero => intro t; simp [divergence,expectedCount,mass,count]
  | succ n ih =>
    intro t
    rcases t with b | ⟨i,t⟩
    · simp [divergence,expectedCount,mass,count]
    rw [divergence_step hp hq]
    simp_rw [ih, expectedCount_step, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem expectedCount_nonneg {ι : Type} [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (j : ι) (n : ℕ) (t : Tree ι n) :
    0 ≤ expectedCount p j n t :=
  Finset.sum_nonneg fun a _ => mul_nonneg (mass_pos hp n t a).le (Nat.cast_nonneg _)

def duration {ι : Type} : (n : ℕ) → Tree ι n → Path n → ℕ
  | 0, _, _ => 0
  | _+1, .inl _, _ => 0
  | n+1, .inr (_,t), a => 1 + duration n (t (bitHead a)) (bitTail a)

theorem count_total {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (n : ℕ) (t : Tree ι n) (a : Path n), (∑ j, count j n t a) = duration n t a := by
  intro n
  induction n with
  | zero => intro t a; simp [count,duration]
  | succ n ih =>
    intro t a
    rcases t with b | ⟨i,t⟩
    · simp [count,duration]
    · simp only [count, duration, Finset.sum_add_distrib, ih]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h; simp [Ne.symm h]
      · simp

theorem expectedCount_total {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (n : ℕ) (t : Tree ι n) :
    (∑ j, expectedCount p j n t) = ∑ a, mass p n t a * (duration n t a : ℝ) := by
  unfold expectedCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, ← Nat.cast_sum, count_total]

end MetricMinTest.Adapt
end


section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

def signedValue (b : Bool) : ℝ := if b then 1 else -1

theorem signed_injective : Function.Injective signedValue := by
  intro a b h
  cases a <;> cases b
  all_goals first | rfl | norm_num [signedValue] at h

noncomputable def signedBern (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1-p) • Measure.dirac (-1)

theorem signedBern_probability {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (signedBern p) := by
  constructor
  simp [signedBern, Measure.add_apply, Measure.smul_apply,
    ←ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]

theorem signedBern_apply_bit {p : ℝ} (b : Bool) :
    signedBern p {signedValue b} = ENNReal.ofReal (binaryMass p b) := by
  cases b <;> norm_num [signedBern,binaryMass,signedValue,Measure.add_apply,
     Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem signedBern_support (p : ℝ) : signedBern p ({(-1:ℝ),1} : Set ℝ)ᶜ = 0 := by
  have H : MeasurableSet (({(-1:ℝ),1} : Set ℝ)ᶜ) := by measurability
  simp [signedBern,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ H]

theorem signedBern_mean {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ x, x ∂signedBern p) = 2*p-1 := by
  letI : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac (1:ℝ)) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  letI : IsFiniteMeasure (ENNReal.ofReal (1-p) • Measure.dirac (-1:ℝ)) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal p • Measure.dirac 1) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have h2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1-p) • Measure.dirac (-1)) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [signedBern,integral_add_measure h1 h2]
  simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  ring

noncomputable def signedInstance {V : Type} (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) : Instance V where
  law i := signedBern (q i)
  isProb i := signedBern_probability (hq i)
  support i := by
    refine le_antisymm ((measure_mono ?_).trans (signedBern_support (q i)).le) bot_le
    intro x h hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> exact h (by norm_num)

@[simp] theorem signed_instance_mean {V : Type} (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (i : V) : (signedInstance q hq).mean i = 2*q i-1 := signedBern_mean (hq i)

noncomputable def observedTable {V : Type} (n : V → ℕ) (obs : Observations n → Bool) (i : V) (t : ℕ) : ℝ :=
  if h : t < n i then signedValue (obs ⟨i,⟨t,h⟩⟩) else 0

def observationCylinder {V : Type} (n : V → ℕ) (obs : Observations n → Bool) : Set (V → ℕ → ℝ) :=
  {ω | ∀ i (t : Fin (n i)), ω i t = signedValue (obs ⟨i,t⟩)}

theorem cylinders_disjoint {V : Type} (n : V → ℕ) {x y : Observations n → Bool} (h : x ≠ y) :
    Disjoint (observationCylinder n x) (observationCylinder n y) := by
  apply Set.disjoint_left.2
  intro ω hω hω'
  apply h
  funext i
  exact signed_injective ((hω i.1 i.2).symm.trans (hω' i.1 i.2))

theorem cylinder_measurable {V : Type} [Fintype V] (n : V → ℕ) (obs : Observations n → Bool) :
    MeasurableSet (observationCylinder n obs) := by
  have E : observationCylinder n obs =
      ⋂ i : Observations n, (fun ω : V → ℕ → ℝ => ω i.1 i.2) ⁻¹' {signedValue (obs i)} := by
    ext ω
    simp only [observationCylinder, Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    exact ⟨fun h i => h i.1 i.2,fun h i t => h ⟨i,t⟩⟩
  rw [E]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i.2.val).comp (measurable_pi_apply i.1) (measurableSet_singleton _)

theorem cylinder_probability {V : Type} [Fintype V] [DecidableEq V] (n : V → ℕ)
    (q : V → ℝ) (hq : ∀ j, q j ∈ Icc (0:ℝ) 1) (obs : Observations n → Bool) :
    streamLaw (signedInstance q hq) (observationCylinder n obs) =
      ENNReal.ofReal (productBinaryMass (fun i => q i.1) obs) := by
  classical
  let table := observedTable n obs
  let C (i : V) : Set (ℕ → ℝ) :=
    ((Finset.range (n i) : Finset ℕ):Set ℕ).pi (fun t => {table i t})
  have H : observationCylinder n obs = Set.univ.pi C := by
    ext ω
    simp only [observationCylinder,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i t ht
      have K := Finset.mem_range.mp ht
      simpa [C,table,observedTable,K] using h i ⟨t,K⟩
    · intro h i t
      have K : (t:ℕ) ∈ (Finset.range (n i) : Set ℕ) := Finset.mem_range.mpr t.isLt
      have T := h i t K
      simpa [table,observedTable,t.isLt] using T
  have cM (i : V) : MeasurableSet (C i) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
  rw [H]
  unfold streamLaw
  rw [←Finset.coe_univ,Measure.infinitePi_pi (μ := fun i : V =>
    Measure.infinitePi (fun _ : ℕ => (signedInstance q hq).law i)) (s := Finset.univ)
    (t := C) (by intro i _; exact cM i)]
  have inner (i : V) :
      (Measure.infinitePi fun _ : ℕ => (signedInstance q hq).law i) (C i) =
      ∏ t : Fin (n i), ENNReal.ofReal (binaryMass (q i) (obs ⟨i,t⟩)) := by
    unfold C
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => (signedInstance q hq).law i)
      (s := Finset.range (n i)) (t := fun t => {table i t})
      (by intro _ _; exact measurableSet_singleton _)]
    let a (t : ℕ) := ENNReal.ofReal (binaryMass (q i)
      (if h:t < n i then obs ⟨i,⟨t,h⟩⟩ else false))
    have E : (∏ t ∈ Finset.range (n i),
        (signedInstance q hq).law i {table i t}) = ∏ t ∈ Finset.range (n i), a t := by
      apply Finset.prod_congr rfl
      intro t ht
      have H := Finset.mem_range.mp ht
      change signedBern (q i) {observedTable n obs i t} = a t
      simp only [observedTable,H,dif_pos,a]
      exact signedBern_apply_bit _
    rw [E,←Fin.prod_univ_eq_prod_range a]
    apply Finset.prod_congr rfl
    intro t ht
    simp [a,t.isLt]
  simp_rw [inner]
  unfold productBinaryMass
  rw [Fintype.prod_sigma]
  symm
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro t _
    cases obs ⟨i,t⟩ <;> simp [binaryMass,(hq i).1,sub_nonneg.mpr (hq i).2]
  · intro i _
    exact Finset.prod_nonneg fun t _ => by
      cases obs ⟨i,t⟩ <;> simp [binaryMass,(hq i).1,sub_nonneg.mpr (hq i).2]

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem signed_stream_ae {V : Type} [Fintype V] (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂streamLaw (signedInstance q hq),
      ∀ i t, ω i t ∈ ({(-1:ℝ),1}:Set ℝ) := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro t
  let f (ω : V → ℕ → ℝ) := ω i t
  have mf : Measurable f := (measurable_pi_apply t).comp (measurable_pi_apply i)
  have E : (streamLaw (signedInstance q hq)).map f = signedBern (q i) := by
    change (streamLaw (signedInstance q hq)).map ((fun x : ℕ → ℝ => x t) ∘ (fun ω : V → ℕ → ℝ => ω i)) = _
    rw [←Measure.map_map (measurable_pi_apply t) (measurable_pi_apply i)]
    unfold streamLaw
    rw [Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]
    rfl
  rw [ae_iff]
  change streamLaw (signedInstance q hq) (f ⁻¹' ({(-1:ℝ),1}:Set ℝ)ᶜ)=0
  rw [←Measure.map_apply mf (by measurability),E,signedBern_support]

theorem exists_observation {V : Type} (n : V → ℕ) {ω : V → ℕ → ℝ}
    (h : ∀ i t, ω i t ∈ ({(-1:ℝ),1}:Set ℝ)) :
    ∃ obs, ω ∈ observationCylinder n obs := by
  classical
  let obs (i : Observations n) : Bool := decide (ω i.1 i.2 = 1)
  refine ⟨obs,?_⟩
  intro i t
  have K := h i t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at K
  rcases K with K|K <;> simp [obs,signedValue,K]

end MetricMinTest
end

section

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
namespace MetricMinTest.Adapt

def compile {ι : Type} (T : Tester ι) (ξ : T.Ξ) :
    (n : ℕ) → List (ι × ℝ) → Tree ι n
  | 0, h => match T.next ξ h with
            | none => T.accept ξ h
            | some _ => false
  | n+1, h => match T.next ξ h with
              | none => .inl (T.accept ξ h)
              | some j => .inr (j, fun b => compile T ξ n (h ++ [(j,signedValue b)]))

def cursor {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) (j : ι) : ℕ :=
  h.countP (fun p => decide (p.1 = j))

def run {ι : Type} [DecidableEq ι] (ω : ι → ℕ → Bool) :
    (n : ℕ) → Tree ι n → (ι → ℕ) → ℕ × Bool
  | 0, b, _ => (0,b)
  | _+1, .inl b, _ => (0,b)
  | n+1, .inr (j,t), c =>
    let r := run ω n (t (ω j (c j))) (Function.update c j (c j + 1))
    (1+r.1,r.2)

def scan {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ) (ω : ι → ℕ → ℝ) :
    ℕ → List (ι × ℝ) → ℕ × Bool
  | 0, h => (0, match T.next ξ h with
                | none => T.accept ξ h
                | some _ => false)
  | n+1, h => match T.next ξ h with
              | none => (0,T.accept ξ h)
              | some j =>
                let r := scan T ξ ω n (h ++ [(j,ω j (cursor h j))])
                (1+r.1,r.2)

theorem cursor_snoc {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) (j : ι) (x : ℝ) :
    cursor (h ++ [(j,x)]) = Function.update (cursor h) j (cursor h j + 1) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [cursor,List.countP_append]
  · have hh : j ≠ k := Ne.symm hk
    simp [cursor,List.countP_append,Function.update_of_ne hk,hh]

theorem compile_exact {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ) (ω : ι → ℕ → Bool) :
    ∀ (n : ℕ) (h : List (ι × ℝ)),
      run ω n (compile T ξ n h) (cursor h) =
        scan T ξ (fun j k => signedValue (ω j k)) n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    cases hn : T.next ξ h with
    | none => simp [compile,run,scan,hn]
    | some j =>
      simp only [compile,hn,run,scan]
      rw [← cursor_snoc h j (signedValue (ω j (cursor h j))), ih]

theorem cursor_le_length {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) (j : ι) :
    cursor h j ≤ h.length := List.countP_le_length

theorem scan_local {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) : ∀ (n : ℕ) (h : List (ι × ℝ)),
      (∀ j k, k < h.length+n → ω j k = ω' j k) →
      scan T ξ ω n h = scan T ξ ω' n h := by
  intro n
  induction n with
  | zero => intro h _; simp [scan]
  | succ n ih =>
    intro h hw
    cases hn : T.next ξ h with
    | none => simp [scan,hn]
    | some j =>
      have he := hw j (cursor h j) (by have HH := cursor_le_length h j; omega)
      simp only [scan,hn,he]
      rw [ih]
      intro k a ha
      apply hw
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at ha
      omega

def nextHist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (h : List (ι × ℝ)) : List (ι × ℝ) :=
  match T.next ξ h with
  | none => h
  | some i => h ++ [(i,ω i (cursor h i))]

def localAccept {ι : Type} (T : Tester ι) (ξ : T.Ξ) (h : List (ι × ℝ)) : Bool :=
  if (T.next ξ h).isNone then T.accept ξ h else false

theorem hist_succ_eq {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (k : ℕ) :
    T.hist ξ ω (k+1) = nextHist T ξ ω (T.hist ξ ω k) := rfl

theorem iterate_history {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) :
    (nextHist T ξ ω)^[n] (T.hist ξ ω k) = T.hist ξ ω (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.add_succ, hist_succ_eq]

theorem scan_iterate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) : ∀ (n : ℕ) (h : List (ι × ℝ)),
      let f := (nextHist T ξ ω)^[n] h
      h.length ≤ f.length ∧
      scan T ξ ω n h = (f.length - h.length, localAccept T ξ f) := by
  intro n
  induction n with
  | zero =>
    intro h
    cases hn : T.next ξ h <;> simp [scan,localAccept,hn]
  | succ n ih =>
    intro h
    dsimp only
    rw [Function.iterate_succ_apply]
    cases hn : T.next ξ h with
    | none =>
      have H : nextHist T ξ ω h = h := by simp [nextHist,hn]
      rw [H, Function.iterate_fixed H]
      simp [scan,localAccept,hn]
    | some i =>
      let h' := h ++ [(i,ω i (cursor h i))]
      have H : nextHist T ξ ω h = h' := by simp [nextHist,hn,h']
      have L : h'.length = h.length + 1 := by simp [h']
      rw [H]
      obtain ⟨hl,hs⟩ := ih h'
      refine ⟨by omega,?_⟩
      simp only [scan,hn,show h ++ [(i,ω i (cursor h i))] = h' from rfl, hs]
      congr 1
      omega

theorem scan_history {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    scan T ξ ω n [] = ((T.hist ξ ω n).length, localAccept T ξ (T.hist ξ ω n)) := by
  have H := (scan_iterate T ξ ω n []).2
  change _ = (((nextHist T ξ ω)^[n] (T.hist ξ ω 0)).length - 0,
    localAccept T ξ ((nextHist T ξ ω)^[n] (T.hist ξ ω 0))) at H
  simpa only [iterate_history, Nat.zero_add, Nat.sub_zero] using H

theorem hist_stop_persists {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) (hk : T.next ξ (T.hist ξ ω k) = none) :
    T.hist ξ ω n = T.hist ξ ω k := by
  have H : nextHist T ξ ω (T.hist ξ ω k) = T.hist ξ ω k := by simp [nextHist,hk]
  rw [← Nat.add_sub_of_le hkn, ← iterate_history, Function.iterate_fixed H]

theorem hist_length_le {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) : (T.hist ξ ω n).length ≤ n := by
  induction n with
  | zero => simp [Tester.hist]
  | succ n ih =>
    rw [hist_succ_eq]
    unfold nextHist
    split
    · omega
    · simp; omega

theorem hist_length_of_no_early_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ)
    (hn : ∀ k < n, T.next ξ (T.hist ξ ω k) ≠ none) : (T.hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist_succ_eq, nextHist]
    have H := ih fun k hk => hn k (by omega)
    cases E : T.next ξ (T.hist ξ ω n) with
    | none => exact (hn n (by omega) E).elim
    | some j => simp [H]

theorem stopTime_eq_find {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (H : ∃ k, T.next ξ (T.hist ξ ω k) = none) :
    T.stopTime ξ ω = (Nat.find H : ℕ∞) := by
  classical
  unfold Tester.stopTime
  apply le_antisymm
  · exact (iInf_le _ (Nat.find H)).trans (iInf_le _ (Nat.find_spec H))
  · exact le_iInf fun k => le_iInf fun hk => by exact_mod_cast Nat.find_min' H hk

theorem stopTime_eq_top_of_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (H : ¬∃ k, T.next ξ (T.hist ξ ω k) = none) :
    T.stopTime ξ ω = ⊤ := by
  unfold Tester.stopTime
  apply top_le_iff.mp
  exact le_iInf fun k => le_iInf fun hk => (H ⟨k,hk⟩).elim

theorem scan_duration {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ((scan T ξ ω n []).1 : ENNReal) = min ((T.stopTime ξ ω : ℕ∞) : ENNReal) n := by
  classical
  rw [scan_history]
  dsimp only
  by_cases H : ∃ k, T.next ξ (T.hist ξ ω k) = none
  · rw [stopTime_eq_find T ξ ω H, ENat.toENNReal_coe]
    let k := Nat.find H
    rcases le_total k n with h|h
    · have hmin := min_eq_left (show (k : ENNReal) ≤ n by exact_mod_cast h)
      change ((T.hist ξ ω n).length : ENNReal) = min (k : ENNReal) n
      rw [hmin, hist_stop_persists T ξ ω h (Nat.find_spec H),
        hist_length_of_no_early_stop T ξ ω k (fun j hj => Nat.find_min H hj)]
    · have hmin := min_eq_right (show (n : ENNReal) ≤ k by exact_mod_cast h)
      change ((T.hist ξ ω n).length : ENNReal) = min (k : ENNReal) n
      rw [hmin, hist_length_of_no_early_stop T ξ ω n (fun j hj => Nat.find_min H (lt_of_lt_of_le hj h))]
  · rw [stopTime_eq_top_of_no_stop T ξ ω H, ENat.toENNReal_top, min_eq_right le_top,
      hist_length_of_no_early_stop T ξ ω n (fun j _ hj => H ⟨j,hj⟩)]

theorem scan_accepted {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    (scan T ξ ω n []).2 = true ↔ T.Accepts ξ ω ∧ T.stopTime ξ ω ≤ n := by
  classical
  rw [scan_history]
  change localAccept T ξ (T.hist ξ ω n) = true ↔ _
  constructor
  · unfold localAccept
    cases hn : T.next ξ (T.hist ξ ω n) with
    | some j => simp
    | none =>
      simp only [Option.isNone_none, if_true]
      intro ha
      exact ⟨⟨n,hn,ha⟩,(iInf_le _ n).trans (iInf_le _ hn)⟩
  · rintro ⟨⟨j,hj,ha⟩,ht⟩
    have H : ∃ k, T.next ξ (T.hist ξ ω k) = none := ⟨j,hj⟩
    rw [stopTime_eq_find T ξ ω H] at ht
    have Hn : Nat.find H ≤ n := by exact_mod_cast ht
    have Hj : Nat.find H ≤ j := Nat.find_min' H hj
    rw [hist_stop_persists T ξ ω Hn (Nat.find_spec H), ← hist_stop_persists T ξ ω Hj (Nat.find_spec H)]
    simp [localAccept,hj,ha]

end MetricMinTest.Adapt
end

section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
namespace MetricMinTest.Adapt

theorem run_local {ι : Type} [DecidableEq ι] (ω ω' : ι → ℕ → Bool) :
    ∀ (n : ℕ) (t : Tree ι n) (c : ι → ℕ),
      (∀ j k, k < c j + n → ω j k = ω' j k) → run ω n t c = run ω' n t c := by
  intro n
  induction n with
  | zero => intro t c _; rfl
  | succ n ih =>
    intro t c h
    rcases t with b|⟨j,t⟩
    · rfl
    · have he := h j (c j) (by omega)
      simp only [run,he]
      rw [ih]
      intro i k hk
      apply h i k
      by_cases hi : i=j
      · subst i
        simp only [Function.update_self] at hk
        omega
      · rw [Function.update_of_ne hi] at hk
        omega

abbrev Table (ι : Type) (n : ℕ) := (ι × Fin n) → Bool

def padded {ι : Type} {n : ℕ} (a : Table ι n) (i : ι) (k : ℕ) : Bool :=
  if h : k < n then a (i,⟨k,h⟩) else true

def tableOf {ι : Type} (n : ℕ) (ω : ι → ℕ → Bool) : Table ι n :=
  fun i => ω i.1 i.2

@[simp] theorem padded_tableOf {ι : Type} (n : ℕ) (ω : ι → ℕ → Bool)
    (i : ι) {k : ℕ} (h : k < n) :
    padded (tableOf n ω) i k = ω i k := by simp [padded,tableOf,h]

abbrev Signature (ι : Type) (n : ℕ) := Table ι n → ℕ × Bool

def signature {ι : Type} [DecidableEq ι] (n : ℕ) (t : Tree ι n) : Signature ι n :=
  fun a => run (padded a) n t (fun _ => 0)

noncomputable def canonicalFor {ι : Type} [DecidableEq ι] (n : ℕ) (a : Signature ι n) :
    Tree ι n := by
  classical
  exact if h : ∃ t, signature n t = a then Classical.choose h
    else match n with
      | 0 => false
      | _+1 => .inl false

theorem canonical_signature {ι : Type} [DecidableEq ι] (n : ℕ) (t : Tree ι n) :
    signature n (canonicalFor n (signature n t)) = signature n t := by
  classical
  have H : ∃ t', signature n t' = signature n t := ⟨t,rfl⟩
  unfold canonicalFor
  rw [dif_pos H]
  exact Classical.choose_spec H

noncomputable def canonicalTree {ι : Type} [DecidableEq ι]
    (T : Tester ι) (n : ℕ) (ξ : T.Ξ) : Tree ι n :=
  canonicalFor n (signature n (compile T ξ n []))

theorem canonical_matches {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (ξ : T.Ξ)
    (ω : ι → ℕ → Bool) :
    run ω n (canonicalTree T n ξ) (fun _ => 0) =
      scan T ξ (fun j k => signedValue (ω j k)) n [] := by
  have H := congrFun (canonical_signature n (compile T ξ n [])) (tableOf n ω)
  rw [canonicalTree]
  change run (padded (tableOf n ω)) n (canonicalFor n (signature n (compile T ξ n [])))
      (fun _ => 0) = run (padded (tableOf n ω)) n (compile T ξ n []) (fun _ => 0) at H
  have C (t : Tree ι n) : run (padded (tableOf n ω)) n t (fun _ => 0) =
      run ω n t (fun _ => 0) := run_local _ _ n t _ (fun i k hk => padded_tableOf n ω i (by simpa using hk))
  rw [C, C] at H
  rw [H]
  exact compile_exact T ξ ω n []

theorem scan_entropyObs_fiber {ι : Type} [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ)
    (ω : ι → ℕ → ℝ) (r : ℕ × Bool) :
    MeasurableSet {ξ : T.Ξ | scan T ξ ω n [] = r} := by
  have sectionM : Measurable (fun ξ : T.Ξ => (ξ,ω)) :=
    measurable_id.prodMk measurable_const
  have hstop := hT.2.2.1.comp sectionM
  have haccept : MeasurableSet {ξ : T.Ξ | T.Accepts ξ ω} := hT.2.1.preimage sectionM
  have hcut : MeasurableSet {ξ : T.Ξ | (scan T ξ ω n []).2 = true} := by
    have H : {ξ : T.Ξ | (scan T ξ ω n []).2 = true} =
        {ξ : T.Ξ | T.Accepts ξ ω} ∩ {ξ : T.Ξ | ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤ n} := by
      ext ξ
      simp only [mem_setOf_eq, mem_inter_iff, scan_accepted]
      rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
    rw [H]
    exact haccept.inter (measurableSet_le hstop measurable_const)
  have hdur : MeasurableSet {ξ : T.Ξ | (scan T ξ ω n []).1 = r.1} := by
    have H : {ξ : T.Ξ | (scan T ξ ω n []).1 = r.1} =
        {ξ : T.Ξ | min ((T.stopTime ξ ω : ℕ∞) : ENNReal) n = (r.1 : ENNReal)} := by
      ext ξ
      simp only [mem_setOf_eq, ← scan_duration, Nat.cast_inj]
    rw [H]
    exact (hstop.min measurable_const) (measurableSet_singleton _)
  have F : {ξ : T.Ξ | scan T ξ ω n [] = r} =
      {ξ : T.Ξ | (scan T ξ ω n []).1 = r.1} ∩ {ξ : T.Ξ | (scan T ξ ω n []).2 = r.2} := by
    ext ξ
    simp [Prod.ext_iff]
  rw [F]
  refine hdur.inter ?_
  cases E : r.2 with
  | true => simpa [E] using hcut
  | false =>
    convert hcut.compl using 1
    ext ξ
    change (scan T ξ ω n []).2 = false ↔ ¬ (scan T ξ ω n []).2 = true
    cases (scan T ξ ω n []).2 <;> simp

theorem signature_fiber {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ)
    (n : ℕ) (r : Signature ι n) :
    MeasurableSet {ξ : T.Ξ | signature n (compile T ξ n []) = r} := by
  classical
  have E : {ξ : T.Ξ | signature n (compile T ξ n []) = r} =
      ⋂ a : Table ι n, {ξ : T.Ξ | scan T ξ (fun i k => signedValue (padded a i k)) n [] = r a} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iInter,funext_iff,signature]
    simp_rw [show ∀ a : Table ι n, run (padded a) n (compile T ξ n []) (fun _ => 0) =
      scan T ξ (fun i k => signedValue (padded a i k)) n [] from fun a => compile_exact T ξ _ n []]
  rw [E]
  exact MeasurableSet.iInter fun a => scan_entropyObs_fiber T hT n _ _

theorem canonicalTree_preimage {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ)
    (n : ℕ) (A : Set (Tree ι n)) : MeasurableSet (canonicalTree T n ⁻¹' A) := by
  classical
  have E : canonicalTree T n ⁻¹' A =
      ⋃ t : Tree ι n, ⋃ (_ : canonicalFor n (signature n t) ∈ A),
         {ξ : T.Ξ | signature n (compile T ξ n []) = signature n t} := by
    ext ξ
    simp only [mem_preimage,mem_iUnion,mem_setOf_eq,exists_prop]
    constructor
    · intro h
      exact ⟨compile T ξ n [],h,rfl⟩
    · rintro ⟨t,h,H⟩
      simpa only [canonicalTree,H] using h
  rw [E]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => signature_fiber T hT n _

end MetricMinTest.Adapt
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

noncomputable def expectation {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ) (F : (J → Bool) → ℝ) : ℝ :=
  ∑ a, productBinaryMass p a * F a

def complementFill {J : Type} [DecidableEq J] (k : J) (b : Bool)
    (a : {j : J // j ≠ k} → Bool) (j : J) : Bool :=
  if h : j = k then b else a ⟨j,h⟩

def splitCoordinate {J : Type} [DecidableEq J] (k : J) :
    (J → Bool) ≃ Bool × ({j : J // j ≠ k} → Bool) where
  toFun := fun a => (a k, fun j => a j)
  invFun := fun a => complementFill k a.1 a.2
  left_inv := by
    intro a; funext j
    by_cases h : j=k <;> simp [complementFill,h]
  right_inv := by
    rintro ⟨b,a⟩
    apply Prod.ext
    · simp [complementFill]
    · funext j
      simp [complementFill,j.property]

theorem split_mass {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (k : J) (b : Bool) (a : {j : J // j ≠ k} → Bool) :
    productBinaryMass p (complementFill k b a) =
      binaryMass (p k) b * productBinaryMass (fun j : {j : J // j ≠ k} => p j) a := by
  classical
  unfold productBinaryMass
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have E : complementFill k b a k = b := by simp [complementFill]
  rw [E]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun j : J => j ≠ k)
    (by intro j; simp) (fun j => binaryMass (p j) (complementFill k b a j))]
  apply Finset.prod_congr rfl
  intro j _
  simp [complementFill,j.property]

theorem expectation_split {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (k : J) (F : (J → Bool) → ℝ) :
    expectation p F = ∑ b : Bool, binaryMass (p k) b *
      expectation (fun j : {j : J // j ≠ k} => p j) (fun a => F (complementFill k b a)) := by
  let e := splitCoordinate k
  unfold expectation
  calc
    _ = ∑ a : Bool × ({j : J // j ≠ k} → Bool), productBinaryMass p (e.symm a) * F (e.symm a) :=
      (e.symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change productBinaryMass p (complementFill k b a) * F (complementFill k b a) = _
      rw [split_mass, mul_assoc]

theorem expectation_onebit {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (k : J) (F : Bool → (J → Bool) → ℝ)
    (hF : ∀ b a a', (∀ j, j ≠ k → a j = a' j) → F b a = F b a') :
    expectation p (fun a => F (a k) a) = ∑ b : Bool, binaryMass (p k) b * expectation p (F b) := by
  rw [expectation_split p k]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [expectation_split p k]
  let C := expectation (fun j : {j : J // j ≠ k} => p j)
    (fun a => F b (complementFill k b a))
  have H (b' : Bool) : expectation (fun j : {j : J // j ≠ k} => p j)
    (fun a => F b (complementFill k b' a)) = C := by
    unfold expectation C
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply hF
    intro j hj
    simp [complementFill,hj]
  have G : expectation (fun j : {j : J // j ≠ k} => p j)
      (fun a => F (complementFill k b a k) (complementFill k b a)) = C := by
    simp only [show ∀ a', complementFill k b a' k = b from fun a' => by simp [complementFill]]
    rfl
  rw [G]
  simp_rw [H]
  rw [← Finset.sum_mul, binary_sum, one_mul]

theorem run_no_old_reads {ι : Type} [DecidableEq ι] (ω ω' : ι → ℕ → Bool) :
    ∀ (n : ℕ) (t : Tree ι n) (c : ι → ℕ),
      (∀ j k, c j ≤ k → ω j k = ω' j k) → run ω n t c = run ω' n t c := by
  intro n
  induction n with
  | zero => intro t c h; rfl
  | succ n ih =>
    intro t c h
    rcases t with b|⟨j,t⟩
    · rfl
    · have he := h j (c j) le_rfl
      simp only [run,he]
      rw [ih]
      intro i k hk
      apply h i k
      by_cases hi : i=j
      · subst i
        simp only [Function.update_self] at hk
        omega
      · rwa [Function.update_of_ne hi] at hk

theorem expectation_const {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ) (v : ℝ) :
    expectation p (fun _ => v) = v := by
  unfold expectation
  rw [← Finset.sum_mul, product_mass_sums_one, one_mul]

theorem distribution_of_run {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (N : ℕ) :
    ∀ (n : ℕ) (t : Tree ι n) (c : ι → ℕ), (∀ j, c j+n ≤ N) →
      ∀ (F : ℕ × Bool → ℝ),
      expectation (fun i : ι × Fin N => p i.1) (fun a => F (run (padded a) n t c)) =
        ∑ a : Path n, mass p n t a * F (duration n t a, accepted n t a) := by
  intro n
  induction n with
  | zero =>
    intro t c hc F
    simp [run,duration,accepted,mass,expectation_const]
  | succ n ih =>
    intro t c hc F
    rcases t with b|⟨j,t⟩
    · rw [show (fun a : Table ι N => F (run (padded a) (n+1) (.inl b) c)) = fun _ => F (0,b) from rfl,
        expectation_const]
      simp only [duration, accepted, ← Finset.sum_mul]
      rw [mass_total p (n+1) (.inl b), one_mul]
    · have hj : c j < N := by have H := hc j; omega
      let k : ι × Fin N := (j,⟨c j,hj⟩)
      let c' := Function.update c j (c j+1)
      let G (b : Bool) (a : Table ι N) : ℝ :=
        F (1 + (run (padded a) n (t b) c').1, (run (padded a) n (t b) c').2)
      have hG : ∀ b a a', (∀ i, i ≠ k → a i = a' i) → G b a = G b a' := by
        intro bit a a' ha
        have L : run (padded a) n (t bit) c' = run (padded a') n (t bit) c' := by
          apply run_no_old_reads
          intro i v hv
          by_cases H : v < N
          · simp only [padded,H,dif_pos]
            apply ha
            intro eq
            have hi : i=j := congrArg Prod.fst eq
            subst i
            have hv' : v = c j := congrArg (fun x : ι × Fin N => x.2.val) eq
            simp only [c',Function.update_self] at hv
            omega
          · simp [padded,H]
        simp only [G,L]
      have hF : (fun a : Table ι N => F (run (padded a) (n+1) (.inr (j,t)) c)) =
          fun a => G (a k) a := by
        funext a
        simp only [run,G,c',padded,hj,dif_pos,k]
      have h' (i : ι) : c' i+n ≤ N := by
        by_cases H : i=j
        · subst i
          simp only [c',Function.update_self]
          have L := hc j
          omega
        · simp only [c',Function.update_of_ne H]
          have L := hc i
          omega
      rw [hF, expectation_onebit _ k G hG, path_split]
      apply Finset.sum_congr rfl
      intro b _
      change binaryMass (p j) b * _ = _
      have H := ih (t b) c' h' (fun s => F (1+s.1,s.2))
      rw [show G b = (fun a : Table ι N => (fun s : ℕ × Bool => F (1+s.1,s.2)) (run (padded a) n (t b) c')) from rfl, H]
      simp only [mass,duration,accepted,bitHead,Fin.cons_zero,tail_cons,Finset.mul_sum,mul_assoc]

end MetricMinTest.Adapt
end

section

namespace MetricDeltaBound

theorem log_lower {δ : ℝ} (hd0 : 0 < δ) (hd1 : δ ≤ 1 / 4) :
    Real.log (1 / δ) / 4 ≤ (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
  have hn : 0 < 1 - δ := by linarith
  have hr : 0 < (1 - δ) / δ := div_pos hn hd0
  have hsq : δ ≤ (1 - δ) ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hratio : 1 / δ ≤ ((1 - δ) / δ) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hd0 2)).2
    calc
      1 / δ * δ ^ 2 = δ := by field_simp
      _ ≤ _ := hsq
  have hl := Real.log_le_log (div_pos (by norm_num : (0 : ℝ) < 1) hd0) hratio
  rw [Real.log_pow] at hl
  have hlog : 0 ≤ Real.log ((1 - δ) / δ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hd0).2
    linarith
  calc
    Real.log (1 / δ) / 4 ≤ (1 / 2) * Real.log ((1 - δ) / δ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog

theorem delta_lower {δ : ℝ} (hd0 : 0 < δ) (hd1 : δ ≤ 1 / 4) :
    Real.log (1 / δ) / 4 ≤ MetricMinTest.Ddelta δ := by
  have hn : 0 < 1 - δ := by linarith
  have hdiv : δ / (1 - δ) = ((1 - δ) / δ)⁻¹ := by
    field_simp
  have heq : MetricMinTest.Ddelta δ = (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
    unfold MetricMinTest.Ddelta LimitedPriceChanges.LowerBound.klBer
    rw [show 1 - (1 - δ) = δ by ring, hdiv, Real.log_inv]
    ring
  rw [heq]
  exact log_lower hd0 hd1

end MetricDeltaBound
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

noncomputable def acceptance {ι : Type} (p : ι → ℝ) (n : ℕ) (t : Tree ι n) : ℝ :=
  ∑ a, mass p n t a * (if accepted n t a then 1 else 0)

theorem divergence_tangent {ι : Type} {p q : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (t : Tree ι n) (L r : ℝ) (hr : 0 < r) :
    L * acceptance p n t - Real.log r -
      ((1 + (Real.exp L - 1) * acceptance q n t)/r - 1) ≤ divergence p q n t := by
  let f (a : Path n) : ℝ := if accepted n t a then 1 else 0
  let R := ∑ a, mass q n t a * Real.exp (L*f a)
  have RV : 0 < R := Finset.sum_pos (fun a _ => mul_pos (mass_pos hq n t a) (Real.exp_pos _))
    Finset.univ_nonempty
  have H := finite_variational_lower (mass p n t) (mass q n t) (fun a => L*f a)
    (mass_pos hp n t) (mass_pos hq n t) (mass_total p n t)
  have E : (∑ a, mass p n t a * (L*f a)) = L * acceptance p n t := by
    unfold acceptance
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold f
    ring
  have B : R = 1 + (Real.exp L - 1) * acceptance q n t := by
    unfold R acceptance
    calc
      _ = ∑ a, (mass q n t a + (Real.exp L-1)*(mass q n t a * f a)) := by
        apply Finset.sum_congr rfl
        intro a _
        cases h : accepted n t a <;> simp [f,h] <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass_total]
  have D := Real.log_le_sub_one_of_pos (div_pos RV hr)
  rw [Real.log_div RV.ne' hr.ne', B] at D
  rw [E,show (∑ a, mass q n t a * Real.exp (L*f a)) = R from rfl,B] at H
  unfold divergence
  linarith

theorem delta_tangent_lower {δ a b η : ℝ} (hd0 : 0 < δ) (hd1 : δ ≤ 1/4)
    (ha : 1 - δ - η ≤ a) (hb : b ≤ δ) :
    let r := (1-δ)/δ
    let L := 2*Real.log r
    MetricMinTest.Ddelta δ - L*η ≤
      L*a - Real.log r - ((1 + (Real.exp L-1)*b)/r-1) := by
  dsimp only
  let r := (1-δ)/δ
  let L := 2*Real.log r
  have hn : 0 < 1-δ := by linarith
  have hr : 0 < r := div_pos hn hd0
  have r1 : 1 ≤ r := (le_div_iff₀ hd0).2 (by linarith)
  have l0 : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg r1)
  have eL : Real.exp L = r^2 := by
    unfold L
    rw [show (2:ℝ) = 1+1 by norm_num, add_mul,one_mul,Real.exp_add,Real.exp_log hr,pow_two]
  have e1 : 0 ≤ Real.exp L-1 := by rw [eL]; nlinarith
  have hZ : (1+(Real.exp L-1)*δ)/r = 1 := by
    rw [eL]
    apply (div_eq_iff hr.ne').2
    unfold r
    field_simp
    ring
  have hQ : (1+(Real.exp L-1)*b)/r ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hb e1
    calc
      _ ≤ (1+(Real.exp L-1)*δ)/r := div_le_div_of_nonneg_right (by linarith) hr.le
      _ = _ := hZ
  have hD : MetricMinTest.Ddelta δ = (1-2*δ)*Real.log r := by
    have H : δ/(1-δ)=r⁻¹ := by unfold r; field_simp
    unfold MetricMinTest.Ddelta LimitedPriceChanges.LowerBound.klBer
    rw [show 1-(1-δ)=δ by ring,H,Real.log_inv]
    change (1-δ)*Real.log r + δ * -Real.log r = _
    ring
  change MetricMinTest.Ddelta δ - L*η ≤
    L*a - Real.log r - ((1 + (Real.exp L-1)*b)/r-1)
  rw [hD]
  have HA := mul_le_mul_of_nonneg_left ha l0
  dsimp only [L] at HA hQ ⊢
  linarith only [HA,hQ]

end MetricMinTest.Adapt
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

def finiteObsEquiv (ι : Type) (n : ℕ) :
    (ι × Fin n) ≃ Observations (fun _ : ι => n) where
  toFun := fun a => ⟨a.1,a.2⟩
  invFun := fun a => (a.1,a.2)
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨a,b⟩; rfl

def tableCylinder {ι : Type} (n : ℕ) (a : Table ι n) : Set (ι → ℕ → ℝ) :=
  observationCylinder (fun _ : ι => n) (a ∘ (finiteObsEquiv ι n).symm)

theorem tableCylinder_probability {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (a : Table ι n) :
    streamLaw (signedInstance p hp) (tableCylinder n a) =
      ENNReal.ofReal (productBinaryMass (fun i : ι × Fin n => p i.1) a) := by
  rw [tableCylinder, cylinder_probability]
  congr 1
  unfold productBinaryMass
  exact (finiteObsEquiv ι n).symm.prod_comp (fun i => binaryMass (p i.1) (a i))

theorem tableCylinder_disjoint {ι : Type} (n : ℕ) {a b : Table ι n} (h : a ≠ b) :
    Disjoint (tableCylinder n a) (tableCylinder n b) := by
  apply cylinders_disjoint
  intro E
  apply h
  funext i
  exact congrFun E ((finiteObsEquiv ι n) i)

theorem tableCylinder_cover {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∀ᵐ ω ∂streamLaw (signedInstance p hp), ∃ a : Table ι n, ω ∈ tableCylinder n a := by
  filter_upwards [signed_stream_ae p hp] with ω H
  obtain ⟨obs,hobs⟩ := exists_observation (fun _ => n) H
  refine ⟨obs ∘ finiteObsEquiv ι n,?_⟩
  simpa only [tableCylinder,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hobs

theorem scan_matches_cylinder {ι : Type} [DecidableEq ι]
    (T : Tester ι) (n : ℕ) (ξ : T.Ξ) (ω : ι → ℕ → ℝ) (a : Table ι n)
    (ha : ω ∈ tableCylinder n a) :
    scan T ξ ω n [] = run (padded a) n (canonicalTree T n ξ) (fun _ => 0) := by
  rw [canonical_matches]
  apply scan_local
  intro i k hk
  have B : k < n := by simpa using hk
  have H := ha i ⟨k,B⟩
  simpa [padded,B,finiteObsEquiv] using H

def treeFiber {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (t : Tree ι n) : Set T.Ξ :=
  {ξ | canonicalTree T n ξ = t}

noncomputable def treeWeight {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (t : Tree ι n) : ℝ :=
  (T.μξ (treeFiber T n t)).toReal

theorem weight_pos {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (t : Tree ι n) :
    0 ≤ treeWeight T n t := ENNReal.toReal_nonneg

theorem fiber_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ) (t : Tree ι n) :
    MeasurableSet (treeFiber T n t) :=
  canonicalTree_preimage T hT n {t}

theorem weight_total {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ) :
    (∑ t, treeWeight T n t) = 1 := by
  classical
  letI : IsProbabilityMeasure T.μξ := hT.1
  have hD : Pairwise (fun a b => Disjoint (treeFiber T n a) (treeFiber T n b)) := by
    intro a b hab
    exact disjoint_left.2 fun ξ hξ hξ' => hab (hξ.symm.trans hξ')
  have E : ⋃ t, treeFiber T n t = univ := by ext ξ; simp [treeFiber]
  have H := measure_iUnion (μ := T.μξ) hD (fiber_measurable T hT n)
  rw [E,measure_univ,tsum_fintype] at H
  have R := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_sum (fun t _ => measure_ne_top _ _),ENNReal.toReal_one] at R
  exact R.symm

theorem finite_joint_law {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ)
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (F : ℕ × Bool → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∫⁻ x, ENNReal.ofReal (F (scan T x.1 x.2 n []))
      ∂(T.μξ.prod (streamLaw (signedInstance p hp)))) =
      ENNReal.ofReal (∑ t, treeWeight T n t * (∑ a : Path n,
        mass p n t a * F (duration n t a, accepted n t a))) := by
  classical
  letI : IsProbabilityMeasure T.μξ := hT.1
  let V := streamLaw (signedInstance p hp)
  let μ := T.μξ.prod V
  let C (k : Tree ι n × Table ι n) : Set (T.Ξ × (ι → ℕ → ℝ)) :=
    treeFiber T n k.1 ×ˢ tableCylinder n k.2
  let m (k : Tree ι n × Table ι n) := F (run (padded k.2) n k.1 (fun _ => 0))
  have Cmeas (k : Tree ι n × Table ι n) : MeasurableSet (C k) :=
    (fiber_measurable T hT n k.1).prod (cylinder_measurable _ _)
  have AE : ∀ᵐ x ∂μ, ∃ a : Table ι n, x.2 ∈ tableCylinder n a := by
    have H := tableCylinder_cover p hp n
    apply (Measure.ae_prod_iff_ae_ae (μ := T.μξ) (ν := V) ?_).2
    · exact Filter.Eventually.of_forall fun _ => H
    · have hM : MeasurableSet (⋃ a : Table ι n, tableCylinder n a) :=
        MeasurableSet.iUnion (fun _ => cylinder_measurable _ _)
      convert hM.preimage measurable_snd using 1
      ext z; simp
  have eqAE : (fun x : T.Ξ × (ι → ℕ → ℝ) => ENNReal.ofReal (F (scan T x.1 x.2 n []))) =ᵐ[μ]
      fun x => ∑ k, (C k).indicator (fun _ => ENNReal.ofReal (m k)) x := by
    filter_upwards [AE] with x hx
    obtain ⟨a,ha⟩ := hx
    let k0 := (canonicalTree T n x.1,a)
    have H : x ∈ C k0 := ⟨rfl,ha⟩
    rw [Finset.sum_eq_single k0 (fun k _ hk => ?_) (by simp)]
    · rw [indicator_of_mem H]
      simp only [m,k0]
      rw [scan_matches_cylinder T n x.1 x.2 a ha]
    · apply indicator_of_notMem
      rintro ⟨hc,hd⟩
      apply hk
      apply Prod.ext
      · exact hc.symm
      · by_contra hab
        exact (disjoint_left.1 (tableCylinder_disjoint n hab) hd ha)
  change (∫⁻ x, _ ∂μ) = _
  rw [lintegral_congr_ae eqAE, lintegral_finsetSum _ (fun k _ => (measurable_const.indicator (Cmeas k)))]
  have Hlin (k : Tree ι n × Table ι n) := lintegral_indicator_const (μ := μ) (Cmeas k) (ENNReal.ofReal (m k))
  simp_rw [Hlin]
  have Cm (k : Tree ι n × Table ι n) : μ (C k) =
        ENNReal.ofReal (treeWeight T n k.1 * productBinaryMass (fun i : ι × Fin n => p i.1) k.2) := by
    unfold μ C V treeWeight
    rw [Measure.prod_prod,tableCylinder_probability, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [Cm]
  have Em (k : Tree ι n × Table ι n) : ENNReal.ofReal (m k) *
      ENNReal.ofReal (treeWeight T n k.1 * productBinaryMass (fun i : ι × Fin n => p i.1) k.2) =
      ENNReal.ofReal (m k * (treeWeight T n k.1 * productBinaryMass (fun i : ι × Fin n => p i.1) k.2)) :=
    (ENNReal.ofReal_mul (hF _)).symm
  simp_rw [Em]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hF _) (mul_nonneg (weight_pos T n k.1)
    (product_mass_nonneg _ (fun i => hp i.1) k.2)))]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [← distribution_of_run p n n t (fun _ => 0) (by simp) F,expectation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [Prod.fst, Prod.snd]
  ring

end MetricMinTest.Adapt
end


section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

noncomputable def mixedAcceptance {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (p : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ t, treeWeight T n t * acceptance p n t

noncomputable def mixedCount {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (p : ι → ℝ) (n : ℕ) (j : ι) : ℝ :=
  ∑ t, treeWeight T n t * expectedCount p j n t

theorem mixedCount_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (n : ℕ) (j : ι) :
    0 ≤ mixedCount T p n j :=
  Finset.sum_nonneg fun t _ => mul_nonneg (weight_pos T n t) (expectedCount_nonneg hp j n t)

def cutoffEvent {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) : Set (T.Ξ × (ι → ℕ → ℝ)) :=
  {x | T.Accepts x.1 x.2 ∧ T.stopTime x.1 x.2 ≤ n}

theorem cutoffEvent_meas {ι : Type} [DecidableEq ι] (T : Tester ι)
    {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ) :
    MeasurableSet (cutoffEvent T n) := by
  unfold cutoffEvent
  change MeasurableSet ({x : T.Ξ × (ι → ℕ → ℝ) | T.Accepts x.1 x.2} ∩ {x | T.stopTime x.1 x.2 ≤ n})
  refine hT.2.1.inter ?_
  simpa only [← ENat.toENNReal_coe, ENat.toENNReal_le] using measurableSet_le
    hT.2.2.1 (measurable_const (a := (n : ENNReal)))

theorem cutoff_measure_eq {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    (T.μξ.prod (streamLaw (signedInstance p hp))) (cutoffEvent T n) =
      ENNReal.ofReal (mixedAcceptance T p n) := by
  let F (a : ℕ × Bool) : ℝ := if a.2 then 1 else 0
  have H := finite_joint_law T hT n p hp F (by intro a; unfold F; split <;> norm_num)
  have E : (fun x : T.Ξ × (ι → ℕ → ℝ) => ENNReal.ofReal (F (scan T x.1 x.2 n []))) =
      (cutoffEvent T n).indicator (fun _ => (1 : ENNReal)) := by
    funext x
    have H := scan_accepted T x.1 x.2 n
    by_cases h : x ∈ cutoffEvent T n
    · simp [F,indicator_of_mem h,H.mpr h]
    · have h' : (scan T x.1 x.2 n []).2 ≠ true := fun h' => h (H.mp h')
      simp [F,indicator_of_notMem h,h']
  rw [E,lintegral_indicator_const (cutoffEvent_meas T hT n),one_mul] at H
  exact H

theorem count_le_expected {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (n : ℕ) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (∑ j, mixedCount T p n j) ≤
      ∫⁻ x, ((T.stopTime x.1 x.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw (signedInstance p hp))) := by
  let F (a : ℕ × Bool) : ℝ := (a.1 : ℝ)
  have H := finite_joint_law T hT n p hp F (fun a => Nat.cast_nonneg _)
  have E : (∑ j, mixedCount T p n j) =
      ∑ t, treeWeight T n t * ∑ a : Path n, mass p n t a * F (duration n t a, accepted n t a) := by
    unfold mixedCount
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum, expectedCount_total]
  rw [E,← H]
  apply lintegral_mono
  intro x
  simp only [F,ENNReal.ofReal_natCast,scan_duration]
  exact min_le_left _ _

theorem mixed_divergence_lower {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {cls neg pos : Set (Instance ι)} {δ η : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4))
    {p q : ι → ℝ} (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ha : 1-δ-η ≤ mixedAcceptance T p n) (hb : mixedAcceptance T q n ≤ δ) :
    Ddelta δ - (2*Real.log ((1-δ)/δ))*η ≤ ∑ j, mixedCount T p n j * bitKL (p j) (q j) := by
  let r := (1-δ)/δ
  let L := 2*Real.log r
  have hr : 0 < r := div_pos (by linarith [hδ.2]) hδ.1
  let A (t : Tree ι n) := acceptance p n t
  let B (t : Tree ι n) := acceptance q n t
  let w := treeWeight T n
  let S (a b : ℝ) := L*a - Real.log r - ((1 + (Real.exp L-1)*b)/r-1)
  have step (t : Tree ι n) : S (A t) (B t) ≤ divergence p q n t :=
    divergence_tangent hp hq n t L r hr
  have sums : ∑ t, w t = 1 := weight_total T hT n
  have E : (∑ t, w t * S (A t) (B t)) = S (mixedAcceptance T p n) (mixedAcceptance T q n) := by
    have E' (a b : ℝ) : S a b = L*a - ((Real.exp L-1)/r)*b - (Real.log r + 1/r - 1) := by
      unfold S; ring
    simp only [E',mul_sub,Finset.sum_sub_distrib]
    have F (x : Tree ι n → ℝ) (c : ℝ) :
        (∑ t, w t * (c*x t)) = c * ∑ t, w t * x t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [F,F,← Finset.sum_mul,sums,one_mul]
    simp only [mul_one,sums,mixedAcceptance,w,A,B]
  have D : (∑ t, w t * divergence p q n t) =
       ∑ j, mixedCount T p n j * bitKL (p j) (q j) := by
    unfold mixedCount
    simp_rw [divergence_eq_counts hp hq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have LB := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (step t) (weight_pos T n t))
  rw [E,D] at LB
  exact (delta_tangent_lower hδ.1 hδ.2 ha hb).trans LB

end MetricMinTest.Adapt
end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest
namespace Adapt

theorem cutoff_cover {ι : Type} [DecidableEq ι] (T : Tester ι) :
    (⋃ n, cutoffEvent T n) = {x : T.Ξ × (ι → ℕ → ℝ) | T.Accepts x.1 x.2} := by
  ext x
  simp only [Set.mem_iUnion,cutoffEvent,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,h,_⟩; exact h
  · rintro ⟨k,hn,ha⟩
    exact ⟨k,⟨k,hn,ha⟩,(iInf_le _ k).trans (iInf_le _ hn)⟩

theorem cutoff_mono {ι : Type} [DecidableEq ι] (T : Tester ι) :
    Monotone (cutoffEvent T) := by
  intro m n h x hx
  exact ⟨hx.1,hx.2.trans (by exact_mod_cast h)⟩

theorem positive_acceptance_approx {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4))
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1)
    (hC : signedInstance p hp ∈ cls) (hP : signedInstance p hp ∈ pos)
    {η : ℝ} (hη : 0 < η) :
    ∃ n, 1-δ-η ≤ mixedAcceptance T p n := by
  let μ := T.μξ.prod (streamLaw (signedInstance p hp))
  have ho : ENNReal.ofReal (1-δ) ≤ μ {x | T.Accepts x.1 x.2} := (hT.2.2.2 _ hC).2.2 hP
  rw [← cutoff_cover T, (cutoff_mono T).measure_iUnion] at ho
  by_contra! h
  have H := ho.trans (iSup_le (fun n => (cutoff_measure_eq T hT n p hp).le.trans
    (ENNReal.ofReal_le_ofReal (h n).le)))
  have hp0 : 0 < 1-δ := by linarith [hδ.2]
  rcases ENNReal.ofReal_le_ofReal_iff'.mp H with H|H <;> linarith

theorem negative_acceptance {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {cls neg pos : Set (Instance ι)} {δ : ℝ} (hT : MetricMinTest.Supplement.IsValidOn T cls neg pos δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4))
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1)
    (hC : signedInstance p hp ∈ cls) (hN : signedInstance p hp ∈ neg) (n : ℕ) :
    mixedAcceptance T p n ≤ δ := by
  apply (ENNReal.ofReal_le_ofReal_iff hδ.1.le).mp
  rw [← cutoff_measure_eq T hT n p hp]
  exact (measure_mono (fun _ hx => hx.1)).trans ((hT.2.2.2 _ hC).2.1 hN)

theorem zero_limit_on_interval {f : ℝ → ℝ} (hf : Continuous f) {b a : ℝ}
    (hb : 0 < b) (h : ∀ ε ∈ Ioc 0 b, a ≤ f ε) : a ≤ f 0 := by
  have hc : IsClosed {ε : ℝ | a ≤ f ε} := isClosed_le continuous_const hf
  have H : closure (Ioc 0 b) ⊆ {ε : ℝ | a ≤ f ε} := closure_minimal h hc
  exact H (by rw [closure_Ioc hb.ne]; exact ⟨le_rfl,hb.le⟩)

theorem zero_limit_le_on_interval {f : ℝ → ℝ} (hf : Continuous f) {b a : ℝ}
    (hb : 0 < b) (h : ∀ ε ∈ Ioc 0 b, f ε ≤ a) : f 0 ≤ a := by
  have hc : IsClosed {ε : ℝ | f ε ≤ a} := isClosed_le hf continuous_const
  have H : closure (Ioc 0 b) ⊆ {ε : ℝ | f ε ≤ a} := closure_minimal h hc
  exact H (by rw [closure_Ioc hb.ne]; exact ⟨le_rfl,hb.le⟩)


end Adapt
end MetricMinTest
end


end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
open MetricMinTest.Adapt

noncomputable def blockShift {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (γ Δ : β → ℝ) (j : ι) (ε : ℝ) (i : ι) : ℝ :=
  if i=j then γ (blk j)+ε else if blk i=blk j then max (γ (blk j)+ε-Δ (blk j)) 0 else 0

theorem blockShift_range {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (γ Δ : β → ℝ) (j : ι) (ε : ℝ) (i : ι)
    (hγ : ∀ C, 0 ≤ γ C) (hΔ : ∀ C, 0 ≤ Δ C) (hε : ε ∈ Set.Icc (0:ℝ) (γ (blk j))) :
    blockShift blk γ Δ j ε i ∈ Set.Icc (0:ℝ) (2*γ (blk i)) := by
  unfold blockShift
  split
  · rename_i h; subst i
    exact ⟨by linarith [hγ (blk j),hε.1],by linarith [hε.2]⟩
  · split
    · rename_i h
      rw [h]
      exact ⟨le_max_right _ _,max_le (by linarith [hΔ (blk j),hε.2]) (by linarith [hγ (blk j)])⟩
    · exact ⟨le_rfl,by linarith [hγ (blk i)]⟩

theorem blockShift_continuous {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (γ Δ : β → ℝ) (j i : ι) :
    Continuous (fun ε : ℝ => blockShift blk γ Δ j ε i) := by
  by_cases hij : i=j
  · simp only [blockShift,hij,if_true]; fun_prop
  · by_cases h : blk i=blk j
    · simp only [blockShift,hij,h,if_false,if_true]; fun_prop
    · simp only [blockShift,hij,h,if_false]; fun_prop

theorem blockShift_diameter {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (γ Δ : β → ℝ) (j : ι) (ε : ℝ)
    (hγ : ∀ C, 0 ≤ γ C) (hΔ : ∀ C, 0 ≤ Δ C) (hε : 0 ≤ ε) :
    ∀ i k, blk i=blk k →
      |(γ (blk i)-blockShift blk γ Δ j ε i)-(γ (blk k)-blockShift blk γ Δ j ε k)| ≤ Δ (blk i) := by
  intro i k h
  by_cases hi : blk i = blk j
  · have hk : blk k = blk j := h.symm.trans hi
    have B : γ (blk j)+ε - max (γ (blk j)+ε-Δ (blk j)) 0 ∈ Set.Icc (0:ℝ) (Δ (blk j)) := by
      exact ⟨sub_nonneg.mpr (max_le (by linarith [hΔ (blk j)]) (by linarith [hγ (blk j)])),
        by linarith [le_max_left (γ (blk j)+ε-Δ (blk j)) 0]⟩
    by_cases hij : i=j <;> by_cases hkj : k=j
    · simp [blockShift,hij,hkj,hΔ]
    · simp only [blockShift,hij,hkj,hi,hk,if_true,if_false]
      exact abs_le.mpr ⟨by linarith [B.2],by linarith [B.1,hΔ (blk j)]⟩
    · simp only [blockShift,hij,hkj,hi,hk,if_true,if_false]
      exact abs_le.mpr ⟨by linarith [B.1,hΔ (blk j)],by linarith [B.2]⟩
    · simp [blockShift,hij,hkj,hi,hk,hΔ]
  · have hk : blk k ≠ blk j := fun hh => hi (h.trans hh)
    have hij : i ≠ j := fun h => hi (congrArg blk h)
    have hkj : k ≠ j := fun h => hk (congrArg blk h)
    simp [blockShift,hij,hkj,hi,hk,h,hΔ]

theorem blockShift_bitKL {γ a : ℝ} (hγ : γ ∈ Set.Ioc (0:ℝ) (1/4))
    (ha : a ∈ Set.Icc (0:ℝ) (2*γ)) :
    let p := (1+γ)/2
    let q := (1+γ-a)/2
    q ∈ Set.Ioo (0:ℝ) 1 ∧ bitKL p q ≤ 2*a^2 := by
  intro p q
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := ⟨by dsimp [p]; linarith [hγ.1],by dsimp [p]; linarith [hγ.2]⟩
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := ⟨by dsimp [q]; linarith [ha.2,hγ.2],by dsimp [q]; linarith [ha.1,hγ.2]⟩
  have hden : 15/64 ≤ q*(1-q) := by
    have H := mul_nonneg (by linarith [ha.1] : 0 ≤ a) (by linarith [ha.2] : 0 ≤ 2*γ-a)
    have J := pow_le_pow_left₀ hγ.1.le hγ.2 2
    dsimp [q]; nlinarith only [H,J]
  have hdiff : p-q = a/2 := by dsimp [p,q]; ring
  refine ⟨hq,(bitKL_chi_upper hp hq).trans ?_⟩
  apply (div_le_iff₀ (mul_pos hq.1 (sub_pos.mpr hq.2))).mpr
  rw [hdiff]
  have H := mul_le_mul_of_nonneg_left hden (show 0 ≤ (2:ℝ)*a^2 by positivity)
  nlinarith only [H,sq_nonneg a]

end MetricMinTest.Supplement

end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

def blockFibre {ι β : Type} [Fintype ι] [DecidableEq β] (blk : ι → β) (C : β) : Finset ι :=
  Finset.univ.filter (fun i => blk i = C)

noncomputable def blockPlan {ι β : Type} [Fintype ι] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ) (C : β) : List (ι × ℝ × ℝ) := by
  classical
  exact if γ C ^ 2 ≤ ((blockFibre blk C).card:ℝ)*(max (γ C-Δ C) 0)^2 then
    [(Classical.choose (hblk C),Δ C,γ C-Δ C)]
  else (blockFibre blk C).toList.map (fun i => (i,0,γ C))

theorem blockPlan_properties {ι β : Type} [Fintype ι] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ) (C : β)
    (hγ : γ C ∈ Set.Ioc (0:ℝ) (1/4)) (hΔ : 0 ≤ Δ C) :
    let S := blockFibre blk C
    let n := (S.card:ℝ)
    let B := blockPlan blk hblk γ Δ C
    B ≠ [] ∧ B.length ≤ S.card ∧
    thresholdSeriesCost B ≤ 2*(n/(γ C^2+(n-1)*(max (γ C-Δ C) 0)^2)) ∧
    (∀ q ∈ B, blk q.1 = C ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ 1/4 ∧ q.2.1+q.2.2=γ C) ∧
    (∀ P : Instance ι, InBlockClass blk Δ P → ∀ i ∈ S, P.mean i < 0 →
      ∃ q ∈ B, P.mean q.1 ≤ q.2.1) := by
  classical
  intro S n B
  let j := Classical.choose (hblk C)
  have hj : blk j = C := Classical.choose_spec (hblk C)
  have hjS : j ∈ S := by simp [S,blockFibre,hj]
  have hN : 0 < S.card := Finset.card_pos.mpr ⟨j,hjS⟩
  have hn : (1:ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ S.card from hN)
  let g := max (γ C-Δ C) 0
  let D := γ C^2+(n-1)*g^2
  have hd : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ.1)
    (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg _))
  by_cases H : γ C ^ 2 ≤ n*g^2
  · have hg : 0 < g := by
      have h0 : 0 ≤ g := le_max_right _ _
      by_contra! h
      have hz := le_antisymm h h0
      rw [hz] at H
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at H
      exact (sq_pos_of_pos hγ.1).not_ge H
    have hgd : 0 < γ C-Δ C := by
      by_contra! hx
      simp [g,max_eq_right hx] at hg
    have hgEq : g = γ C-Δ C := max_eq_left hgd.le
    have hB : B = [(j,Δ C,γ C-Δ C)] := if_pos H
    rw [hB]
    refine ⟨by simp,by simpa using hN,?_,?_,?_⟩
    · change thresholdSeriesCost [(j,Δ C,γ C-Δ C)] ≤ 2*(n/D)
      simp only [thresholdSeriesCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← hgEq]
      have hDle : D ≤ 2*n*g^2 := by
        dsimp [D]
        nlinarith only [H,sq_nonneg g]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hd).mpr
      have h := mul_le_mul_of_nonneg_left hDle (inv_nonneg.mpr (sq_nonneg g))
      calc
        _ ≤ (g^2)⁻¹*(2*n*g^2) := h
        _ = _ := by field_simp [hg.ne']
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact ⟨hj,hΔ,hgd,by linarith [hγ.2],by ring⟩
    · intro P hP i hi hneg
      refine ⟨(j,Δ C,γ C-Δ C),by simp,?_⟩
      have hiC : blk i = C := by simpa [S,blockFibre] using hi
      have h := hP j i (hj.trans hiC.symm)
      rw [hj] at h
      dsimp
      linarith [le_abs_self (P.mean j-P.mean i)]
  · have hB : B = S.toList.map (fun i => (i,0,γ C)) := if_neg H
    rw [hB]
    refine ⟨?_,by simp,?_,?_,?_⟩
    · intro he
      have hlen := congrArg List.length he
      simp only [List.length_map,Finset.length_toList,List.length_nil] at hlen
      exact hN.ne' hlen
    · change thresholdSeriesCost (S.toList.map (fun i => (i,0,γ C))) ≤ 2*(n/D)
      have HS (xs : List ι) : (xs.map (fun _ => (γ C^2)⁻¹)).sum = (xs.length:ℝ)*(γ C^2)⁻¹ := by
        induction xs with
        | nil => simp
        | cons i xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,ih]; ring
      rw [show thresholdSeriesCost (S.toList.map (fun i => (i,0,γ C))) =
          n*(γ C^2)⁻¹ by simpa only [thresholdSeriesCost,List.map_map,Function.comp_def,Finset.length_toList,n] using HS S.toList]
      have hDle : D ≤ 2*γ C^2 := by dsimp [D]; nlinarith only [le_of_lt (lt_of_not_ge H),sq_nonneg g]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hd).mpr
      have h := mul_le_mul_of_nonneg_left hDle (show 0 ≤ n*(γ C^2)⁻¹ by positivity)
      calc
        _ ≤ (n*(γ C^2)⁻¹)*(2*γ C^2) := h
        _ = _ := by field_simp [hγ.1.ne']
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hq
      have hiC : blk i = C := by simpa [S,blockFibre] using hi
      exact ⟨hiC,le_rfl,hγ.1,hγ.2,zero_add _⟩
    · intro P hP i hi hneg
      exact ⟨(i,0,γ C),List.mem_map.2 ⟨i,Finset.mem_toList.2 hi,rfl⟩,hneg.le⟩

end MetricMinTest.Supplement

end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

noncomputable def blockSchedule {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ) : List (ι × ℝ × ℝ) :=
  Finset.univ.toList.flatMap (blockPlan blk hblk γ Δ)

theorem block_sum_toList {α R : Type} [AddCommMonoid R] (s : Finset α) (f : α → R) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change ((s.toList.map f : List R) : Multiset R).sum = _
  rw [← Multiset.map_coe,Finset.coe_toList]
  rfl

theorem blockSchedule_properties {ι β : Type} [Fintype ι] [Nonempty ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ)
    (hγ : ∀ C, γ C ∈ Set.Ioc (0:ℝ) (1/4)) (hΔ : ∀ C, 0 ≤ Δ C) :
    let B := blockSchedule blk hblk γ Δ
    B ≠ [] ∧ B.length ≤ Fintype.card ι ∧ thresholdSeriesCost B ≤ 2*blockWorkload blk γ Δ ∧
    (∀ q ∈ B, 0 ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ 1/4) ∧
    (∀ P : Instance ι, InBlockClass blk Δ P → IsViolating P → ∃ q ∈ B, P.mean q.1 ≤ q.2.1) ∧
    (∀ P : Instance ι, IsBlockPositive blk γ P → ∀ q ∈ B, q.2.1+q.2.2 ≤ P.mean q.1) := by
  classical
  intro B
  let bs := blockPlan blk hblk γ Δ
  let S := blockFibre blk
  let L : List β := Finset.univ.toList
  have Bdef : B = L.flatMap bs := rfl
  have prop (C : β) := blockPlan_properties blk hblk γ Δ C (hγ C) (hΔ C)
  have lengthBound (cs : List β) : (cs.flatMap bs).length ≤ (cs.map (fun C => (S C).card)).sum := by
    induction cs with
    | nil => simp
    | cons C cs ih =>
      simpa only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons] using
        Nat.add_le_add (prop C).2.1 ih
  let W (C : β) : ℝ := ((S C).card:ℝ)/(γ C^2+(((S C).card:ℝ)-1)*(max (γ C-Δ C) 0)^2)
  have costBound (cs : List β) : thresholdSeriesCost (cs.flatMap bs) ≤ 2*(cs.map W).sum := by
    induction cs with
    | nil => simp [thresholdSeriesCost]
    | cons C cs ih =>
      simp only [List.flatMap_cons,thresholdSeriesCost,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,mul_add]
      exact add_le_add (prop C).2.2.1 ih
  have hnonempty : B ≠ [] := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (prop (blk i)).1
    have H : q ∈ B := by rw [Bdef]; exact List.mem_flatMap.2 ⟨blk i,by simp [L],hq⟩
    exact fun hb => by simp [hb] at H
  refine ⟨hnonempty,?_,?_,?_,?_,?_⟩
  · rw [Bdef]
    refine (lengthBound L).trans ?_
    rw [show (L.map fun C => (S C).card).sum = ∑ C : β, (S C).card from block_sum_toList _ _]
    rw [← Finset.card_univ]
    exact le_of_eq (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset β)) (f := blk)
      (fun i _ => Finset.mem_univ _)).symm
  · rw [Bdef]
    refine (costBound L).trans ?_
    rw [show (L.map W).sum = ∑ C : β, W C from block_sum_toList _ _]
    rfl
  · intro q hq
    obtain ⟨C,_,hC⟩ := List.mem_flatMap.1 (Bdef ▸ hq)
    obtain ⟨_,h0,hp,hg,_⟩ := (prop C).2.2.2.1 q hC
    exact ⟨h0,hp,hg⟩
  · intro P hP hn
    obtain ⟨i,hi⟩ := hn
    have hin : i ∈ S (blk i) := by simp [S,blockFibre]
    obtain ⟨q,hq,hl⟩ := (prop (blk i)).2.2.2.2 P hP i hin hi
    exact ⟨q,by rw [Bdef]; exact List.mem_flatMap.2 ⟨blk i,by simp [L],hq⟩,hl⟩
  · intro P hP q hq
    obtain ⟨C,_,hC⟩ := List.mem_flatMap.1 (Bdef ▸ hq)
    obtain ⟨hC',_,_,_,he⟩ := (prop C).2.2.2.1 q hC
    rw [he,← hC']
    exact hP q.1

end MetricMinTest.Supplement

end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem blockShift_zero_sum {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (γ Δ : β → ℝ) (C : β) (w : ι → ℝ) :
    let S := blockFibre blk C
    let D := γ C^2+((S.card:ℝ)-1)*(max (γ C-Δ C) 0)^2
    (∑ j ∈ S, ∑ i : ι, w i*(blockShift blk γ Δ j 0 i)^2) = D * ∑ i ∈ S, w i := by
  classical
  intro S D
  let G := (max (γ C-Δ C) 0)^2
  have E (i : ι) : (∑ j ∈ S, w i*(blockShift blk γ Δ j 0 i)^2) =
      if i ∈ S then D*w i else 0 := by
    by_cases hi : i ∈ S
    · have hC : blk i = C := by simpa [S,blockFibre] using hi
      have H (j : ι) (hj : j ∈ S) :
          w i*(blockShift blk γ Δ j 0 i)^2 = w i*G + (if j=i then w i*(γ C^2-G) else 0) := by
        have hjC : blk j = C := by simpa [S,blockFibre] using hj
        by_cases hij : i=j
        · subst j
          simp only [blockShift,if_true,hC,add_zero]
          ring
        · simp only [blockShift,hij,Ne.symm hij,hC,hjC,if_true,if_false,add_zero,G]
      rw [if_pos hi,Finset.sum_congr rfl H,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      have HS : (∑ j ∈ S, if j=i then w i*(γ C^2-G) else 0) = w i*(γ C^2-G) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji; simp [hji]
        · exact fun h => (h hi).elim
      rw [HS]
      dsimp [D,G]
      ring
    · have hC : blk i ≠ C := by simpa [S,blockFibre] using hi
      rw [if_neg hi]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjC : blk j = C := by simpa [S,blockFibre] using hj
      have hij : i ≠ j := fun h => hC ((congrArg blk h).trans hjC)
      simp [blockShift,hij,hjC,hC]
  rw [Finset.sum_comm]
  simp_rw [E,← Finset.sum_filter]
  rw [Finset.mul_sum]
  congr 1
  ext i
  simp

theorem block_information_sum {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ) (hγ : ∀ C, 0 < γ C)
    (w : ι → ℝ) (K : ℝ)
    (h : ∀ j, K ≤ 2*(∑ i : ι, w i*(blockShift blk γ Δ j 0 i)^2)) :
    (K*blockWorkload blk γ Δ)/2 ≤ ∑ i, w i := by
  classical
  let S := blockFibre blk
  let D (C : β) := γ C^2+(((S C).card:ℝ)-1)*(max (γ C-Δ C) 0)^2
  have each (C : β) : K*(((S C).card:ℝ)/D C)/2 ≤ ∑ i ∈ S C, w i := by
    obtain ⟨i,hi⟩ := hblk C
    have hn0 : 1 ≤ (S C).card := Finset.card_pos.mpr ⟨i,by simp [S,blockFibre,hi]⟩
    have hn : (1:ℝ) ≤ ((S C).card:ℝ) := by exact_mod_cast hn0
    have hd : 0 < D C := add_pos_of_pos_of_nonneg (sq_pos_of_pos (hγ C))
      (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg _))
    have Z : ((S C).card:ℝ)*K ≤ 2*(D C*∑ i ∈ S C, w i) := by
      calc
        _ = ∑ _j ∈ S C, K := by simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ∑ j ∈ S C, 2*(∑ i : ι, w i*(blockShift blk γ Δ j 0 i)^2) :=
          Finset.sum_le_sum (fun j _ => h j)
        _ = _ := by rw [← Finset.mul_sum,blockShift_zero_sum]
    have hl : 0 < 2*D C := by positivity
    have H : ((S C).card:ℝ)*K/(2*D C) ≤ ∑ i ∈ S C, w i := by
      apply (div_le_iff₀ hl).mpr
      linarith only [Z]
    calc
      _ = ((S C).card:ℝ)*K/(2*D C) := by field_simp [hd.ne']
      _ ≤ _ := H

  calc
    _ = ∑ C : β, K*(((S C).card:ℝ)/D C)/2 := by
      unfold blockWorkload
      change K*(∑ C : β, ((S C).card:ℝ)/D C)/2 = _
      rw [Finset.mul_sum,Finset.sum_div]
    _ ≤ ∑ C : β, ∑ i ∈ S C, w i := Finset.sum_le_sum fun C _ => each C
    _ = ∑ i, w i := by
      exact Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset β)) (g := blk)
        (fun i _ => Finset.mem_univ _) w

end MetricMinTest.Supplement

end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem independentOutcome_cap {ι σ : Type} [DecidableEq ι]
    (as : List (IndependentStage ι σ × ℕ))
    (hcap : ∀ a ∈ as, ∀ x ω, (roundOutput a.1.test x ω).1 ≤ a.2) :
    ∀ (ξ : independentSeed (as.map Prod.fst)) (s : σ) (ω : Tape ι),
      (regionalOutcome (independentProgram (as.map Prod.fst)) ξ s ω).1 ≤ (as.map Prod.snd).sum := by
  induction as with
  | nil => intro ξ s ω; exact Nat.zero_le _
  | cons a as ih =>
    intro ξ s ω
    change (a.1.test.Ξ × independentSeed (as.map Prod.fst)) at ξ
    have H := ih (fun b hb => hcap b (List.mem_cons_of_mem _ hb))
    change (regionalOutcome (independentProgram (a.1::as.map Prod.fst)) ξ s ω).1 ≤
      a.2+(as.map Prod.snd).sum
    simp only [independentProgram,regionalOutcome]
    have tail (u : σ) (w : Tape ι) :
        (regionalOutcome ((independentProgram (as.map Prod.fst)).map
          (fun b => b.reseed (Prod.snd : a.1.test.Ξ × independentSeed (as.map Prod.fst) → _))) ξ u w).1 ≤
          (as.map Prod.snd).sum := by
      exact (congrArg Prod.fst (regionalOutcome_reseed (independentProgram (as.map Prod.fst))
        Prod.snd ξ u w)).trans_le (H ξ.2 u w)
    by_cases ha : a.1.enabled s = true
    · simp only [ha,if_true]
      exact Nat.add_le_add (hcap a (by simp) _ _) (tail _ _)
    · simp only [ha,Bool.false_eq_true,if_false]
      exact (tail s ω).trans (Nat.le_add_left _ _)

theorem thresholdSeries_stop_cap {ι : Type} [DecidableEq ι] (β : ℝ) (hβ : 0 < β)
    (cov : List (ι × ℝ × ℝ)) :
    let T := thresholdSeriesTester β cov
    let ns := cov.map fun q => ⌈32*(q.2.2^2)⁻¹*(β+Real.log (cov.length:ℝ))⌉₊
    ∀ ξ ω, T.stopTime ξ ω ≤ (ns.sum:ℕ∞) := by
  intro T ns
  let N (q : ι × ℝ × ℝ) := ⌈32*(q.2.2^2)⁻¹*(β+Real.log (cov.length:ℝ))⌉₊
  let t (q : ι × ℝ × ℝ) := certSingle q.1 q.2.2 q.2.1 β (N q)
  let a (q : ι × ℝ × ℝ) : IndependentStage ι Bool := ⟨t q,fun s => decide (s = true),fun _ b => b⟩
  let as := cov.map fun q => (a q,N q)
  have Hprog : as.map Prod.fst = seriesProgram true (cov.map t) := by
    simp [seriesProgram,as,a,List.map_map,Function.comp_def]
  let R := independentTester (as.map Prod.fst) true id
  have E : R = T := by
    unfold R
    rw [Hprog]
    rfl
  rw [← E]
  intro ξ ω
  have hc (q : ι × ℝ × ℝ) (x : (t q).Ξ) (w : Tape ι) : (t q).stopTime x w ≤ (N q:ℕ∞) := by
    cases x
    rw [(certSingle_physical q.1 w q.2.2 q.2.1 β hβ (N q)).1]
    exact min_le_right _ _
  have hp := independentProgram_properties (as.map Prod.fst)
    (fun s hs => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (by simpa only [as,List.map_map,Function.comp_def] using hs)
      exact (certSingle_ready q.1 q.2.2 q.2.1 β hβ (N q)).1)
    (fun s hs x w => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (by simpa only [as,List.map_map,Function.comp_def] using hs)
      exact ((hc q x w).trans_lt (ENat.natCast_lt_top _)).ne)
  have A := (regionalTester_physical (independentProgram (as.map Prod.fst)) hp.2
    (independentSeedLaw (as.map Prod.fst)) (fun _ => true) id ξ ω).2.1
  have B := congrArg Prod.fst (regionalOutcome_eq_abstract (independentProgram (as.map Prod.fst)) hp.2 ξ true ω)
  change (regionalOutcome (independentProgram (as.map Prod.fst)) ξ true ω).1 =
    (regionalAbstract (independentProgram (as.map Prod.fst)) ξ true ω).1.length at B
  have C := independentOutcome_cap as (fun b hb x w => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hb
    change firstStopIndex (t q) x w ≤ N q
    have H := hc q x w
    rw [stopTime_eq_firstStopIndex _ _ _ ((H.trans_lt (ENat.natCast_lt_top _)).ne)] at H
    exact_mod_cast H) ξ true ω
  change R.stopTime ξ ω = _ at A
  rw [A,← B]
  exact_mod_cast (show _ ≤ ns.sum by simpa only [as,ns,N,List.map_map,Function.comp_def] using C)

theorem thresholdSeries_count_budget {ι : Type} [DecidableEq ι] (β : ℝ) (hβ : 0 < β)
    (cov : List (ι × ℝ × ℝ)) (hcov : cov ≠ [])
    (hg : ∀ q ∈ cov, 0 < q.2.2 ∧ q.2.2 ≤ 1) :
    let T := thresholdSeriesTester β cov
    ∀ ξ ω, (T.stopTime ξ ω : ENNReal) ≤
      ENNReal.ofReal ((32*(β+Real.log (cov.length:ℝ))+1)*thresholdSeriesCost cov) := by
  intro T ξ ω
  let c (q : ι × ℝ × ℝ) := (q.2.2^2)⁻¹
  let L := β+Real.log (cov.length:ℝ)
  let N (q : ι × ℝ × ℝ) := ⌈32*c q*L⌉₊
  have hm : (1:ℝ) ≤ cov.length := by
    exact_mod_cast (show 1 ≤ cov.length from List.length_pos_iff.mpr hcov)
  have hL : 0 ≤ L := add_nonneg hβ.le (Real.log_nonneg hm)
  have a (q : ι × ℝ × ℝ) (hq : q ∈ cov) : (N q:ℝ) ≤ (32*L+1)*c q := by
    have hc : 1 ≤ c q := by
      dsimp [c]
      rw [← one_div,le_div_iff₀ (sq_pos_of_pos (hg q hq).1),one_mul]
      exact pow_le_one₀ (hg q hq).1.le (hg q hq).2
    have H := Nat.ceil_lt_add_one (show 0 ≤ 32*c q*L by dsimp [c]; positivity)
    dsimp [N]
    nlinarith only [H,hc]
  have hsum (C : List (ι × ℝ × ℝ)) (h : ∀ q ∈ C, q ∈ cov) :
      ((C.map N).sum:ℝ) ≤ (32*L+1)*thresholdSeriesCost C := by
    induction C with
    | nil => simp [thresholdSeriesCost]
    | cons q qs ih =>
      simp only [thresholdSeriesCost,List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact add_le_add (a q (h q (by simp))) (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
  have cap := thresholdSeries_stop_cap β hβ cov ξ ω
  refine (ENat.toENNReal_mono cap).trans ?_
  rw [ENat.toENNReal_coe,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hsum cov (fun _ H => H))

end MetricMinTest.Supplement

end

section
open MeasureTheory MetricMinTest
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem threshold_weighted_cap_on {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (neg pos : Set (Instance ι)) (C : ℝ) (hC : 1 ≤ C)
    (hbad : ∀ P : Instance ι, P ∈ neg →
      voteMass P T true ≤ ENNReal.ofReal (1/46))
    (hgood : ∀ P : Instance ι, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal (1/46))
    (hmean : ∀ P : Instance ι, P ∈ pos → stageCost P T ≤ ENNReal.ofReal ((17/2)*C)) :
    let N := ⌈30*C⌉₊
    let V := T.rejectAtCap N
    TraceReady V ∧ (∀ s ω, V.stopTime s ω ≤ (N:ℕ∞)) ∧
      (∀ P : Instance ι, P ∈ neg → voteMass P V true ≤ ENNReal.ofReal (1/46)) ∧
      (∀ P : Instance ι, P ∈ pos →
        voteMass P V false ≤ ENNReal.ofReal (1/46 + 17/60)) := by
  intro N V
  have hC0 := zero_lt_one.trans_le hC
  have hN : 30*C ≤ (N : ℝ) := Nat.le_ceil _
  have hNp : 0 < N := by
    exact_mod_cast (show (0:ℝ) < (N:ℝ) from (by positivity : 0 < 30*C).trans_le hN)
  have hcap (s : V.Ξ) (ω : Tape ι) : V.stopTime s ω ≤ (N:ℕ∞) :=
    rejectAtCap_stopTime_le T N s ω
  have hV : TraceReady V := ⟨rejectAtCap_hasBorelTrace T hT.1 N,
    fun s ω => ((hcap s ω).trans_lt (ENat.natCast_lt_top N)).ne,hT.2.2⟩
  refine ⟨hV,hcap,?_,?_⟩
  · intro P hn
    rw [voteMass_iff_accept P V hV]
    have hb := hbad P hn
    rw [voteMass_iff_accept P T hT] at hb
    exact (measure_mono (fun p h => ((rejectAtCap_accepts_iff T N p.1 p.2).1 h).1)).trans hb
  · intro P hp
    rw [voteMass_iff_reject P V hV]
    let μ := T.μξ.prod (streamLaw P)
    let A : Set (T.Ξ × Tape ι) := {p | ¬ T.Accepts p.1 p.2}
    let S : Set (T.Ξ × Tape ι) := {p | (N : ℕ∞) < T.stopTime p.1 p.2}
    have H : {p : T.Ξ × Tape ι | ¬ V.Accepts p.1 p.2} ⊆ A ∪ S := by
      intro p hp'
      have e := rejectAtCap_accepts_iff T N p.1 p.2
      exact (not_and_or.mp (mt e.mpr hp')).imp id (fun h => lt_of_not_ge h)
    have hA : μ A ≤ ENNReal.ofReal (1/46) := by
      rw [← voteMass_iff_reject P T hT]
      exact hgood P hp
    have hS : μ S ≤ ENNReal.ofReal ((17/2)*C/(30*C)) := by
      let f (p : T.Ξ × Tape ι) : ℝ≥0∞ := (T.stopTime p.1 p.2 : ℝ≥0∞)
      have hf : Measurable f := Tester.stopMeasurable_of_borelTrace T hT.1
      have hn0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNp.ne'
      have hntop : (N : ℝ≥0∞) ≠ ⊤ := by simp
      have hsub : S ⊆ {p | (N : ℝ≥0∞) ≤ f p} := fun p h =>
        ENat.toENNReal_mono (show (N : ℕ∞) ≤ T.stopTime p.1 p.2 from h.le)
      refine ((measure_mono hsub).trans
        (meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable hn0 hntop)).trans ?_
      apply (ENNReal.div_le_iff hn0 hntop).mpr
      refine (hmean P hp).trans ?_
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0 ≤ (17/2)*C/(30*C))]
      apply ENNReal.ofReal_le_ofReal
      have J := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ (17/2)*C/(30*C))
      rwa [div_mul_cancel₀ _ (by positivity : 30*C ≠ 0)] at J
    change μ {p : T.Ξ × Tape ι | ¬ V.Accepts p.1 p.2} ≤ _
    refine ((measure_mono H).trans (measure_union_le _ _)).trans ((add_le_add hA hS).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/46) (by positivity)]
    rw [show (17/2)*C/(30*C) = (17:ℝ)/60 by field_simp [hC0.ne']; ring]

theorem threshold_weighted_budget_on {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (hT : TraceReady T) (cls neg pos : Set (Instance ι)) (δ C : ℝ) (hC : 1 ≤ C)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4))
    (hbad : ∀ P : Instance ι, P ∈ neg →
      voteMass P T true ≤ ENNReal.ofReal (1/46))
    (hgood : ∀ P : Instance ι, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal (1/46))
    (hmean : ∀ P : Instance ι, P ∈ pos → stageCost P T ≤ ENNReal.ofReal ((17/2)*C)) :
    ∃ R : Tester ι, IsValidOn R cls neg pos δ ∧ ∀ ξ ω, (R.stopTime ξ ω : ℝ≥0∞) ≤
      ENNReal.ofReal (101*C*Real.log (1/δ)) := by
  let L := Real.log (1/δ)
  let N := ⌈30*C⌉₊
  let M := ⌈(5/2)*L⌉₊
  let V := T.rejectAtCap N
  let R := V.repeatWeighted 3 1 M
  obtain ⟨hV,hcap,hVbad,hVgood⟩ := threshold_weighted_cap_on T hT neg pos C hC hbad hgood hmean
  obtain ⟨hpow,hL⟩ := cover_weighted_power δ hδ
  have hR : IsValidOn R cls neg pos δ := repeatWeighted_valid_on V hV cls neg pos δ 3 1 M
    2 (8/5) (2/3) (by norm_num) (by norm_num) (1/46) (1/46 + 17/60)
    (by norm_num) (by norm_num) (by intro q hq; norm_num; linarith)
    (by intro q hq; norm_num; linarith) hδ.1.le hVbad hVgood hpow
  have hrstop (ξ : R.Ξ) (ω : Tape ι) : R.stopTime ξ ω ≤ ((M*N : ℕ) : ℕ∞) := by
    rw [(repeatWeighted_physical V hV.2.1 3 1 M ξ ω).2.1]
    exact_mod_cast abstractRounds_len_bound V N hV.2.1 hcap M ξ ω
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hL0 : 0 ≤ L := by linarith
  have HN : (N : ℝ) ≤ 31*C := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 30*C by positivity)
    dsimp [N]
    linarith
  have HM : (M : ℝ) ≤ (13/4:ℝ)*L := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ (5/2)*L by positivity)
    dsimp [M]
    linarith
  have hcast : ((M*N : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (101*C*L) := by
    rw [← ENNReal.ofReal_natCast,Nat.cast_mul,mul_comm]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul HN HM (Nat.cast_nonneg _) (by positivity)).trans ?_
    have Hb := mul_nonneg hC0 hL0
    nlinarith only [Hb]
  exact ⟨R,hR,fun ξ ω => (ENat.toENNReal_mono (hrstop ξ ω)).trans
    (by simpa only [ENat.toENNReal_coe] using hcast)⟩


end MetricMinTest.Supplement

end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement

theorem block_valid_of_trace {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι) (hT : TraceReady T)
    (cls neg pos : Set (Instance ι)) (δ : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hbad : ∀ P ∈ cls, P ∈ neg → voteMass P T true ≤ ENNReal.ofReal δ)
    (hgood : ∀ P ∈ cls, P ∈ pos → voteMass P T false ≤ ENNReal.ofReal δ) :
    IsValidOn T cls neg pos δ := by
  refine ⟨hT.2.2,Tester.acceptMeasurable_of_borelTrace T hT.1,
     Tester.stopMeasurable_of_borelTrace T hT.1,fun P hp => ⟨?_,?_,?_⟩⟩
  · have E : {p : T.Ξ × Tape ι | T.stopTime p.1 p.2 = ⊤} = ∅ := by
      ext p
      simp [hT.2.1 _ _]
    rw [E,measure_empty]
  · intro hn
    rw [← voteMass_iff_accept P T hT]
    exact hbad P hp hn
  · intro H
    rw [← voteMass_iff_accept P T hT]
    exact voteMass_true_ge_of_false_le P T hT hδ (hgood P hp H)

theorem block_exact_upper {ι β : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ)
    (hγ : ∀ C, γ C ∈ Set.Ioc (0:ℝ) (1/4)) (hΔ : ∀ C, 0 ≤ Δ C) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    let cls : Set (Instance ι) := {P | InBlockClass blk Δ P}
    let neg : Set (Instance ι) := {P | IsViolating P}
    let pos : Set (Instance ι) := {P | IsBlockPositive blk γ P}
    let H := blockWorkload blk γ Δ
    let L := Real.log (1/δ)
    (∃ T : Tester ι, IsValidOn T cls neg pos δ ∧
      (⨆ (P : Instance ι) (_ : P ∈ cls ∧ P ∈ pos), stageCost P T) ≤ ENNReal.ofReal (5*H*L) ∧
      ∀ ξ ω, (T.stopTime ξ ω : ENNReal) ≤
        ENNReal.ofReal (66*H*Real.log ((Fintype.card ι:ℝ)/δ))) ∧
    (∃ T : Tester ι, IsValidOn T cls neg pos δ ∧
      ∀ ξ ω, (T.stopTime ξ ω : ENNReal) ≤ ENNReal.ofReal (840*H*L)) := by
  classical
  intro cls neg pos H L
  let R := Real.log ((Fintype.card ι:ℝ)/δ)
  let B := blockSchedule blk hblk γ Δ
  let C := thresholdSeriesCost B
  obtain ⟨hne,hn,hcost,hr,hbad,hgood⟩ := blockSchedule_properties blk hblk γ Δ hγ hΔ
  have HC : C ≤ 2*H := hcost
  have hC : 1 ≤ C := by
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil B hne
    calc
      _ ≤ (q.2.2^2)⁻¹ := by
        rw [← one_div,le_div_iff₀ (sq_pos_of_pos (hr q hq).2.1),one_mul]
        exact pow_le_one₀ (hr q hq).2.1.le (by linarith [(hr q hq).2.2])
      _ ≤ C := by
        unfold C thresholdSeriesCost
        apply List.single_le_sum
        · intro z hz
          obtain ⟨s,_,rfl⟩ := List.mem_map.1 hz
          positivity
        · exact List.mem_map.2 ⟨q,hq,rfl⟩
  have hH : 0 ≤ H := by linarith
  have hm : 0 < (B.length:ℝ) := by
    exact_mod_cast List.length_pos_iff.mpr hne
  have hK : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hK1 : (1:ℝ) ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hLog : L+Real.log (B.length:ℝ) ≤ R := by
    dsimp [L,R]
    rw [Real.log_div hK.ne' hδ.1.ne',Real.log_div one_ne_zero hδ.1.ne',Real.log_one]
    have H := Real.log_le_log hm (show (B.length:ℝ) ≤ (Fintype.card ι:ℝ) by exact_mod_cast hn)
    linarith
  have hL : (4/3:ℝ) ≤ L := (d3_probability_rounding δ hδ).2.2
  have hLp : 0 < L := by linarith
  have hM : (1:ℝ) ≤ (B.length:ℝ) := by exact_mod_cast (show 1 ≤ B.length from List.length_pos_iff.mpr hne)
  have hRp : 1 ≤ R := by linarith [Real.log_nonneg hM]
  have hδeq : Real.exp (-L) = δ := by
    dsimp [L]
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hδ.1),one_div,inv_inv]
  let T := thresholdSeriesTester L B
  have hB := thresholdSeries_prob_cost L (1/4) hLp (by norm_num) B hne hr cls neg pos hbad
    (fun P _ hp => hgood P hp)
  have hT : IsValidOn T cls neg pos δ := block_valid_of_trace T hB.1 cls neg pos δ
    ⟨hδ.1.le,by linarith [hδ.2]⟩
    (fun P hP hn => by rw [← hδeq]; exact hB.2.1 P hP hn)
    (fun P hP hp => by rw [← hδeq]; exact hB.2.2.1 P hP hp)
  refine ⟨⟨T,hT,?_,?_⟩,?_⟩
  · refine iSup_le fun P => iSup_le fun hP => (hB.2.2.2 P hP.1 hP.2).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 2*(L+1/4)*C ≤ 5*H*L
    refine (mul_le_mul_of_nonneg_left HC (by positivity)).trans ?_
    have A := mul_le_mul_of_nonneg_right (show 4*(L+1/4) ≤ 5*L by linarith) hH
    linarith only [A]
  · intro ξ ω
    have V := thresholdSeries_count_budget L hLp B hne
      (fun q hq => ⟨(hr q hq).2.1,by linarith [(hr q hq).2.2]⟩) ξ ω
    refine V.trans (ENNReal.ofReal_le_ofReal ?_)
    change (32*(L+Real.log (B.length:ℝ))+1)*C ≤ 66*H*R
    have H1 := mul_le_mul_of_nonneg_right (show 32*(L+Real.log (B.length:ℝ))+1 ≤ 32*R+1 by linarith) (by linarith : 0 ≤ C)
    refine H1.trans ((mul_le_mul_of_nonneg_left HC (by linarith)).trans ?_)
    have H2 := mul_le_mul_of_nonneg_right (show 32*R+1 ≤ 33*R by linarith) (by linarith : 0 ≤ 2*H)
    linarith only [H2]
  · let U := thresholdSeriesTester 4 B
    have hU := thresholdSeries_prob_cost 4 (1/4) (by norm_num) (by norm_num) B hne
      hr cls neg pos hbad (fun P _ hp => hgood P hp)
    let bad := cls ∩ neg
    let good := cls ∩ pos
    have E : Real.exp (-4) ≤ (1/46:ℝ) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 exp_four_ge_fortySix
    obtain ⟨W,hW,hcap⟩ := threshold_weighted_budget_on U hU.1 cls bad good δ C hC hδ
      (fun P hp => (hU.2.1 P hp.1 hp.2).trans (ENNReal.ofReal_le_ofReal E))
      (fun P hp => (hU.2.2.1 P hp.1 hp.2).trans (ENNReal.ofReal_le_ofReal E))
      (fun P hp => by simpa only [C,U,show (2*(4+1/4):ℝ)=17/2 by norm_num] using hU.2.2.2 P hp.1 hp.2)
    refine ⟨W,⟨hW.1,hW.2.1,hW.2.2.1,?_⟩,?_⟩
    · intro P hP
      obtain ⟨hs,hn,hp⟩ := hW.2.2.2 P hP
      exact ⟨hs,fun h => hn ⟨hP,h⟩,fun h => hp ⟨hP,h⟩⟩
    · intro ξ ω
      refine (hcap ξ ω).trans (ENNReal.ofReal_le_ofReal ?_)
      change 101*C*L ≤ 840*H*L
      exact mul_le_mul_of_nonneg_right (by linarith only [HC,hH]) hLp.le

end MetricMinTest.Supplement

end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
open MetricMinTest.Adapt

theorem block_exact_lower {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ)
    (hγ : ∀ C, γ C ∈ Set.Ioc (0:ℝ) (1/4)) (hΔ : ∀ C, 0 ≤ Δ C) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4))
    (T : Tester ι) (hT : IsValidOn T {P | InBlockClass blk Δ P}
      {P | IsViolating P} {P | IsBlockPositive blk γ P} δ)
    (P0 : Instance ι) (hLaw : ∀ i, P0.law i = signedBernoulli (γ (blk i))) :
    ENNReal.ofReal (Ddelta δ * blockWorkload blk γ Δ / 2) ≤
      ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P0)) := by
  classical
  let p (i : ι) := (1+γ (blk i))/2
  have hp (i : ι) : p i ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by dsimp [p]; linarith [(hγ (blk i)).1],by dsimp [p]; linarith [(hγ (blk i)).2]⟩
  have hp' (i : ι) : p i ∈ Set.Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hp i)
  let P := signedInstance p hp'
  have hP (i : ι) : P.mean i = γ (blk i) := by rw [signed_instance_mean]; dsimp [p]; ring
  have hPc : InBlockClass blk Δ P := by
    intro i j h
    rw [hP,hP,h,sub_self,abs_zero]
    exact hΔ _
  have hPp : IsBlockPositive blk γ P := fun i => (hP i).ge
  have hEq : P0 = P := by
    refine twoLaw_instance_ext P0 P fun i => (hLaw i).trans ?_
    change signedBernoulli (γ (blk i)) = signedBern ((1+γ (blk i))/2)
    unfold signedBernoulli signedBern
    rw [show 1-(1+γ (blk i))/2 = (1-γ (blk i))/2 by ring]
  rw [hEq]
  let E := ∫⁻ x, ((T.stopTime x.1 x.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P))
  change _ ≤ E
  by_cases hE : E = ⊤
  · simp [hE]
  have hEr := ENNReal.ofReal_toReal hE
  let L := 2*Real.log ((1-δ)/δ)
  let target (ζ : ℝ) := (Ddelta δ-L*ζ)*blockWorkload blk γ Δ/2
  have W (ζ : ℝ) (hζ : ζ ∈ Set.Ioc (0:ℝ) 1) : target ζ ≤ E.toReal := by
    obtain ⟨n,hna⟩ := positive_acceptance_approx T hT hδ p hp' hPc hPp hζ.1
    let w (i : ι) := mixedCount T p n i
    have Hsum : ∑ i,w i ≤ E.toReal := by
      have H := count_le_expected T hT n p hp'
      change ENNReal.ofReal (∑ i,w i) ≤ E at H
      rw [← hEr] at H
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H
    have each (j : ι) : Ddelta δ-L*ζ ≤ 2*(∑ i : ι,w i*(blockShift blk γ Δ j 0 i)^2) := by
      let F (ε : ℝ) := 2*(∑ i : ι,w i*(blockShift blk γ Δ j ε i)^2)
      have hF : Continuous F := by
        unfold F
        exact continuous_const.mul (continuous_finset_sum _ (fun i _ =>
          continuous_const.mul ((blockShift_continuous blk γ Δ j i).pow 2)))
      have H (ε : ℝ) (he : ε ∈ Set.Ioc (0:ℝ) (γ (blk j))) : Ddelta δ-L*ζ ≤ F ε := by
        let a := blockShift blk γ Δ j ε
        let q (i : ι) := (1+γ (blk i)-a i)/2
        have ha (i : ι) : a i ∈ Set.Icc (0:ℝ) (2*γ (blk i)) :=
          blockShift_range blk γ Δ j ε i (fun C => (hγ C).1.le) hΔ ⟨he.1.le,he.2⟩
        have hq (i : ι) : q i ∈ Set.Ioo (0:ℝ) 1 := (blockShift_bitKL (hγ (blk i)) (ha i)).1
        have hq' (i : ι) : q i ∈ Set.Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hq i)
        let Q := signedInstance q hq'
        have hQ (i : ι) : Q.mean i = γ (blk i)-a i := by
          rw [signed_instance_mean]; dsimp [q]; ring
        have hQc : InBlockClass blk Δ Q := by
          intro i k h
          rw [hQ,hQ]
          exact blockShift_diameter blk γ Δ j ε (fun C => (hγ C).1.le) hΔ he.1.le i k h
        have hQn : IsViolating Q := by
          refine ⟨j,?_⟩
          rw [hQ]
          simp only [a,blockShift,if_true]
          linarith [he.1]
        have Hq := negative_acceptance T hT hδ q hq' hQc hQn n
        refine (mixed_divergence_lower T hT hδ hp hq n hna Hq).trans ?_
        change (∑ i,w i*bitKL (p i) (q i)) ≤ F ε
        calc
          _ ≤ ∑ i,w i*(2*(a i)^2) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (blockShift_bitKL (hγ (blk i)) (ha i)).2
              (mixedCount_nonneg T hp n i)
          _ = F ε := by
            dsimp [F,a]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _; ring
      exact zero_limit_on_interval hF (hγ (blk j)).1 H
    exact (block_information_sum blk hblk γ Δ (fun C => (hγ C).1) w _ each).trans Hsum
  have hCont : Continuous target := by unfold target; fun_prop
  have H := zero_limit_le_on_interval hCont (by norm_num : (0:ℝ) < 1) W
  rw [← hEr]
  apply ENNReal.ofReal_le_ofReal
  simpa [target] using H

theorem block_workload_nonneg {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ) (hγ : ∀ C, 0 < γ C) :
    0 ≤ blockWorkload blk γ Δ := by
  unfold blockWorkload
  apply Finset.sum_nonneg
  intro C hC
  obtain ⟨i,hi⟩ := hblk C
  have hn : (1:ℝ) ≤ ((Finset.univ.filter (fun i => blk i = C)).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (Finset.univ.filter (fun i => blk i = C)).card from
      Finset.card_pos.mpr ⟨i,by simp [hi]⟩)
  exact div_nonneg (by positivity)
    (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg _)))

theorem block_numeric_lower {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (blk : ι → β) (hblk : Surjective blk) (γ Δ : β → ℝ) (hγ : ∀ C, 0 < γ C)
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/4)) :
    blockWorkload blk γ Δ * Real.log (1/δ)/8 ≤ Ddelta δ*blockWorkload blk γ Δ/2 := by
  have H := mul_le_mul_of_nonneg_right (MetricDeltaBound.delta_lower hδ.1 hδ.2)
    (block_workload_nonneg blk hblk γ Δ hγ)
  linarith only [H]

end MetricMinTest.Supplement

end

set_option maxHeartbeats 1500000
open MeasureTheory MetricMinTest MetricMinTest.Supplement
open scoped ENNReal
theorem solution {ι β : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] (blk : ι → β) (hblk : Function.Surjective blk) (γC ΔC : β → ℝ)
    (hγC : ∀ C, γC C ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hΔC : ∀ C, 0 ≤ ΔC C) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    (∃ T : Tester ι,
      IsValidOn T {P | InBlockClass blk ΔC P} {P | IsViolating P} {P | IsBlockPositive blk γC P} δ ∧
      (⨆ (P : Instance ι) (_ : InBlockClass blk ΔC P ∧ IsBlockPositive blk γC P),
        ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P))) ≤
        ENNReal.ofReal (5 * blockWorkload blk γC ΔC * Real.log (1 / δ)) ∧
      ∀ ξ ω, ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (66 * blockWorkload blk γC ΔC * Real.log ((Fintype.card ι : ℝ) / δ))) ∧
    (∃ T : Tester ι,
      IsValidOn T {P | InBlockClass blk ΔC P} {P | IsViolating P} {P | IsBlockPositive blk γC P} δ ∧
      ∀ ξ ω, ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal (840 * blockWorkload blk γC ΔC * Real.log (1 / δ))) ∧
    (∀ T : Tester ι,
      IsValidOn T {P | InBlockClass blk ΔC P} {P | IsViolating P} {P | IsBlockPositive blk γC P} δ →
      ∀ P : Instance ι, (∀ i, P.law i = signedBernoulli (γC (blk i))) →
        ENNReal.ofReal (Ddelta δ * blockWorkload blk γC ΔC / 2) ≤
          ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P))) ∧
    blockWorkload blk γC ΔC * Real.log (1 / δ) / 8 ≤ Ddelta δ * blockWorkload blk γC ΔC / 2 := by
  obtain ⟨hUpper,hBudget⟩ := block_exact_upper blk hblk γC ΔC hγC hΔC δ hδ
  exact ⟨hUpper,hBudget,
    fun T hT P hP => block_exact_lower blk hblk γC ΔC hγC hΔC δ hδ T hT P hP,
    block_numeric_lower blk hblk γC ΔC (fun C => (hγC C).1) δ hδ⟩
#print axioms solution
