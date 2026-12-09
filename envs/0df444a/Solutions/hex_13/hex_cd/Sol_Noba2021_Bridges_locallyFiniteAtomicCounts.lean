-- Prove2me | solution 1 for Noba2021.Bridges.locallyFiniteAtomicCounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:27:06.913111+00:00
-- url     : https://prove2.me/submissions/a473e44e-2101-4acb-8408-b244bd675919

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (A : Set (ℝ≥0 × ℝ))
    (hLocal : ∀ t : ℝ≥0, {a∈A | a.1≤t}.Finite) :
    let M := Measure.sum (fun a : A => Measure.dirac a.val)
    (∀ S : Set (ℝ≥0 × ℝ), NullMeasurableSet S M) ∧
    ∀ (t : ℝ≥0) (S : Set (ℝ≥0 × ℝ)), (∀ a∈S, a.1≤t) → ∃ n : ℕ, M S=(n:ℝ≥0∞) := by
  classical
  dsimp only
  let M := Measure.sum (fun a : A => Measure.dirac a.val)
  have he : A = ⋃ t : ℕ, {a∈A | a.1≤(t:ℝ≥0)} := by
    ext a
    refine ⟨fun ha => ?_,fun h => ?_⟩
    · obtain ⟨n,hn⟩ := exists_nat_ge a.1
      exact mem_iUnion.mpr ⟨n,ha,hn⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact hn.1
  have hc : A.Countable := by rw [he]; exact countable_iUnion (fun t => (hLocal t).countable)
  letI : Countable A := hc.to_subtype
  have hM : M Aᶜ = 0 := by
    apply Measure.sum_apply_eq_zero.mpr
    intro a
    rw [Measure.dirac_apply]
    exact indicator_of_notMem (notMem_compl_iff.mpr a.2) _
  refine ⟨?_,?_⟩
  · intro S
    have H := (hc.mono (inter_subset_right : S∩A ⊆ A)).measurableSet.nullMeasurableSet (μ:=M)
    have hAE : ∀ᵐ a ∂M, a∈A := by rw [ae_iff]; exact hM
    apply H.congr
    filter_upwards [hAE] with a ha
    apply propext
    change (a ∈ S ∧ a ∈ A) ↔ a ∈ S
    exact ⟨And.left,fun h => ⟨h,ha⟩⟩
  · intro t S hSt
    have hF : {a : A | a.val∈S}.Finite := by
      apply Set.Finite.of_finite_image (f:=Subtype.val)
      · exact (hLocal t).subset (by
          rintro s ⟨a,ha,rfl⟩
          exact ⟨a.2,hSt _ ha⟩)
      · exact Subtype.val_injective.injOn
    let B := hF.toFinset
    refine ⟨B.card,?_⟩
    change M S=_
    rw [show M=Measure.sum (fun a : A => Measure.dirac a.val) from rfl, Measure.sum_apply_of_countable,
      tsum_eq_sum (s:=B) (fun a ha => by
        rw [Measure.dirac_apply,indicator_of_notMem (by simpa [B] using ha)])]
    have hn (a : A) (ha : a∈B) : Measure.dirac a.val S=1 :=
      Measure.dirac_apply_of_mem (by simpa [B] using ha)
    rw [Finset.sum_congr rfl hn]
    simp
