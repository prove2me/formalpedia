-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.brownian_increments_iid_normal_indep_prm
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T16:37:48.924786+00:00
-- url     : https://prove2.me/submissions/a900b18d-6b04-44b3-8856-45d7a15b5f91

import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

/-- Finite-set intersection over an inserted index splits off the new factor. -/
theorem biInter_insert_eq {Ω₀ : Type*} {ι : Type*} {s : Finset ι} {a : ι} (ha : a ∉ s)
    {f : ι → Set Ω₀} :
    (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha', h'⟩ i (rfl | hi)
    · exact ha'
    · exact h' i hi

theorem _root_.solution
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    (hBN : ProbabilityTheory.Indep
      (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance)
      (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ Z : ℕ → Ω₀ → ℝ,
      (∀ n, Measurable (Z n)) ∧
      ProbabilityTheory.iIndepFun Z P ∧
      (∀ n, ProbabilityTheory.HasLaw (Z n) (ProbabilityTheory.gaussianReal 0 1) P) ∧
      ProbabilityTheory.Indep
        (⨆ n : ℕ, MeasurableSpace.comap (Z n) inferInstance)
        (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
          MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by
  classical
  -- The witness: unit increments of `B`.
  set Z : ℕ → Ω₀ → ℝ := fun n ω => B.W ((n : ℝ) + 1) ω - B.W (n : ℝ) ω with hZdef
  have hZmeas : ∀ n, Measurable (Z n) := fun n =>
    (B.measurable_eval _).sub (B.measurable_eval _)
  -- Each `W s` is measurable w.r.t. any σ-algebra containing `comap (W s)`.
  have hW : ∀ (m : ℕ) (s : ℝ), s ≤ (m : ℝ) →
      Measurable[⨆ j ∈ Set.Iic (m : ℝ), MeasurableSpace.comap (B.W j) inferInstance] (B.W s) :=
    fun m s hs =>
      (comap_measurable (B.W s)).mono
        ((le_iSup (fun _ : s ∈ Set.Iic (m : ℝ) =>
            MeasurableSpace.comap (B.W s) inferInstance) (Set.mem_Iic.mpr hs)).trans
          (le_iSup (fun j => ⨆ _ : j ∈ Set.Iic (m : ℝ),
            MeasurableSpace.comap (B.W j) inferInstance) s)) le_rfl
  have hZpast : ∀ (m : ℕ) (i : ℕ), i < m →
      Measurable[⨆ j ∈ Set.Iic (m : ℝ), MeasurableSpace.comap (B.W j) inferInstance] (Z i) := by
    intro m i hi
    have hi1 : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le
    have hi2 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
    exact (hW m _ hi2).sub (hW m _ hi1)
  -- Finite-set product identity, by induction on the range bound.
  have key : ∀ (m : ℕ) (s : Finset ℕ), s ⊆ Finset.range m →
      ∀ {t : ℕ → Set ℝ}, (∀ i ∈ s, MeasurableSet (t i)) →
        P (⋂ i ∈ s, Z i ⁻¹' t i) = ∏ i ∈ s, P (Z i ⁻¹' t i) := by
    intro m
    induction m with
    | zero =>
      intro s hs t ht
      have hs0 : s = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := hs hi
        simp at this
      rw [hs0]
      simp
    | succ m ih =>
      intro s hs t ht
      by_cases hm : m ∈ s
      · have hs'sub : s.erase m ⊆ Finset.range m := by
          intro i hi
          have hi2 := hs (Finset.mem_of_mem_erase hi)
          simp only [Finset.mem_range] at hi2 ⊢
          have him : i ≠ m := Finset.ne_of_mem_erase hi
          omega
        have hseq : s = insert m (s.erase m) := (Finset.insert_erase hm).symm
        have hpast : MeasurableSet[⨆ j ∈ Set.Iic (m : ℝ),
              MeasurableSpace.comap (B.W j) inferInstance]
            (⋂ i ∈ s.erase m, Z i ⁻¹' t i) := by
          apply MeasurableSet.biInter (Set.Finite.countable (Finset.finite_toSet (s.erase m)))
          intro i hi
          have him : i < m := by
            have := hs'sub hi
            simpa using this
          exact hZpast m i him (ht i (Finset.mem_of_mem_erase hi))
        have hincr : MeasurableSet[MeasurableSpace.comap
              (fun ω => B.W ((m : ℝ) + 1) ω - B.W (m : ℝ) ω) inferInstance]
            (Z m ⁻¹' t m) :=
          (comap_measurable _) (ht m hm)
        have hInd := B.joint_increment_independent
          (show (0 : ℝ) ≤ (m : ℝ) by positivity)
          (show (m : ℝ) < (m : ℝ) + 1 by linarith)
        have hsplit := (ProbabilityTheory.Indep_iff _ _ _).mp hInd
          (⋂ i ∈ s.erase m, Z i ⁻¹' t i) (Z m ⁻¹' t m) hpast hincr
        have hinter : (⋂ i ∈ s, Z i ⁻¹' t i)
            = (⋂ i ∈ s.erase m, Z i ⁻¹' t i) ∩ (Z m ⁻¹' t m) := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_inter_iff]
          constructor
          · intro h
            constructor
            · intro i hi
              exact h i (Finset.mem_of_mem_erase hi)
            · exact h m hm
          · rintro ⟨h', hm⟩ i hi
            rw [hseq, Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · exact hm
            · by_cases him : i = m
              · subst him; exact hm
              · exact h' i hi
        rw [hinter, hsplit, ih (s.erase m) hs'sub (fun i hi => ht i (Finset.mem_of_mem_erase hi))]
        conv_rhs => rw [hseq]
        rw [Finset.prod_insert (Finset.notMem_erase m s), mul_comm]
      · have hs' : s ⊆ Finset.range m := by
          intro i hi
          have hi2 := hs hi
          simp only [Finset.mem_range] at hi2 ⊢
          have him : i ≠ m := fun h => hm (h ▸ hi)
          omega
        exact ih s hs' ht
  refine ⟨Z, hZmeas, ?_, ?_, ?_⟩
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S t ht
    obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range S
    exact key m S hm ht
  · intro n
    have hgauss := B.increment_gaussian (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      (show (n : ℝ) < (n : ℝ) + 1 by linarith)
    have hvar : (⟨(n : ℝ) + 1 - (n : ℝ), by linarith⟩ : ℝ≥0) = 1 := by
      apply Subtype.ext
      show ((n : ℝ) + 1 - (n : ℝ)) = 1
      ring
    rw [hvar] at hgauss
    exact ⟨(hZmeas n).aemeasurable, hgauss⟩
  · have hle : (⨆ n : ℕ, MeasurableSpace.comap (Z n) inferInstance) ≤
        (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance) := by
      apply iSup_le
      intro n
      have hWn : ∀ s : ℝ,
          Measurable[⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance] (B.W s) :=
        fun s => (comap_measurable (B.W s)).mono
          (le_iSup (fun t => MeasurableSpace.comap (B.W t) inferInstance) s) le_rfl
      have hZn : Measurable[⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance] (Z n) :=
        (hWn _).sub (hWn _)
      exact hZn.comap_le
    exact ProbabilityTheory.indep_of_indep_of_le hBN hle le_rfl

end Levy
end Ch10
end Kyprianou
