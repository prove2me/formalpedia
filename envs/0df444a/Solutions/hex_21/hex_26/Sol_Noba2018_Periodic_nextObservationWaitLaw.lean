-- Prove2me | solution 1 for Noba2018.Periodic.nextObservationWaitLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:12:42.44848+00:00
-- url     : https://prove2.me/submissions/2ab5ee7a-012b-4a19-a94b-ed966ed4dbb5

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ) (T : ℕ → Ω → ℝ≥0)
    (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω) (u : ℝ≥0) :
    HasLaw (fun ω => (T (count T u ω) ω : ℝ)-(u : ℝ)) (expMeasure r) P := by
  obtain ⟨hr,hTm,_hord,hP,hF,_hind,_hj⟩ := hT
  letI : IsProbabilityMeasure P := L.isProbability
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let N := count T
  let E := fun ω => (T (N u ω) ω : ℝ)-(u : ℝ)
  have hN (t : ℝ≥0) : Measurable (N t) := hF.measurable
  have hd : Measurable (fun z : ℕ×Ω => (T z.1 z.2 : ℝ)) :=
    measurable_from_prod_countable_right fun n => measurable_subtype_coe.comp (hTm n)
  have he : Measurable E := (hd.comp ((hN u).prodMk measurable_id)).sub_const _
  letI : IsProbabilityMeasure (P.map E) := Measure.isProbabilityMeasure_map he.aemeasurable
  refine ⟨he.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext s
  rw [cdf_eq_real,cdf_expMeasure_eq hr,map_measureReal_apply he measurableSet_Iic]
  by_cases hs : 0 ≤ s
  · rw [if_pos hs]
    let t := Real.toNNReal s
    have hts : (t : ℝ) = s := Real.coe_toNNReal _ hs
    let K := fun ω => N (u+t) ω-N u ω
    have hK : Measurable K := (hN (u+t)).sub (hN u)
    have hmap : P.map K = poissonMeasure (Real.toNNReal r*t) := hP.increment_poisson u t
    have hSet : (E ⁻¹' Iic s)ᶜ = K ⁻¹' ({0} : Set ℕ) := by
      ext ω
      simp only [mem_compl_iff,mem_preimage,mem_Iic,not_le,mem_singleton_iff,K]
      rw [Nat.sub_eq_zero_iff_le, ← not_lt, ← hCount ω (N u ω) (u+t), not_le]
      change s<(T (N u ω) ω : ℝ)-(u : ℝ) ↔
        (u : ℝ)+(t : ℝ)<(T (N u ω) ω : ℝ)
      rw [hts]
      constructor <;> intro hh <;> linarith
    have hTail : P.real ((E ⁻¹' Iic s)ᶜ) = Real.exp (-(r*s)) := by
      rw [hSet, ← map_measureReal_apply hK (measurableSet_singleton _),hmap,
        poissonMeasure_real_singleton]
      simp [hts,Real.coe_toNNReal _ hr.le]
    rw [measureReal_compl (he measurableSet_Iic),probReal_univ] at hTail
    linarith
  · rw [if_neg hs]
    have hSet : E ⁻¹' Iic s = ∅ := by
      ext ω
      simp only [mem_preimage,mem_Iic,mem_empty_iff_false]
      have hnext : u < T (N u ω) ω := by
        by_contra! h
        exact (lt_irrefl _) ((hCount ω (N u ω) u).1 h)
      have hnonneg : 0 ≤ E ω := sub_nonneg.mpr (show
        (u : ℝ) ≤ (T (N u ω) ω : ℝ) from hnext.le)
      exact ⟨fun h => hs (hnonneg.trans h),False.elim⟩
    simp [hSet]

#print axioms solution
