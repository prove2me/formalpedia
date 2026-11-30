-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertIntegratedTailDominance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:36:01.806753+00:00
-- url     : https://prove2.me/submissions/df2d7f1b-e651-4cb7-a74b-78d6002582a1

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Integrability of the one-sided ratio forces dominance of the opposite truncated moment. -/
theorem solution (mu : Measure Real) (A : Real → ENNReal)
    (hm : Measurable A) (hA : MonotoneOn A (Ioi 0))
    (hr : MonotoneOn (fun x => ENNReal.ofReal x / A x) (Ioi 0))
    (hz : Tendsto (fun x => ENNReal.ofReal x / A x) (𝓝[>] 0) (𝓝 0))
    (hj : (∫⁻ u in Ioo (0 : Real) 1, ENNReal.ofReal u / A u ∂mu) ≠ ⊤)
    (ht : mu (Ici 1) ≠ ⊤) :
    Tendsto (fun x => ∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) / A x ∂mu) (𝓝[>] 0) (𝓝 0) := by
  let L := 𝓝[>] (0 : Real)
  let F (x u : Real) := ENNReal.ofReal (min x u) / A x
  let R (u : Real) := ENNReal.ofReal u / A u
  have hFm (x : Real) : Measurable (F x) := by
    dsimp [F]
    fun_prop
  have hR (u x : Real) (hu : 0 < u) (hx : 0 < x) : F x u ≤ R u := by
    rcases le_total x u with h | h
    · rw [show F x u = R x from by dsimp [F,R]; rw [min_eq_left h]]
      exact hr hx hu h
    · rw [show F x u = ENNReal.ofReal u / A x from by dsimp [F]; rw [min_eq_right h]]
      exact ENNReal.div_le_div_left (hA hu hx h) _
  have hpoint (u : Real) (hu : 0 < u) : Tendsto (fun x => F x u) L (𝓝 0) := by
    apply hz.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu)] with x hx
    change x < u at hx
    dsimp [F]
    rw [min_eq_left hx.le]
  have hs : Tendsto (fun x => ∫⁻ u in Ioo (0 : Real) 1, F x u ∂mu) L (𝓝 0) := by
    have hd := tendsto_lintegral_filter_of_dominated_convergence
      (μ := mu.restrict (Ioo 0 1)) (l := L) (F := F) (f := fun _ => 0) R
      (Eventually.of_forall hFm)
      (show ∀ᶠ x in L, ∀ᵐ u ∂mu.restrict (Ioo 0 1), F x u ≤ R u from by
        filter_upwards [self_mem_nhdsWithin] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hR u x hu.1 hx)
      hj
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hpoint u hu.1)
    simpa using hd
  have hl : Tendsto (fun x => ∫⁻ u in Ici (1 : Real), F x u ∂mu) L (𝓝 0) := by
    have hlim : Tendsto (fun x => R x * mu (Ici 1)) L (𝓝 0) := by
      simpa [R] using ENNReal.Tendsto.mul_const hz (Or.inr ht)
    apply hlim.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : Real) < 1))] with x hx
    have he : (∫⁻ u in Ici (1 : Real), F x u ∂mu) =
        ∫⁻ _ in Ici (1 : Real), R x ∂mu := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro u hu
      change x < 1 at hx
      change 1 ≤ u at hu
      dsimp [F,R]
      rw [min_eq_left (hx.le.trans hu)]
    rw [he,lintegral_const,Measure.restrict_apply_univ]
  have hsum : Ioo (0 : Real) 1 ∪ Ici 1 = Ioi 0 := by
    ext u
    simp only [mem_union,mem_Ioo,mem_Ici,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      rcases lt_or_ge u 1 with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr h'
  have hd : Disjoint (Ioo (0 : Real) 1) (Ici 1) := by
    apply Set.disjoint_left.mpr
    intro u hu hu'
    exact (not_le_of_gt hu.2) hu'
  change Tendsto (fun x => ∫⁻ u in Ioi (0 : Real), F x u ∂mu) L (𝓝 0)
  simp_rw [← hsum,lintegral_union measurableSet_Ici hd]
  simpa using hs.add hl
