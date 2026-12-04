-- Prove2me | solution 1 for RoughSurfaceScattering.laplacian_integral_Ioi_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T09:49:07.324705+00:00
-- url     : https://prove2.me/submissions/f2273e5e-0c0d-483e-92cf-09815539da38

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace LIDA

lemma slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : R2 × ℝ → E) (y : R2) (t : ℝ)
    (h : DifferentiableAt ℝ Φ (y, t)) :
    HasFDerivAt (fun y' => Φ (y', t)) ((fderiv ℝ Φ (y, t)).comp (ContinuousLinearMap.inl ℝ R2 ℝ)) y :=
  h.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)

lemma lap_sum (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : R2 × ℝ → E) (x : R2) (ε : ℝ)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Set.Ioi 0))
    (hΦ : ContDiffOn ℝ 1 Φ (Metric.ball x ε ×ˢ Set.Ioi 0))
    (hle : ∀ t > (0 : ℝ), ∀ y ∈ Metric.ball x ε,
      ‖Φ (y, t)‖ ≤ bound t ∧ ‖fderiv ℝ (fun y' => Φ (y', t)) y‖ ≤ bound t) :
    (∀ y ∈ Metric.ball x ε, HasFDerivAt (fun y => ∫ t in Set.Ioi (0 : ℝ), Φ (y, t))
      (∫ t in Set.Ioi (0 : ℝ), fderiv ℝ (fun y' => Φ (y', t)) y) y) ∧
    (∀ y ∈ Metric.ball x ε, Integrable (fun t => Φ (y, t)) (volume.restrict (Set.Ioi 0))) ∧
    (∀ y ∈ Metric.ball x ε, ∀ v : R2,
      Integrable (fun t => fderiv ℝ (fun y' => Φ (y', t)) y v) (volume.restrict (Set.Ioi 0)) ∧
      (∫ t in Set.Ioi (0 : ℝ), fderiv ℝ (fun y' => Φ (y', t)) y) v =
        ∫ t in Set.Ioi (0 : ℝ), fderiv ℝ (fun y' => Φ (y', t)) y v) := by
  set B := Metric.ball x ε with hB
  set U := B ×ˢ Set.Ioi (0 : ℝ) with hU
  have hUo : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have hBo : IsOpen B := Metric.isOpen_ball
  have memU : ∀ y ∈ B, ∀ t : ℝ, 0 < t → (y, t) ∈ U := fun y hy t ht => ⟨hy, ht⟩
  have dΦ : ∀ p ∈ U, DifferentiableAt ℝ Φ p := fun p hp =>
    (hΦ.differentiableOn one_ne_zero p hp).differentiableAt (hUo.mem_nhds hp)
  have hΦ' : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hc : ∀ y ∈ B, ∀ t : ℝ, 0 < t → HasFDerivAt (fun y' => Φ (y', t))
      ((fderiv ℝ Φ (y, t)).comp (ContinuousLinearMap.inl ℝ R2 ℝ)) y :=
    fun y hy t ht => slice Φ y t (dΦ _ (memU y hy t ht))
  have mapsT : ∀ y ∈ B, Set.MapsTo (fun t : ℝ => (y, t)) (Set.Ioi 0) U :=
    fun y hy t ht => memU y hy t ht
  have cT : ∀ y : R2, ContinuousOn (fun t : ℝ => (y, t)) (Set.Ioi 0) :=
    fun y => (continuous_const.prodMk continuous_id).continuousOn
  have mF : ∀ y ∈ B, AEStronglyMeasurable (fun t => Φ (y, t)) (volume.restrict (Set.Ioi 0)) :=
    fun y hy => (hΦ.continuousOn.comp (cT y) (mapsT y hy)).aestronglyMeasurable measurableSet_Ioi
  have mF1 : ∀ y ∈ B, AEStronglyMeasurable (fun t => fderiv ℝ (fun y' => Φ (y', t)) y)
      (volume.restrict (Set.Ioi 0)) := by
    intro y hy
    have : ContinuousOn (fun t : ℝ => (fderiv ℝ Φ (y, t)).comp (ContinuousLinearMap.inl ℝ R2 ℝ))
        (Set.Ioi 0) :=
      (hΦ'.comp (cT y) (mapsT y hy)).clm_comp continuousOn_const
    refine (this.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((hc y hy t ht).fderiv).symm
  have intF : ∀ y ∈ B, Integrable (fun t => Φ (y, t)) (volume.restrict (Set.Ioi 0)) :=
    fun y hy => Integrable.mono' hbound (mF y hy)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hle t ht y hy).1)
  have intF1 : ∀ y ∈ B, Integrable (fun t => fderiv ℝ (fun y' => Φ (y', t)) y)
      (volume.restrict (Set.Ioi 0)) :=
    fun y hy => Integrable.mono' hbound (mF1 y hy)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hle t ht y hy).2)
  refine ⟨?_, intF, ?_⟩
  · intro y hy
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bound)
      (F' := fun y t => fderiv ℝ (fun y' => Φ (y', t)) y) (hBo.mem_nhds hy) ?_ (intF y hy)
      (mF1 y hy) ?_ hbound ?_
    · filter_upwards [hBo.mem_nhds hy] with y' hy' using mF y' hy'
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y' hy' => (hle t ht y' hy').2
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y' hy' =>
        (hc y' hy' t ht).differentiableAt.hasFDerivAt
  · intro y hy v
    exact ⟨(intF1 y hy).apply_continuousLinearMap v, ContinuousLinearMap.integral_apply (intF1 y hy) v⟩

end LIDA

open LIDA

theorem solution (F : R2 → ℝ → ℂ) (x : R2) (ε : ℝ) (hε : 0 < ε)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Set.Ioi 0))
    (hF : ContDiffOn ℝ 2 (fun p : R2 × ℝ => F p.1 p.2) (Metric.ball x ε ×ˢ Set.Ioi 0))
    (hle : ∀ t > 0, ∀ y ∈ Metric.ball x ε,
      ‖F y t‖ ≤ bound t ∧ ‖fderiv ℝ (fun y' => F y' t) y‖ ≤ bound t ∧
        ‖iteratedFDeriv ℝ 2 (fun y' => F y' t) y‖ ≤ bound t) :
    Laplacian.laplacian (fun y => ∫ t in Set.Ioi (0 : ℝ), F y t) x =
        ∫ t in Set.Ioi (0 : ℝ), Laplacian.laplacian (fun y => F y t) x ∧
      IntegrableOn (fun t => Laplacian.laplacian (fun y => F y t) x) (Set.Ioi 0) ∧
      IntegrableOn (fun t => F x t) (Set.Ioi 0) := by
  set B := Metric.ball x ε with hB
  set U := B ×ˢ Set.Ioi (0 : ℝ) with hU
  have hUo : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have hBo : IsOpen B := Metric.isOpen_ball
  have hxB : x ∈ B := Metric.mem_ball_self hε
  set Φ : R2 × ℝ → ℂ := fun p => F p.1 p.2 with hΦ
  set Ψ : R2 × ℝ → (R2 →L[ℝ] ℂ) := fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ R2 ℝ)
    with hΨ
  have hΦ1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) U := hF.fderiv_of_isOpen hUo (by norm_num)
  have hΨ1 : ContDiffOn ℝ 1 Ψ U := hΦ1.clm_comp contDiffOn_const
  have memU : ∀ y ∈ B, ∀ t : ℝ, 0 < t → (y, t) ∈ U := fun y hy t ht => ⟨hy, ht⟩
  have dΦ : ∀ p ∈ U, DifferentiableAt ℝ Φ p := fun p hp =>
    (hF.differentiableOn (by norm_num) p hp).differentiableAt (hUo.mem_nhds hp)
  have hc : ∀ y ∈ B, ∀ t : ℝ, 0 < t → HasFDerivAt (fun y' => F y' t) (Ψ (y, t)) y :=
    fun y hy t ht => slice Φ y t (dΦ _ (memU y hy t ht))
  have hd : ∀ y ∈ B, ∀ t : ℝ, 0 < t →
      fderiv ℝ (fun y' => F y' t) =ᶠ[𝓝 y] fun y' => Ψ (y', t) := by
    intro y hy t ht
    filter_upwards [hBo.mem_nhds hy] with y' hy'
    exact (hc y' hy' t ht).fderiv
  obtain ⟨S1, I1, -⟩ := gen Φ x ε bound hbound (hF.of_le (by norm_num))
    (fun t ht y hy => ⟨(hle t ht y hy).1, (hle t ht y hy).2.1⟩)
  have hle2 : ∀ t > (0 : ℝ), ∀ y ∈ B,
      ‖Ψ (y, t)‖ ≤ bound t ∧ ‖fderiv ℝ (fun y' => Ψ (y', t)) y‖ ≤ bound t := by
    intro t ht y hy
    refine ⟨?_, ?_⟩
    · rw [← (hc y hy t ht).fderiv]; exact (hle t ht y hy).2.1
    · rw [← (hd y hy t ht).fderiv_eq, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (hle t ht y hy).2.2
  obtain ⟨S2, -, A2⟩ := gen Ψ x ε bound hbound hΨ1 hle2
  set G := fun y => ∫ t in Set.Ioi (0 : ℝ), F y t with hG
  have hev : fderiv ℝ G =ᶠ[𝓝 x] fun y => ∫ t in Set.Ioi (0 : ℝ), Ψ (y, t) := by
    filter_upwards [hBo.mem_nhds hxB] with y hy
    rw [(S1 y hy).fderiv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact (hc y hy t ht).fderiv
  set D2 := fun t : ℝ => fderiv ℝ (fun y' => Ψ (y', t)) x with hD2
  have hfd : fderiv ℝ (fderiv ℝ G) x = ∫ t in Set.Ioi (0 : ℝ), D2 t := by
    rw [hev.fderiv_eq, (S2 x hxB).fderiv]
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hint_i : ∀ i, Integrable (fun t => D2 t (b i) (b i)) (volume.restrict (Set.Ioi 0)) :=
    fun i => (A2 x hxB (b i)).1.apply_continuousLinearMap (b i)
  have hlapint : ∀ t ∈ Set.Ioi (0 : ℝ),
      Laplacian.laplacian (fun y => F y t) x = ∑ i, D2 t (b i) (b i) := by
    intro t ht
    rw [lap_sum, (hd x hxB t ht).fderiv_eq]
  refine ⟨?_, ?_, I1 x hxB⟩
  · rw [lap_sum, hfd, setIntegral_congr_fun measurableSet_Ioi hlapint,
      integral_finsetSum Finset.univ fun i _ => hint_i i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(A2 x hxB (b i)).2, ContinuousLinearMap.integral_apply (A2 x hxB (b i)).1]
  · refine (integrable_finsetSum Finset.univ fun i _ => hint_i i).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hlapint t ht).symm
