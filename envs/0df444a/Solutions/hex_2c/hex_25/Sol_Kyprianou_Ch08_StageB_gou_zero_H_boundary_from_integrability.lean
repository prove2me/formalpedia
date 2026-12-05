-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gou_zero_H_boundary_from_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:30:06.151827+00:00
-- url     : https://prove2.me/submissions/30c5b620-9cf8-423d-bb7e-8b9b428e99ff

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Theorems.hex_c8.hex_c2.Thm_Kyprianou_Ch08_StageB_mellin_boundary_ratio_limit

open MeasureTheory Set Filter Topology Kyprianou.Ch08
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (r y a ν₀ : ℝ)
    (hr : 0 < r)
    (hLoc : ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v / v) volume 0 u)
    (hy : HIsIntegrable ψ r ν₀ y) (ha : HIsIntegrable ψ r ν₀ a) :
    IsGOUZeroHBoundary ψ r y a 1 := by
  let A := fun u : ℝ => ∫ v in (0 : ℝ)..u, ψ v / v
  have hAc : ContinuousOn A (Ici 0) := by
    intro u hu
    have hu₀ : 0 ≤ u := hu
    have hs : 0 < u+1 := by linarith
    have hC : ContinuousOn A (Icc 0 (u+1)) := by
      simpa only [uIcc_of_le hs.le] using intervalIntegral.continuousOn_primitive_interval'
        (hLoc (u+1) hs) (a := (0 : ℝ)) left_mem_uIcc
    apply (hC u ⟨hu₀, by linarith⟩).mono_of_mem_nhdsWithin
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : u < u+1)))) ?_
    intro b hb
    exact ⟨hb.1,hb.2⟩
  have hAM : Continuous (fun u : ℝ => A (max u 0)) :=
    hAc.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  let G (x u : ℝ) := Real.exp (x*u - (1/r) * A (max u 0))
  have hGc (x : ℝ) : Continuous (G x) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (continuous_const.mul hAM))
  have hGz (x : ℝ) : Tendsto (G x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hh : Tendsto (G x) (𝓝 (0 : ℝ)) (𝓝 (G x 0)) := (hGc x).continuousAt
    simpa [G,A] using hh.mono_left nhdsWithin_le_nhds
  have hAgree (x ν : ℝ) :
      EqOn (fun u : ℝ => G x u * u^(ν-1))
        (fun u => Real.exp (x*u - (1/r)*A u) * u^(ν-1)) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    simp only [G,max_eq_left hu'.le]
  have hH (x ν : ℝ) : (∫ u in Ioi (0 : ℝ), G x u * u^(ν-1)) =
      Htransform ψ r ν x := setIntegral_congr_fun measurableSet_Ioi (hAgree x ν)
  have hIy : IntegrableOn (fun u : ℝ => G y u * u^(ν₀-1)) (Ioi 0) :=
    hy.2.2.congr_fun (hAgree y ν₀).symm measurableSet_Ioi
  have hIa : IntegrableOn (fun u : ℝ => G a u * u^(ν₀-1)) (Ioi 0) :=
    ha.2.2.congr_fun (hAgree a ν₀).symm measurableSet_Ioi
  obtain ⟨hDom,hRatio⟩ := Kyprianou.Ch08.StageB.mellin_boundary_ratio_limit (G y) (G a)
    (hGc y).measurable (hGc a).measurable
    (fun _ _ => Real.exp_nonneg _) (fun _ _ => Real.exp_nonneg _)
    (hGz y) (hGz a) ν₀ ν₀ hy.2.1 ha.2.1 hIy hIa
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have hdiv : Tendsto (fun θ : ℝ => θ/r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hθ.mono fun θ hθ' => div_pos hθ' hr⟩
    have ht : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using ht.div_const r
  refine ⟨?_,?_⟩
  · filter_upwards [hθ,hdiv.eventually hDom] with θ hp hD
    have hν : 0 < θ/r := div_pos hp hr
    have haPos : 0 < Htransform ψ r (θ/r) a := by rw [← hH a (θ/r)]; exact hD.2.2
    exact ⟨hr,hp,⟨hr,hν,hD.1.congr_fun (hAgree y (θ/r)) measurableSet_Ioi⟩,
      ⟨hr,hν,hD.2.1.congr_fun (hAgree a (θ/r)) measurableSet_Ioi⟩,haPos.ne'⟩
  · have ht := hRatio.comp hdiv
    apply ht.congr'
    exact Filter.Eventually.of_forall fun θ => by
      change (∫ u in Ioi (0 : ℝ), G y u * u^(θ/r-1)) /
        (∫ u in Ioi (0 : ℝ), G a u * u^(θ/r-1)) = GOUPositiveHRatio ψ r θ y a
      rw [hH y,hH a]
      rfl
