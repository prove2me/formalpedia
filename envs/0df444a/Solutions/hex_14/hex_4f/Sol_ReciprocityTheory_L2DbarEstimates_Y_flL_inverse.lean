-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.flL_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:31:45.90605+00:00
-- url     : https://prove2.me/submissions/0dc0c3ac-ac3d-4cc7-8e2f-e6db3bf6a8f0

import Definitions.hex_90.hex_70.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalc
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Theorems.hex_bb.hex_c9.Thm_ReciprocityTheory_L2DbarEstimates_Y_denominator_ne_zero_on_chart
import Theorems.hex_df.hex_da.Thm_ReciprocityTheory_L2DbarEstimates_Y_flL_zLoc_chart
import Theorems.hex_a4.hex_70.Thm_ReciprocityTheory_L2DbarEstimates_Y_flL_zLoc_contDiffAt
import Theorems.hex_c6.hex_98.Thm_ReciprocityTheory_L2DbarEstimates_Y_jz_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La] (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ} {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (e : OpenPartialHomeomorph (A.Mset w0 s De) (V n))
    (he : IsChart n (flatStein A hD hF).z e) (v : V n) (hv : v ∈ e.target) (i : ι)
    (hi : ((e.symm v : A.Mset w0 s De) : Y) ∈ (A.chart i).source) :
    ContDiffAt ℂ ∞ (fun v' => A.chart i (e.symm v' : Y)) v ∧
      (∀ᶠ v' in 𝓝 v, ((e.symm v' : A.Mset w0 s De) : Y) ∈ (A.chart i).source) ∧
      ∀ ξ : V n, fderiv ℂ (fun v' => A.chart i (e.symm v' : Y)) v
        (jz A w0 s i (e.symm v : Y) ξ) = ξ := by

  set x : Y := ((e.symm v : A.Mset w0 s De) : Y) with hxdef
  have hxM : x ∈ A.Mset w0 s De := (e.symm v).2
  have hOt : e.target ∈ 𝓝 v := e.open_target.mem_nhds hv
  have hcs : ContinuousAt (fun v' => ((e.symm v' : A.Mset w0 s De) : Y)) v :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt_symm hv)
  have hsrc : ∀ᶠ v' in 𝓝 v, ((e.symm v' : A.Mset w0 s De) : Y) ∈ (A.chart i).source :=
    hcs.preimage_mem_nhds ((A.chart i).open_source.mem_nhds hi)
  have hg : ContinuousAt (fun v' => A.chart i (e.symm v' : Y)) v :=
    ((A.chart i).continuousAt hi).comp hcs
  have hfg : ∀ᶠ v' in 𝓝 v, A.zLoc w0 s i (A.chart i (e.symm v' : Y)) = v' := by
    filter_upwards [hsrc, hOt] with v' h1 h2
    rw [flL_zLoc_chart A hD h1 (denominator_ne_zero_on_chart A hD (e.symm v').2 h1)]
    have h3 : e.symm v' ∈ e.source := e.map_target h2
    have h4 := he h3
    rw [e.right_inv h2] at h4
    exact h4
  have hdet : (jz A w0 s i x).det ≠ 0 := jz_det_ne A hD hF x hxM i hi
  let f' : V n ≃L[ℂ] V n :=
    (LinearMap.equivOfDetNeZero (jz A w0 s i x : V n →ₗ[ℂ] V n) hdet).toContinuousLinearEquiv
  have hcoe : (f' : V n →L[ℂ] V n) = jz A w0 s i x := ContinuousLinearMap.ext fun ξ => rfl
  have hZ : ContDiffAt ℂ ∞ (A.zLoc w0 s i) (A.chart i x) := flL_zLoc_contDiffAt A hD hxM hi
  have hf : HasFDerivAt (A.zLoc w0 s i) (f' : V n →L[ℂ] V n) (A.chart i x) := by
    rw [hcoe]
    exact (hZ.differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt (fun v' => A.chart i (e.symm v' : Y)) (f'.symm : V n →L[ℂ] V n) v :=
    HasFDerivAt.of_local_left_inverse hg hf hfg
  refine ⟨?_, hsrc, fun ξ => ?_⟩
  · have hfa : A.zLoc w0 s i (A.chart i x) = v := hfg.self_of_nhds
    have hL := hZ.to_localInverse hf (by simp)
    rw [hfa] at hL
    refine hL.congr_of_eventuallyEq ?_
    have hli := (hZ.hasStrictFDerivAt' hf (by simp)).eventually_left_inverse
    have hli' := Filter.Tendsto.eventually hg hli
    filter_upwards [hli', hfg] with v' h1 h2
    rw [h2] at h1
    exact h1.symm
  · rw [hG.fderiv]
    exact f'.symm_apply_apply ξ
end ReciprocityTheory.L2DbarEstimates.Y
