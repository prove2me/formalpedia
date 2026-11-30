-- Prove2me | solution 1 for Auto.aux_integralFctKernelAtScale_triple_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:58.264218+00:00
-- url     : https://prove2.me/submissions/a5fa8171-91c1-417e-b126-92370917a09c

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_63.hex_80.Thm_Auto_aux_integralFct_triple_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 0) *
        aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 1) * q.1⁻¹ : ℂ))
      ((volume.restrict (Set.Icc 1 2)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 1 2)
  let H : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    aux_bf_realRescaled (s * q.1) (fun x => psi x) q.2.1 *
      aux_bf_realRescaled (s * q.1) (fun x => psi x) q.2.2 * q.1⁻¹
  have hH : Integrable H (μ.prod volume) := by
    simpa [μ, H] using
      aux_integralFct_triple_integrable psi s hs (fun _ : ℝ => 1) (by fun_prop) 1
        (by intro x; norm_num)
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have heprod : MeasurePreserving (Prod.map id e) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod he
  let HE : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
    aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 0) *
      aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 1) * q.1⁻¹
  have hHE_eq : HE = H ∘ Prod.map id e := by
    funext q
    dsimp [HE, H, e]
    simp [MeasurableEquiv.finTwoArrow_apply]
  have hHE : Integrable HE (μ.prod volume) := by
    rw [hHE_eq]
    exact (heprod.integrable_comp hH.aestronglyMeasurable).2 hH
  have hHEC : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (HE q : ℂ))
      (μ.prod volume) := hHE.ofReal
  simpa [μ, HE] using hHEC
end Auto
