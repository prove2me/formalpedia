-- Prove2me | solution 1 for Auto.aux_memW0_doublyCancellativeCSExpandedKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:41.078084+00:00
-- url     : https://prove2.me/submissions/12814464-5c24-4ba0-9a46-f591871eec48

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_e5.hex_f8.Thm_Auto_aux_memW0_singlyCancellativeExpandedKernel
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (aux_doublyCancellativeCSExpandedKernel k rho phi) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (((RealVector k × ℝ) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let scalarSwap : (((RealVector k × ℝ) × ℝ) × ℝ) ≃L[ℝ]
      (((RealVector k × ℝ) × ℝ) × ℝ) :=
    (ContinuousLinearEquiv.prodAssoc ℝ (RealVector k × ℝ) ℝ ℝ).trans
      (((ContinuousLinearEquiv.refl ℝ (RealVector k × ℝ)).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ (RealVector k × ℝ) ℝ ℝ).symm)
  let e : (((RealVector k × ℝ) × ℝ) × ℝ) ≃L[ℝ]
      (((RealVector k × ℝ) × ℝ) × ℝ) :=
    ((aux_singlyCancellativeShear k).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)).trans scalarSwap
  let H : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p =>
    aux_singlyCancellativeExpandedKernel k rho phi p.1 * phi p.2
  have hH : MemW0 H := by
    simpa [H] using
      (aux_memW0_singlyCancellativeExpandedKernel k rho hrho phi hphi).aux_mul_prod hphi
  have hHs : MemW0 (H ∘ e) := aux_memW0_comp_continuousLinearEquiv hH e
  have hEq : aux_doublyCancellativeCSExpandedKernel k rho phi = H ∘ e := by
    funext p
    rcases p with ⟨⟨⟨u, t⟩, r⟩, s⟩
    simp [aux_doublyCancellativeCSExpandedKernel, H, e, scalarSwap,
      aux_singlyCancellativeExpandedKernel, aux_singlyCancellativeShear]
    ring
  rw [hEq]
  exact hHs
end Auto
