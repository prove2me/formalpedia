-- Prove2me | solution 1 for Auto.aux_integrable_mToKDiagonalRaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:13:35.452272+00:00
-- url     : https://prove2.me/submissions/28c62f60-600a-4478-9125-7dc67a3668af

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_72.hex_e0.Thm_Auto_aux_mToKDiagonalRawEquiv_apply
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k)
    (rho : MKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (i : Fin k) (z : RealVector k × ℝ) :
    Integrable (fun pq : RealVector (k - 1) × ℝ =>
      rho (aux_diagonalShift (mToKPoint k hk z pq.1) i pq.2) * phi pq.2) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k - 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k - 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector (k - 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × (RealVector (k - 1) × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector k × RealVector k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × RealVector k) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let H : (RealVector k × RealVector k) × ℝ → ℝ := fun yq => rho yq.1 * phi yq.2
  have hH : MemW0 H := by
    simpa [H] using hrho.aux_mul_prod hphi
  have hG : MemW0 (H ∘ aux_mToKDiagonalRawEquiv k hk i) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_mToKDiagonalRawEquiv k hk i)
  have hs := hG.aux_memW0_slice_of_addHaar z
  change MemW0 (fun pq : RealVector (k - 1) × ℝ =>
    rho ((aux_mToKDiagonalRawEquiv k hk i) (z, pq)).1 *
      phi ((aux_mToKDiagonalRawEquiv k hk i) (z, pq)).2) at hs
  have hs' : MemW0 (fun pq : RealVector (k - 1) × ℝ =>
      rho (aux_diagonalShift (mToKPoint k hk z pq.1) i pq.2) * phi pq.2) := by
    have heq : (fun pq : RealVector (k - 1) × ℝ =>
        rho ((aux_mToKDiagonalRawEquiv k hk i) (z, pq)).1 *
          phi ((aux_mToKDiagonalRawEquiv k hk i) (z, pq)).2) =
        fun pq : RealVector (k - 1) × ℝ =>
          rho (aux_diagonalShift (mToKPoint k hk z pq.1) i pq.2) * phi pq.2 := by
      funext pq
      rcases pq with ⟨p, q⟩
      simp [aux_mToKDiagonalRawEquiv_apply]
    rw [heq] at hs
    exact hs
  exact aux_memW0_integrable_of_addHaar hs'
end Auto
