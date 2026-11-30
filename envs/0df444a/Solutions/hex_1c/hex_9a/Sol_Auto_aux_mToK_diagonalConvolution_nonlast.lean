-- Prove2me | solution 1 for Auto.aux_mToK_diagonalConvolution_nonlast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:19:50.148965+00:00
-- url     : https://prove2.me/submissions/fa070443-3ba1-44fe-b1c4-ade54f07ea1c

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_5c.hex_d1.Thm_Auto_aux_mToKPoint_diagonalShift_nonlast
public import Theorems.hex_38.hex_d4.Thm_Auto_aux_integrable_mToKDiagonalRaw
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (j : Fin d)
    (rho : MKernel (d + 1)) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    mToK (d + 1) (by omega) (diagonalConvolution rho j.castSucc phi) =
      fun z => ∫ q : ℝ, mToK (d + 1) (by omega) rho (z.1, z.2 - q) * phi q := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (d + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × RealVector d)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  funext z
  let A : RealVector d × ℝ → ℝ := fun pq =>
    rho (aux_diagonalShift (mToKPoint (d + 1) (by omega) z pq.1)
      j.castSucc pq.2) * phi pq.2
  have hA : Integrable A := by
    convert aux_integrable_mToKDiagonalRaw (d + 1) (by omega)
      rho hrho phi hphi j.castSucc z using 1 <;> rfl
  let C : ℝ × RealVector d → ℝ := fun qp => A (qp.2, qp.1)
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × RealVector d ≃ᵐ RealVector d × ℝ)
      volume volume := by
    change MeasurePreserving (Prod.swap : ℝ × RealVector d → RealVector d × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d)))
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
    exact aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure (RealVector d))
  have hC : Integrable C := by
    have h := hswap.integrable_comp_of_integrable hA
    change Integrable (fun qp : ℝ × RealVector d => A (MeasurableEquiv.prodComm qp)) at h
    exact h
  have hFubini :
      (∫ p : RealVector d, ∫ q : ℝ, A (p, q)) =
        ∫ q : ℝ, ∫ p : RealVector d, A (p, q) := by
    calc
      (∫ p : RealVector d, ∫ q : ℝ, A (p, q)) =
          ∫ pq : RealVector d × ℝ, A pq := by
            simpa only [Measure.volume_eq_prod] using (integral_prod A hA).symm
      _ = ∫ qp : ℝ × RealVector d, C qp := by
            exact (hswap.integral_comp' A).symm
      _ = ∫ q : ℝ, ∫ p : RealVector d, A (p, q) := by
            simpa only [C, Measure.volume_eq_prod] using integral_prod C hC
  unfold mToK diagonalConvolution
  change (∫ p : RealVector d, ∫ q : ℝ,
      rho (aux_diagonalShift (mToKPoint (d + 1) (by omega) z p) j.castSucc q) *
        phi q) =
      ∫ q : ℝ, (∫ p : RealVector d,
        rho (mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p)) * phi q
  rw [show (∫ p : RealVector d, ∫ q : ℝ,
      rho (aux_diagonalShift (mToKPoint (d + 1) (by omega) z p) j.castSucc q) *
        phi q) = ∫ p : RealVector d, ∫ q : ℝ, A (p, q) by rfl]
  rw [hFubini]
  apply integral_congr_ae
  filter_upwards [] with q
  let e : MeasurableEquiv (RealVector d) (RealVector d) :=
    MeasurableEquiv.addRight (q • Pi.single j 1)
  have he : MeasurePreserving e volume volume := by
    change MeasurePreserving (fun p : RealVector d => p + q • Pi.single j 1) volume volume
    exact measurePreserving_add_right (volume : Measure (RealVector d)) _
  calc
    (∫ p : RealVector d, A (p, q)) = ∫ p : RealVector d, A (e p, q) := by
      exact (he.integral_comp' (fun p : RealVector d => A (p, q))).symm
    _ = ∫ p : RealVector d,
        rho (mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p) * phi q := by
      apply integral_congr_ae
      filter_upwards [] with p
      change rho (aux_diagonalShift
        (mToKPoint (d + 1) (by omega) z (aux_fibreTranslate d j q p))
        j.castSucc q) * phi q = _
      rw [aux_mToKPoint_diagonalShift_nonlast]
    _ = (∫ p : RealVector d,
        rho (mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p)) * phi q := by
      rw [integral_mul_const]
end Auto
