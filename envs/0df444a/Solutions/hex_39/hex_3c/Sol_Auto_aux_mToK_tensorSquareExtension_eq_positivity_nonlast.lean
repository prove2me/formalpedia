-- Prove2me | solution 1 for Auto.aux_mToK_tensorSquareExtension_eq_positivity_nonlast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:02:43.716998+00:00
-- url     : https://prove2.me/submissions/0e73524a-d89a-4f42-8119-db796f918569

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_68.hex_ea.Thm_Auto_mToK_integrand_memW0
public import Theorems.hex_ff.hex_17.Thm_Auto_aux_memW0_tensorSquareExtensionSucc
public import Theorems.hex_f3.hex_08.Thm_Auto_aux_mToKPoint_erase_nonlast
public import Theorems.hex_85.hex_4d.Thm_Auto_aux_eraseVector_eq
public import Theorems.hex_8d.hex_0b.Thm_Auto_aux_mToKPoint_at_nonlast
public import Theorems.hex_fd.hex_da.Thm_Auto_aux_measurePreserving_eraseCoordinateSplit
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (i : Fin (d + 2)) (hi : i ≠ Fin.last (d + 1))
    (tildeM : MKernel (d + 1)) (htildeM : MemW0 tildeM)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    mToK (d + 2) (by omega) (tensorSquareExtension (d + 2) (by omega) i tildeM phi) =
      positivityKernel (d + 1) (mToK (d + 1) (by omega) tildeM) phi i := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (d + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 2))) :=
    isAddHaarMeasure_volume_pi (Fin (d + 2))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : NormedSpace ℝ (RealVector (d + 1)) := Pi.normedSpace
  let j : Fin (d + 1) := aux_nonlastIndex (d + 1) i hi
  have hM : MemW0 (tensorSquareExtension (d + 2) (by omega) i tildeM phi) := by
    have hErase (x : RealVector (d + 2)) :
        aux_eraseVector (d + 2) (by omega) i x = eraseVector i x := by
      funext a
      simp [aux_eraseVector, eraseVector]
    have h := aux_memW0_tensorSquareExtensionSucc (d + 1) i tildeM htildeM phi hphi
    change MemW0 (fun y : RealVector (d + 2) × RealVector (d + 2) =>
      tildeM (aux_eraseVector (d + 2) (by omega) i y.1,
        aux_eraseVector (d + 2) (by omega) i y.2) * tensorSquare phi (y.1 i, y.2 i))
    simpa only [hErase] using h
  have hsplit : MeasurePreserving
      ((aux_eraseCoordinateSplit d j).toHomeomorph.toMeasurableEquiv) volume volume := by
    simpa using aux_measurePreserving_eraseCoordinateSplit d j
  have hinv := hsplit.symm ((aux_eraseCoordinateSplit d j).toHomeomorph.toMeasurableEquiv)
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × RealVector d ≃ᵐ RealVector d × ℝ)
      volume volume := by
    change MeasurePreserving (Prod.swap : ℝ × RealVector d → RealVector d × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d)))
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
    exact aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure (RealVector d))
  funext z
  let A : RealVector (d + 1) → ℝ := fun p =>
    tensorSquareExtension (d + 2) (by omega) i tildeM phi
      (mToKPoint (d + 2) (by omega) z p)
  have hA : Integrable A := by
    have hW := mToK_integrand_memW0 (d + 2) (d + 2) (by omega) le_rfl
      (tensorSquareExtension (d + 2) (by omega) i tildeM phi) hM z
    have hInt := aux_memW0_integrable_of_addHaar
      (E := RealVector (d + 1)) (K := ℝ) hW
    simpa [A] using hInt
  let B : RealVector d × ℝ → ℝ := fun rq =>
    A (j.insertNth rq.2 rq.1 : RealVector (d + 1))
  let C : ℝ × RealVector d → ℝ := fun qr =>
    A (j.insertNth qr.1 qr.2 : RealVector (d + 1))
  have hB : Integrable B := by
    have h := hinv.integrable_comp_of_integrable hA
    change Integrable (fun rq : RealVector d × ℝ =>
      A (((aux_eraseCoordinateSplit d j).toHomeomorph.toMeasurableEquiv).symm rq)) at h
    change Integrable (fun rq : RealVector d × ℝ =>
      A (j.insertNth rq.2 rq.1 : RealVector (d + 1)))
    exact h
  have hC : Integrable C := by
    have h := hswap.integrable_comp_of_integrable hB
    change Integrable (fun qr : ℝ × RealVector d =>
      B (MeasurableEquiv.prodComm qr)) at h
    change Integrable (fun qr : ℝ × RealVector d =>
      A (j.insertNth qr.1 qr.2 : RealVector (d + 1)))
    exact h
  have hFubini :
      (∫ q : ℝ, ∫ r : RealVector d, A (j.insertNth q r : RealVector (d + 1))) =
        ∫ p : RealVector (d + 1), A p := by
    calc
      (∫ q : ℝ, ∫ r : RealVector d, A (j.insertNth q r)) =
          ∫ qr : ℝ × RealVector d, C qr := by
            exact (integral_prod C hC).symm
      _ = ∫ rq : RealVector d × ℝ, B rq := hswap.integral_comp' B
      _ = ∫ p : RealVector (d + 1), A p := by
        rw [← hsplit.integral_comp' B]
        apply integral_congr_ae
        filter_upwards [] with p
        exact congrArg A ((aux_eraseCoordinateSplit d j).left_inv p)
  unfold mToK positivityKernel
  change (∫ p : RealVector (d + 1), A p) =
    ∫ q : ℝ, (∫ r : RealVector d,
      tildeM (mToKPoint (d + 1) (by omega) (eraseVector i z.1, z.2 - q) r)) *
        phi (z.1 i + q) * phi q
  rw [← hFubini]
  apply integral_congr_ae
  filter_upwards [] with q
  let R : RealVector d → ℝ := fun r =>
    tildeM (mToKPoint (d + 1) (by omega) (eraseVector i z.1, z.2 - q) r)
  have hpoint (r : RealVector d) :
      A (j.insertNth q r : RealVector (d + 1)) =
        R r * phi (z.1 i + q) * phi q := by
    change
      tildeM
          (aux_eraseVector (d + 2) (by omega) i
              (mToKPoint (d + 2) (by omega) z (j.insertNth q r)).1,
            aux_eraseVector (d + 2) (by omega) i
              (mToKPoint (d + 2) (by omega) z (j.insertNth q r)).2) *
          tensorSquare phi
            ((mToKPoint (d + 2) (by omega) z (j.insertNth q r)).1 i,
              (mToKPoint (d + 2) (by omega) z (j.insertNth q r)).2 i) =
        R r * phi (z.1 i + q) * phi q
    rw [aux_eraseVector_eq, aux_eraseVector_eq,
      aux_mToKPoint_erase_nonlast d i hi z r q,
      aux_mToKPoint_at_nonlast d i hi z r q]
    simp only [R, tensorSquare]
    ring
  calc
    (∫ r : RealVector d, A (j.insertNth q r : RealVector (d + 1))) =
        ∫ r : RealVector d, R r * phi (z.1 i + q) * phi q := by
          apply integral_congr_ae
          filter_upwards [] with r
          exact hpoint r
    _ = (∫ r : RealVector d, R r) * phi (z.1 i + q) * phi q := by
      rw [integral_mul_const, integral_mul_const]
    _ = _ := by rfl
end Auto
