-- Prove2me | solution 1 for Auto.aux_realConvolution_to_doubleIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:14:10.348135+00:00
-- url     : https://prove2.me/submissions/0292eedc-7001-436b-bdaa-95c7750a39b1

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_67.hex_c0.Thm_Auto_aux_measurePreserving_scalarCauchyShear
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_10.hex_da.Thm_Auto_aux_memW0_doublyCancellativeCSExpandedKernel
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k : ℕ) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (u : RealVector k × ℝ) :
    (∫ q : ℝ, rho (u.1, u.2 - q) * realConvolution phi phi q) =
      ∫ r : ℝ, ∫ s : ℝ, rho (u.1, u.2 - r - s) * phi r * phi s := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : NormedSpace ℝ (RealVector k) := Pi.normedSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × (ℝ × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (((RealVector k × ℝ) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let E : ((RealVector k × ℝ) × ℝ) × ℝ → ℝ :=
    aux_doublyCancellativeCSExpandedKernel k rho phi
  have hE : MemW0 E := by
    simpa [E] using aux_memW0_doublyCancellativeCSExpandedKernel k rho hrho phi hphi
  let assoc :=
    (ContinuousLinearEquiv.prodAssoc ℝ (RealVector k × ℝ) ℝ ℝ).symm
  let H : ℝ × ℝ → ℝ := fun rs =>
    rho (u.1, u.2 - rs.1 - rs.2) * phi rs.1 * phi rs.2
  let shear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := by
        intro p
        rcases p with ⟨q, r⟩
        ext <;> ring
      right_inv := by
        intro p
        rcases p with ⟨r, s⟩
        ext <;> ring
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }
  have hShear : MeasurePreserving shear volume volume := by
    change MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) volume volume
    exact aux_measurePreserving_scalarCauchyShear
  have hH_w0 : MemW0 H := by
    have hEA : MemW0 (E ∘ assoc) :=
      aux_memW0_comp_continuousLinearEquiv hE assoc
    have hSlice := hEA.aux_memW0_slice_of_addHaar u
    convert hSlice using 1
    funext rs
    rcases rs with ⟨r, s⟩
    rfl
  have hH : Integrable H :=
    aux_memW0_integrable_of_addHaar hH_w0
  let G : ℝ × ℝ → ℝ := fun qr =>
    rho (u.1, u.2 - qr.1) * phi (qr.1 - qr.2) * phi qr.2
  have hG_eq : G = H ∘ shear := by
    funext qr
    rcases qr with ⟨q, r⟩
    simp [G, H, shear]
    ring
  have hG : Integrable G := by
    rw [hG_eq]
    exact hShear.integrable_comp_of_integrable hH
  have hLeft :
      (∫ q : ℝ, rho (u.1, u.2 - q) * realConvolution phi phi q) =
        ∫ q : ℝ, ∫ r : ℝ, G (q, r) := by
    apply integral_congr_ae
    filter_upwards [] with q
    unfold realConvolution
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with r
    dsimp [G]
    ring
  have hG_fubini : (∫ q : ℝ, ∫ r : ℝ, G (q, r)) = ∫ qr : ℝ × ℝ, G qr := by
    simpa only [Measure.volume_eq_prod] using (integral_prod G hG).symm
  have hChange : (∫ qr : ℝ × ℝ, G qr) = ∫ rs : ℝ × ℝ, H rs := by
    rw [hG_eq]
    exact hShear.integral_comp' H
  have hH_fubini : (∫ rs : ℝ × ℝ, H rs) = ∫ r : ℝ, ∫ s : ℝ, H (r, s) := by
    simpa only [Measure.volume_eq_prod] using integral_prod H hH
  calc
    (∫ q : ℝ, rho (u.1, u.2 - q) * realConvolution phi phi q) =
        ∫ q : ℝ, ∫ r : ℝ, G (q, r) := hLeft
    _ = ∫ qr : ℝ × ℝ, G qr := hG_fubini
    _ = ∫ rs : ℝ × ℝ, H rs := hChange
    _ = ∫ r : ℝ, ∫ s : ℝ, H (r, s) := hH_fubini
    _ = ∫ r : ℝ, ∫ s : ℝ, rho (u.1, u.2 - r - s) * phi r * phi s := by rfl
end Auto
