-- Prove2me | solution 1 for HcInf.huaInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:31.136237+00:00
-- url     : https://prove2.me/submissions/8fe4f3a7-a24e-4e4c-856f-0d18b1d63935

import Definitions.hex_cd.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousAdelicGL2Det
import Definitions.hex_8b.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHua
import Theorems.hex_bc.hex_81.Thm_HcInf_nH_unit
import Theorems.hex_c3.hex_c4.Thm_HcInf_dens_id
import Theorems.hex_e6.hex_76.Thm_HcInf_cayF_eq_of
import Theorems.hex_50.hex_e2.Thm_HcInf_cayInv_cayF
import Theorems.hex_2f.hex_5f.Thm_HcInf_cayInv_rel
import Theorems.hex_96.hex_4a.Thm_HcInf_cayley_domain_eq
import Theorems.hex_6a.hex_99.Thm_HcInf_isOpen_cell_domain
import Theorems.hex_a7.hex_16.Thm_HcInf_measurable_cayF
import Theorems.hex_1b.hex_58.Thm_HcInf_mem_cayley_domain_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HcInf
open HcS.BasicNotions Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace HcInf
theorem _root_.solution (h1 : DetAYB) (h2 : TauDeriv) : HuaInv := by
  intro P Q lam hlam h S hSm hSD hhS
  have := hlam
  have hF := measurable_cayF (P := P) (Q := Q)
  have hD0m : MeasurableSet (D0 P Q) := isOpen_cell_domain.measurableSet
  have hbeta : ∀ T, MeasurableSet T →
      betaH P Q lam T = ∫⁻ x in cayF P Q ⁻¹' T ∩ D0 P Q, rhoH P Q x ∂lam := by
    intro T hT
    rw [betaH, Measure.map_apply hF hT, withDensity_apply _ (hF hT),
      Measure.restrict_restrict (hF hT)]
  have hhSm : MeasurableSet ((fun g => h * g) '' S) := by
    rw [Set.image_mul_left]
    exact (continuous_const.mul continuous_id).measurable hSm
  set s := cayF P Q ⁻¹' S ∩ D0 P Q with hs
  have hsm : MeasurableSet s := (hF hSm).inter hD0m
  have hmem : ∀ x ∈ s, IsUnit (UpqT.mat (h * cayF P Q x) + 1).det := by
    intro x hx
    have : h * cayF P Q x ∈ cayS (D0 P Q) := hhS ⟨cayF P Q x, hx.1, rfl⟩
    rw [cayley_domain_eq] at this
    exact this
  have hcay : ∀ x ∈ s, cayF P Q (tauL h x) = h * cayF P Q x := fun x hx =>
    cayF_eq_of _ _ (cayInv_rel _ (hmem x hx))
  have himg : cayF P Q ⁻¹' ((fun g => h * g) '' S) ∩ D0 P Q = tauL h '' s := by
    ext X'
    constructor
    · rintro ⟨⟨t, ht, hte⟩, hX'⟩
      obtain ⟨x, hxD, hxt⟩ := hSD ht
      have hcx : cayF P Q x = t := cayF_eq_of _ _ hxt
      refine ⟨x, ⟨by rw [Set.mem_preimage, hcx]; exact ht, hxD⟩, ?_⟩
      show cayInv P Q (h * cayF P Q x) = X'
      rw [hcx]
      rw [show h * t = cayF P Q X' from hte]
      exact cayInv_cayF X' hX'
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨cayF P Q x, hx.1, (hcay x hx).symm⟩, mem_cayley_domain_of _ _ (cayInv_rel _ (hmem x hx))⟩
  have hinj : Set.InjOn (tauL h) s := by
    intro x hx y hy hxy
    have e := hcay x hx
    rw [hxy, hcay y hy] at e
    have hc : cayF P Q x = cayF P Q y := (mul_left_cancel e).symm
    rw [← cayInv_cayF x hx.2, ← cayInv_cayF y hy.2, hc]
  have hderiv : ∀ x ∈ s, ∃ f' : lieU P Q →L[ℝ] lieU P Q,
      (∀ Y : lieU P Q, ((f' Y : lieU P Q) : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) =
        chA h (x : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) *
          (Y : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) *
            chB h (x : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)) ∧
      HasFDerivAt (tauL h) f' x := fun x hx =>
    h2 P Q h x hx.2 (nH_unit h x hx.2 (hmem x hx))
  choose! f' hf'1 hf'2 using hderiv
  have : @BorelSpace (lieU P Q)
      (PseudoMetricSpace.toUniformSpace (α := lieU P Q)).toTopologicalSpace _ := ⟨rfl⟩
  have : @Measure.IsAddHaarMeasure (lieU P Q) _
      (PseudoMetricSpace.toUniformSpace (α := lieU P Q)).toTopologicalSpace _ lam := hlam
  rw [hbeta _ hhSm, hbeta _ hSm, himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul lam hsm
      (fun x hx => (hf'2 x hx).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hsm (fun x hx => ?_)
  exact dens_id h x hx.2 (hmem x hx) _ (h1 P Q _ _ (f' x : lieU P Q →ₗ[ℝ] lieU P Q) (hf'1 x hx))
end HcInf
