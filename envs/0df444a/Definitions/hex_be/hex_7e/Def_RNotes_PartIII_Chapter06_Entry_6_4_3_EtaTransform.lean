-- Prove2me | Definitions.hex_be.hex_7e.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EtaTransform
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_EtaTransform
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:07.801086+00:00
-- url     : https://prove2.me/theorems/be7e6f24-2d13-58d3-9f98-95a0a06aeb77
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_EtaTransform
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_EtaTransform` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_EtaTransform of the rnote repository at 70aab5fc.

import Definitions.hex_ea.hex_02.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_PeriodHelpers
import Definitions.hex_ad.hex_7d.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EtaProduct
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED / NOT RUN. rnote source9a4ce9d8f6041aa95a06837fbd579c4dbde785a3;
Mathlib v4.28.0 pin8f9d9cff6bd728b17a24e163c9402775d9e6a365.
PeriodHelpers is now integrated; EtaProduct is the separately supplied audited
candidate under its intended integration name. No newer Discriminant/SqrtDeriv
module is imported: neither exists at this pinned Mathlib revision.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open UpperHalfPlane
open scoped Topology

noncomputable def S643 (z : ℂ) : ℂ := -1 / z
noncomputable def T643 (z : ℂ) : ℂ := z + 1

lemma S643_mem {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    S643 z ∈ upperHalfPlaneSet := by
  simpa [S643] using UpperHalfPlane.im_pnat_div_pos 1 (⟨z, hz⟩ : ℍ)

lemma T643_mem {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    T643 z ∈ upperHalfPlaneSet := by
  change 0 < (z + 1).im
  simpa using hz

lemma S643_hasDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt S643 (1 / z ^ 2) z := by
  unfold S643
  have hinv := (hasDerivAt_id z).inv hz
  have hneg := hinv.const_mul (-1 : ℂ)
  convert hneg using 1 <;> (try rfl) <;> simp [one_div] <;> ring

lemma q643_T (z : ℂ) : q643 (T643 z) = q643 z := by
  simp only [q643, T643, mul_add, mul_one]
  exact Complex.exp_periodic _

lemma eta24_T (z : ℂ) : eta24 (T643 z) = eta24 z := by
  rw [eta24_eq_q_mul_eulerDisk643, eta24_eq_q_mul_eulerDisk643, q643_T]

lemma eta24_logDeriv {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    logDeriv eta24 z = 2 * (Real.pi : ℂ) * Complex.I * EisensteinSeries.E2 ⟨z, hz⟩ := by
  unfold eta24
  rw [logDeriv_fun_pow (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz),
    ModularForm.logDeriv_eta_eq_E2 (⟨z, hz⟩ : ℍ)]
  ring

private lemma eta24_logDeriv_eq_G2 (z : ℍ) :
    logDeriv eta24 z = (6 * Complex.I / (Real.pi : ℂ)) * EisensteinSeries.G2 z := by
  rw [eta24_logDeriv z.2]
  simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi] <;> ring

lemma eta24_logDeriv_S {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    logDeriv eta24 (S643 z) / z ^ 2 = logDeriv eta24 z + 12 / z := by
  let τ : ℍ := ⟨z, hz⟩
  let σ : ℍ := ⟨S643 z, S643_mem hz⟩
  have hz0 : z ≠ 0 := τ.ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG := EisensteinSeries.G2_S_transform τ
  -- The pinned action theorem gives S • τ = (-τ)⁻¹.
  have hSact : ModularGroup.S • τ = σ := by
    rw [UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    simp [σ, τ, S643, inv_neg]
    <;> field_simp [hz0]
    <;> ring
  rw [hSact] at hG
  -- Rearrange G2 τ = z⁻² G2 σ + 2πi/z.
  have hG' : EisensteinSeries.G2 σ / z ^ 2 =
      EisensteinSeries.G2 τ - 2 * (Real.pi : ℂ) * Complex.I / z := by
    have hτ : (τ : ℂ) = z := rfl
    rw [hτ] at hG
    apply (eq_sub_iff_add_eq).2
    calc
      EisensteinSeries.G2 σ / z ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I / z =
          (z ^ 2)⁻¹ * EisensteinSeries.G2 σ -
            -2 * (Real.pi : ℂ) * Complex.I / z := by
        ring
      _ = EisensteinSeries.G2 τ := hG.symm
  change logDeriv eta24 (σ : ℂ) / z ^ 2 = logDeriv eta24 (τ : ℂ) + 12 / z
  rw [eta24_logDeriv_eq_G2 σ, eta24_logDeriv_eq_G2 τ]
  calc
    (6 * Complex.I / (Real.pi : ℂ) * EisensteinSeries.G2 σ) / z ^ 2 =
        (6 * Complex.I / (Real.pi : ℂ)) * (EisensteinSeries.G2 σ / z ^ 2) := by ring
    _ = (6 * Complex.I / (Real.pi : ℂ)) *
        (EisensteinSeries.G2 τ - 2 * (Real.pi : ℂ) * Complex.I / z) := by rw [hG']
    _ = (6 * Complex.I / (Real.pi : ℂ)) * EisensteinSeries.G2 τ + 12 / z := by
      field_simp [hpi, hz0] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma eta24_S {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    eta24 (S643 z) = z ^ 12 * eta24 z := by
  let f : ℂ → ℂ := eta24 ∘ S643
  let g : ℂ → ℂ := fun w => w ^ 12 * eta24 w
  have hf : DifferentiableOn ℂ f upperHalfPlaneSet := by
    intro w hw
    exact ((eta24_differentiableAt_candidate (S643_mem hw)).comp w
      (S643_hasDerivAt (⟨w, hw⟩ : ℍ).ne_zero).differentiableAt).differentiableWithinAt
  have hg : DifferentiableOn ℂ g upperHalfPlaneSet := by
    intro w hw
    exact (((differentiableAt_id.pow 12).mul
      (eta24_differentiableAt_candidate hw))).differentiableWithinAt
  have hgn : ∀ w ∈ upperHalfPlaneSet, g w ≠ 0 := by
    intro w hw
    exact mul_ne_zero (pow_ne_zero 12 (⟨w, hw⟩ : ℍ).ne_zero)
      (eta24_ne_zero_candidate hw)
  have hfn : ∀ w ∈ upperHalfPlaneSet, f w ≠ 0 := by
    intro w hw
    exact eta24_ne_zero_candidate (S643_mem hw)
  have hlog : Set.EqOn (logDeriv f) (logDeriv g) upperHalfPlaneSet := by
    intro w hw
    have hw0 := (⟨w, hw⟩ : ℍ).ne_zero
    change logDeriv (eta24 ∘ S643) w =
      logDeriv (fun t : ℂ => t ^ 12 * eta24 t) w
    have hpow : DifferentiableAt ℂ (fun t : ℂ => t ^ 12) w :=
      differentiableAt_id.pow 12
    rw [logDeriv_comp (eta24_differentiableAt_candidate (S643_mem hw))
      (S643_hasDerivAt hw0).differentiableAt,
      (S643_hasDerivAt hw0).deriv]
    have hmul : logDeriv (fun t : ℂ => t ^ 12 * eta24 t) w =
        logDeriv (fun t : ℂ => t ^ 12) w + logDeriv eta24 w := by
      apply logDeriv_mul
      · exact pow_ne_zero 12 hw0
      · exact eta24_ne_zero_candidate hw
      · exact hpow
      · exact eta24_differentiableAt_candidate hw
    rw [hmul, logDeriv_pow]
    have h := eta24_logDeriv_S hw
    linear_combination h
  have hconst := (logDeriv_eqOn_iff hf hg isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected hgn hfn).mp hlog
  rcases hconst with ⟨c, hc0, hc⟩
  have hI : Complex.I ∈ upperHalfPlaneSet := by simp
  have hSI : S643 Complex.I = Complex.I := by norm_num [S643]
  have hI12 : Complex.I ^ 12 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, Complex.I_pow_four, one_pow]
  have he := hc (show Complex.I ∈ upperHalfPlaneSet by simp)
  simp only [f, g, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hSI, hI12, one_mul] at he
  have hc1 : c = 1 := by
    apply mul_right_cancel₀ (eta24_ne_zero_candidate hI)
    simpa using he.symm
  have hz' := hc hz
  simpa only [f, g, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hc1, one_mul] using hz'

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


