-- Prove2me | solution 1 for CVQKD.Operator.lintegral_radialDensity_square
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:42.533094+00:00
-- url     : https://prove2.me/submissions/a9cc3685-9d9a-4d8c-8d95-dbf191d3f229

import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CVQKD.Operator

private theorem hasDerivAt_radialMomentPrimitive (j : Fin 3) {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (radialMomentPrimitive j) (x^j.val/(1-x)^4) x := by
  have hnx : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hid := hasDerivAt_id x
  have hsub := (hasDerivAt_const x (1:ℝ)).sub hid
  fin_cases j
  · convert! ((hsub.inv hnx).pow 3).div_const 3 using 1
    dsimp [radialMomentPrimitive]
    field_simp
    ring
  · convert! (((hid.const_mul 3).sub_const 1).div
      ((hsub.pow 3).const_mul 6)
      (by simpa using mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (pow_ne_zero 3 hnx))) using 1
    dsimp [radialMomentPrimitive]
    field_simp
    ring
  · convert! (hid.pow 3).div ((hsub.pow 3).const_mul 3)
      (by simpa using mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (pow_ne_zero 3 hnx)) using 1
    dsimp [radialMomentPrimitive]
    field_simp
    ring

private theorem integral_radialMoment {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (j : Fin 3) :
    (∫ x in (0:ℝ)..η, x^j.val/(1-x)^4) =
      radialMomentPrimitive j η - radialMomentPrimitive j 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    apply hasDerivAt_radialMomentPrimitive j
    rw [uIcc_of_le hη0] at hx
    linarith [hx.2]
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    apply pow_ne_zero
    rw [uIcc_of_le hη0] at hx
    linarith [hx.2]

private theorem integral_Ioo_radialMoment {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (j : Fin 3) :
    (∫ x in Ioo (0:ℝ) η, x^j.val/(1-x)^4) =
      radialMomentPrimitive j η - radialMomentPrimitive j 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη0]
  exact integral_radialMoment hη0 hη1 j

/-- Exact radial truncation mass, before the matrix-measure pushforward bridge. -/
private theorem integral_radialDensity_square (n : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (∫ p in Ioo 0 η ×ˢ Ioo 0 η, Gaussian.radialDensity n p.1 p.2
      ∂(volume.prod volume)) = Gaussian.aN n / 12 * (η/(1-η))^4 := by
  have hm (j : ℕ) := integrableOn_radialMoment hη1 j
  have hp (j l : ℕ) : IntegrableOn
      (fun p : ℝ × ℝ => (p.1^j/(1-p.1)^4)*(p.2^l/(1-p.2)^4))
      (Ioo 0 η ×ˢ Ioo 0 η) (volume.prod volume) := by
    have h := (hm j).mul_prod (hm l)
    rwa [Measure.prod_restrict] at h
  simp_rw [radialDensity_eq_moments]
  have hs := integral_sub ((hp 2 0).add (hp 0 2)) ((hp 1 1).const_mul 2)
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, hs, integral_add (hp 2 0) (hp 0 2), integral_const_mul]
  have hprod (j l : ℕ) :
      (∫ p in Ioo 0 η ×ˢ Ioo 0 η, (p.1^j/(1-p.1)^4)*(p.2^l/(1-p.2)^4)
        ∂(volume.prod volume)) =
      (∫ x in Ioo 0 η, x^j/(1-x)^4) * (∫ y in Ioo 0 η, y^l/(1-y)^4) :=
    setIntegral_prod_mul (fun x : ℝ => x^j/(1-x)^4)
      (fun y : ℝ => y^l/(1-y)^4) (Ioo 0 η) (Ioo 0 η)
  rw [hprod, hprod, hprod]
  rw [integral_Ioo_radialMoment hη0 hη1 ⟨0,by decide⟩,
    integral_Ioo_radialMoment hη0 hη1 ⟨1,by decide⟩,
    integral_Ioo_radialMoment hη0 hη1 ⟨2,by decide⟩]
  simp only [radialMomentPrimitive, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
    sub_zero, inv_one, one_pow, zero_div, zero_pow (by decide : 3 ≠ 0)]
  have hη : 1-η ≠ 0 := by linarith
  field_simp
  ring

private theorem integrableOn_radialDensity_square (n : ℕ) {η : ℝ} (hη1 : η < 1) :
    IntegrableOn (fun p : ℝ × ℝ => Gaussian.radialDensity n p.1 p.2)
      (Ioo 0 η ×ˢ Ioo 0 η) (volume.prod volume) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => Gaussian.radialDensity n p.1 p.2)
      (Icc (0,0) (η,η)) := by
    unfold Gaussian.radialDensity
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 4 (by linarith [hp.2.1]))) (pow_ne_zero 4 (by linarith [hp.2.2]))
  apply hc.integrableOn_Icc.mono_set
  intro p hp
  exact ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators
open CVQKD
open CVQKD.Operator

theorem solution {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (∫⁻ p in Ioo 0 η ×ˢ Ioo 0 η, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2)
      ∂(volume.prod volume)) = ENNReal.ofReal (Gaussian.aN n / 12 * (η/(1-η))^4) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_radialDensity_square n hη1)
    (Filter.Eventually.of_forall (fun p => radialDensity_nonneg hn p.1 p.2)),
    integral_radialDensity_square n hη0 hη1]
