-- Prove2me | solution 1 for Kyprianou.Ch06.finiteClockPositiveDiscountExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:51:55.442608+00:00
-- url     : https://prove2.me/submissions/92cc4d50-4282-4957-b2f4-4007d5b66ec0

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- A finite-valued increasing clock has strictly positive inverse-time exponent at positive discount. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (p k : ℝ) (hp : 0 < p)
    (hLaw : ∀ s : NNReal, (∫ w, let t := inverseLocalTime L s w
      if t = ⊤ then (0:ℝ) else Real.exp (-p * (((t.untopD 0 : NNReal):ℝ))) ∂P) =
      Real.exp (-(s:ℝ)*k)) : 0 < k := by
  by_contra! hk
  have hzero (n : ℕ) : ∀ᵐ w ∂P, inverseLocalTime L (n:NNReal) w = 0 := by
    let T := inverseLocalTime L (n:NNReal)
    let f (w : Omega) := if T w = ⊤ then (0:ℝ) else
      Real.exp (-p * (((T w).untopD 0 : NNReal):ℝ))
    have hI : (∫ w, f w ∂P) = Real.exp (-(n:ℝ)*k) := by simpa [f,T] using hLaw (n:NNReal)
    have hfi : Integrable f P := by
      by_contra hn
      rw [integral_undef hn] at hI
      exact (Real.exp_pos _).ne' hI.symm
    have hbd (w : Omega) : f w ≤ 1 := by
      dsimp [f]
      split_ifs
      · exact zero_le_one
      · exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (NNReal.coe_nonneg _))
    have hi := integral_mono_ae hfi (integrable_const (1:ℝ)) (Eventually.of_forall hbd)
    have h1 : 1 ≤ ∫ w, f w ∂P := by
      rw [hI]
      exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) hk)
    have hEq : (∫ w, f w ∂P) = 1 := le_antisymm (by simpa [Measure.real,measure_univ] using hi) h1
    have hz : (∫ w, 1-f w ∂P) = 0 := by
      rw [integral_sub (integrable_const 1) hfi,hEq]
      simp [Measure.real,measure_univ]
    have hAE := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun w => sub_nonneg.mpr (hbd w))
      ((integrable_const 1).sub hfi)).mp hz
    filter_upwards [hAE] with w hw
    change 1-f w = 0 at hw
    have hf : f w = 1 := by linarith
    by_cases ht : T w = ⊤
    · simp [f,ht] at hf
    · have he : Real.exp (-p * (((T w).untopD 0 : NNReal):ℝ)) = Real.exp 0 := by
        simpa [f,ht] using hf
      have hprod := Real.exp_injective he
      have hval : ((T w).untopD 0 : NNReal) = 0 := by
        have hv : (((T w).untopD 0 : NNReal):ℝ) = 0 :=
          (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr hp.ne')
        exact_mod_cast hv
      change T w = 0
      cases hT : T w with
      | top => exact (ht hT).elim
      | coe t =>
        rw [hT] at hval
        change t = 0 at hval
        simp [hval]
  have hAll := ae_all_iff.mpr hzero
  have hFalse : ∀ᵐ w ∂P, False := by
    filter_upwards [hAll,hmono] with w hw hm
    obtain ⟨n,hn⟩ := exists_nat_gt (L 1 w)
    have hT : (1 : WithTop NNReal) ≤ inverseLocalTime L (n:NNReal) w := by
      unfold inverseLocalTime
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! ht1
      exact (not_lt_of_ge ((hm ht1.le).trans hn.le)) ht
    rw [hw n] at hT
    exact (not_le_of_gt (by norm_num : (0:WithTop NNReal) < 1)) hT
  have hP : P = 0 := by simpa using hFalse
  have h := measure_univ (μ := P)
  rw [hP] at h
  simp at h
