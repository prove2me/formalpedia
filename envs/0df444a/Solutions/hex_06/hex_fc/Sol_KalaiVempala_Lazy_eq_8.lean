-- Prove2me | solution 1 for KalaiVempala.Lazy.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:49:22.911759+00:00
-- url     : https://prove2.me/submissions/afc73207-a33d-4eb3-9168-2b833f05c8e9

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_06.hex_0b.Def_KalaiVempala_Lazy_Setting

set_option autoImplicit false
open MeasureTheory OracleRO.ApproxFPL

namespace KalaiVempala.Lazy

noncomputable def wr {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ := (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|))

lemma wr_pos {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) : 0 < wr ε x := by
  unfold wr; positivity

lemma wr_neg {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : wr ε (-x) = wr ε x := by
  unfold wr; simp

lemma wr_meas {n : ℕ} (ε : ℝ) : Measurable (wr (n := n) ε) := by
  unfold wr; fun_prop

lemma acc_mul {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v p : Fin n → ℝ) :
    wr ε p * fllStarAccept ε v p = min (wr ε p) (wr ε (p - v)) := by
  unfold fllStarAccept
  have h1 : wr ε p * Real.exp (-(ε * (∑ i, |p i - v i| - ∑ i, |p i|))) = wr ε (p - v) := by
    unfold wr
    have : Real.exp (-(ε * ∑ i, |p i|)) * Real.exp (-(ε * (∑ i, |p i - v i| - ∑ i, |p i|)))
        = Real.exp (-(ε * ∑ i, |(p - v) i|)) := by
      rw [← Real.exp_add]; congr 1; simp only [Pi.sub_apply]; ring
    rw [mul_assoc, this]
  rw [mul_min_of_nonneg _ _ (wr_pos ε hε p).le, mul_one, h1]

lemma kern_apply {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) (p : Fin n → ℝ) :
    (ENNReal.ofReal (fllStarAccept ε v p) • Measure.dirac (p, p - v)
    + ENNReal.ofReal (1 - fllStarAccept ε v p) • Measure.dirac (p, -p)) (Prod.snd ⁻¹' B)
    = ENNReal.ofReal (fllStarAccept ε v p) * B.indicator 1 (p - v)
      + ENNReal.ofReal (1 - fllStarAccept ε v p) * B.indicator 1 (-p) := by
  have hm : MeasurableSet (Prod.snd ⁻¹' B : Set ((Fin n → ℝ) × (Fin n → ℝ))) := measurable_snd hB
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  simp only [Set.indicator, Set.mem_preimage, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rfl


lemma lint_neg {n : ℕ} (f : (Fin n → ℝ) → ENNReal) :
    ∫⁻ p, f (-p) = ∫⁻ p, f p := by
  have : Measure.IsNegInvariant (volume : Measure (Fin n → ℝ)) := inferInstance
  exact lintegral_neg_eq_self f


lemma acc_meas {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) : Measurable (fllStarAccept ε v) := by
  unfold fllStarAccept; fun_prop

theorem main {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ) :
    (fllStarJoint ε v (KalaiVempala.Multiplicative.laplaceLaw n ε)).map Prod.snd
      = KalaiVempala.Multiplicative.laplaceLaw n ε := by
  have hker : Measurable (fun p : Fin n → ℝ =>
      ENNReal.ofReal (fllStarAccept ε v p) • Measure.dirac (p, p - v)
      + ENNReal.ofReal (1 - fllStarAccept ε v p) • Measure.dirac (p, -p)) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have h1 : Measurable (fun p : Fin n → ℝ => Measure.dirac (p, p - v) s) :=
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (by fun_prop : Measurable fun p : Fin n → ℝ => (p, p - v)))
    have h2 : Measurable (fun p : Fin n → ℝ => Measure.dirac (p, -p) s) :=
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (by fun_prop : Measurable fun p : Fin n → ℝ => (p, -p)))
    have h3 : Measurable (fun p : Fin n → ℝ => ENNReal.ofReal (fllStarAccept ε v p)) :=
      ENNReal.measurable_ofReal.comp (acc_meas ε v)
    have h4 : Measurable (fun p : Fin n → ℝ => ENNReal.ofReal (1 - fllStarAccept ε v p)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (acc_meas ε v))
    exact (h3.mul h1).add (h4.mul h2)
  ext B hB
  rw [Measure.map_apply measurable_snd hB]
  unfold fllStarJoint
  rw [Measure.bind_apply (measurable_snd hB) hker.aemeasurable]
  simp_rw [kern_apply ε v B hB]
  have hind : Measurable (B.indicator (1 : (Fin n → ℝ) → ENNReal)) :=
    measurable_one.indicator hB
  have hLHS : KalaiVempala.Multiplicative.laplaceLaw n ε
      = volume.withDensity (fun x => ENNReal.ofReal (wr ε x)) := rfl
  set m : (Fin n → ℝ) → ℝ := fun p => min (wr ε p) (wr ε (p - v)) with hm
  have hmeas_m : Measurable m := by
    refine Measurable.min (wr_meas ε) ((wr_meas ε).comp (by fun_prop))
  rw [hLHS, lintegral_withDensity_eq_lintegral_mul _ ((wr_meas ε).ennreal_ofReal) (by
      have h3 : Measurable (fun p : Fin n → ℝ => ENNReal.ofReal (fllStarAccept ε v p)) :=
        ENNReal.measurable_ofReal.comp (acc_meas ε v)
      have h4 : Measurable (fun p : Fin n → ℝ => ENNReal.ofReal (1 - fllStarAccept ε v p)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.sub (acc_meas ε v))
      exact (h3.mul (hind.comp (by fun_prop))).add (h4.mul (hind.comp (by fun_prop))))]
  have hpt : ∀ p : Fin n → ℝ, ENNReal.ofReal (wr ε p) * (
      ENNReal.ofReal (fllStarAccept ε v p) * B.indicator 1 (p - v)
      + ENNReal.ofReal (1 - fllStarAccept ε v p) * B.indicator 1 (-p))
      = ENNReal.ofReal (m p) * B.indicator 1 (p - v)
        + ENNReal.ofReal (wr ε p - m p) * B.indicator 1 (-p) := by
    intro p
    have ha := acc_mul ε hε v p
    have hwp := wr_pos ε hε p
    have ha0 : 0 ≤ fllStarAccept ε v p := by
      unfold fllStarAccept; exact le_min zero_le_one (Real.exp_pos _).le
    have ha1 : fllStarAccept ε v p ≤ 1 := min_le_left _ _
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hwp.le, ← ENNReal.ofReal_mul hwp.le]
    rw [ha, mul_sub, mul_one, ha]
  simp_rw [Pi.mul_apply, hpt]
  have hmle : ∀ p, m p ≤ wr ε p := fun p => min_le_left _ _
  have hm0 : ∀ p, 0 ≤ m p := fun p => le_min (wr_pos ε hε p).le (wr_pos ε hε _).le
  have hmE : Measurable (fun p : Fin n → ℝ => ENNReal.ofReal (m p) * B.indicator 1 (p - v)) :=
    (ENNReal.measurable_ofReal.comp hmeas_m).mul (hind.comp (by fun_prop))
  rw [lintegral_add_left hmE]
  have e1 : ∫⁻ p, ENNReal.ofReal (m p) * B.indicator 1 (p - v)
      = ∫⁻ q, ENNReal.ofReal (min (wr ε (q + v)) (wr ε q)) * B.indicator 1 q := by
    rw [← lintegral_sub_right_eq_self (fun q => ENNReal.ofReal (min (wr ε (q + v)) (wr ε q)) * B.indicator 1 q) v]
    simp [hm]
  have e2 : ∫⁻ p, ENNReal.ofReal (wr ε p - m p) * B.indicator 1 (-p)
      = ∫⁻ q, ENNReal.ofReal (wr ε q - min (wr ε (q + v)) (wr ε q)) * B.indicator 1 q := by
    rw [← lint_neg (fun q => ENNReal.ofReal (wr ε q - min (wr ε (q + v)) (wr ε q)) * B.indicator 1 q)]
    refine lintegral_congr (fun p => ?_)
    have : -p + v = -(p - v) := by abel
    simp only [hm, this, wr_neg]
    rw [min_comm]
  have hm2 : Measurable (fun q : Fin n → ℝ => ENNReal.ofReal (min (wr ε (q + v)) (wr ε q)) * B.indicator 1 q) :=
    (ENNReal.measurable_ofReal.comp (Measurable.min ((wr_meas ε).comp (by fun_prop)) (wr_meas ε))).mul hind
  rw [e1, e2, ← lintegral_add_left hm2]
  rw [withDensity_apply _ hB, ← lintegral_indicator hB]
  refine lintegral_congr (fun q => ?_)
  have h1 : 0 ≤ min (wr ε (q + v)) (wr ε q) := le_min (wr_pos ε hε _).le (wr_pos ε hε _).le
  have h2 : min (wr ε (q + v)) (wr ε q) ≤ wr ε q := min_le_right _ _
  rw [← add_mul, ← ENNReal.ofReal_add h1 (by linarith)]
  simp only [add_sub_cancel]
  by_cases hq : q ∈ B <;> simp [Set.indicator, hq]

end KalaiVempala.Lazy

open MeasureTheory OracleRO.ApproxFPL

theorem solution {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ) :
    (KalaiVempala.Lazy.fllStarJoint ε v (KalaiVempala.Multiplicative.laplaceLaw n ε)).map Prod.snd = KalaiVempala.Multiplicative.laplaceLaw n ε :=
  KalaiVempala.Lazy.main ε hε v
