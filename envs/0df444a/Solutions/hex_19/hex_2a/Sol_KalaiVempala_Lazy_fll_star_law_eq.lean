-- Prove2me | solution 1 for KalaiVempala.Lazy.fll_star_law_eq
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:49:47.152227+00:00
-- url     : https://prove2.me/submissions/affd1d84-4e2f-44eb-b2b8-d788e6bc6060

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_06.hex_0b.Def_KalaiVempala_Lazy_Setting

set_option autoImplicit false
open MeasureTheory

namespace KalaiVempala.Lazy

noncomputable def ww {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ := (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|))

lemma ww_pos {n : ℕ} (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) : 0 < ww ε x := by
  unfold ww; positivity

lemma ww_neg {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ww ε (-x) = ww ε x := by
  unfold ww; simp

lemma ww_meas {n : ℕ} (ε : ℝ) : Measurable (ww (n := n) ε) := by
  unfold ww; fun_prop

lemma acc_mul {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v p : Fin n → ℝ) :
    fllStarAccept ε v p * ww ε p = min (ww ε p) (ww ε (p - v)) := by
  unfold fllStarAccept
  have h1 : ww ε (p - v) = ww ε p * Real.exp (-(ε * (∑ i, |p i - v i| - ∑ i, |p i|))) := by
    unfold ww
    simp only [Pi.sub_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 3
    ring
  rw [h1]
  have := ww_pos ε hε p
  rw [min_mul_of_nonneg _ _ this.le]
  rw [mul_comm]; simp [mul_comm]

lemma acc_le {n : ℕ} (ε : ℝ) (v p : Fin n → ℝ) : fllStarAccept ε v p ≤ 1 := min_le_left _ _
lemma acc_nonneg {n : ℕ} (ε : ℝ) (v p : Fin n → ℝ) : 0 ≤ fllStarAccept ε v p :=
  le_min zero_le_one (Real.exp_pos _).le


lemma kern_meas {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) :
    Measurable fun p : Fin n → ℝ => ENNReal.ofReal (fllStarAccept ε v p) • Measure.dirac (p, p - v)
    + ENNReal.ofReal (1 - fllStarAccept ε v p) • Measure.dirac (p, -p) := by
  have ha : Measurable (fllStarAccept (n := n) ε v) := by unfold fllStarAccept; fun_prop
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  simp_rw [Measure.dirac_apply' _ hs]
  have hi : Measurable (s.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) :=
    measurable_one.indicator hs
  refine Measurable.add (Measurable.mul (by fun_prop) (hi.comp (by fun_prop)))
    (Measurable.mul (by fun_prop) (hi.comp (by fun_prop)))


lemma kern_aux {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    Measurable fun p : Fin n → ℝ => ENNReal.ofReal (fllStarAccept ε v p) * (Set.indicator (Prod.snd ⁻¹' A) 1 (p, p - v) : ENNReal) + ENNReal.ofReal (1 - fllStarAccept ε v p) * (Set.indicator (Prod.snd ⁻¹' A) 1 (p, -p) : ENNReal) := by
  have ha : Measurable (fllStarAccept (n := n) ε v) := by unfold fllStarAccept; fun_prop
  have hi : Measurable (Set.indicator (Prod.snd ⁻¹' A) (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) :=
    measurable_one.indicator (measurable_snd hA)
  exact Measurable.add (Measurable.mul (by fun_prop) (hi.comp (by fun_prop)))
    (Measurable.mul (by fun_prop) (hi.comp (by fun_prop)))

lemma step {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ) :
    (fllStarJoint ε v (KalaiVempala.Multiplicative.laplaceLaw n ε)).map Prod.snd
      = KalaiVempala.Multiplicative.laplaceLaw n ε := by
  have hL : KalaiVempala.Multiplicative.laplaceLaw n ε
      = volume.withDensity (fun x => ENNReal.ofReal (ww ε x)) := rfl
  ext A hA
  rw [Measure.map_apply measurable_snd hA]
  unfold fllStarJoint
  rw [Measure.bind_apply (measurable_snd hA) (kern_meas ε v).aemeasurable]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  simp_rw [Measure.dirac_apply' _ (measurable_snd hA)]
  have hm : Measurable (fun x => ENNReal.ofReal (ww (n := n) ε x)) :=
    ENNReal.measurable_ofReal.comp (ww_meas ε)
  rw [hL, lintegral_withDensity_eq_lintegral_mul _ hm (kern_aux ε v hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  set h1 : (Fin n → ℝ) → ENNReal := fun q => ENNReal.ofReal (min (ww ε (q + v)) (ww ε q)) with hh1
  set h2 : (Fin n → ℝ) → ENNReal := fun q => ENNReal.ofReal (ww ε q - min (ww ε (q + v)) (ww ε q)) with hh2
  have hpt : ∀ p : Fin n → ℝ, (ENNReal.ofReal (ww ε p)) * (ENNReal.ofReal (fllStarAccept ε v p) * (Prod.snd ⁻¹' A).indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (p, p - v) +
        ENNReal.ofReal (1 - fllStarAccept ε v p) * (Prod.snd ⁻¹' A).indicator 1 (p, -p))
      = A.indicator h1 (p - v) + A.indicator h2 (-p) := by
    intro p
    have e1 : ENNReal.ofReal (ww ε p) * ENNReal.ofReal (fllStarAccept ε v p) = ENNReal.ofReal (min (ww ε p) (ww ε (p - v))) := by
      rw [← ENNReal.ofReal_mul (ww_pos ε hε p).le, mul_comm, acc_mul ε hε]
    have e2 : ENNReal.ofReal (ww ε p) * ENNReal.ofReal (1 - fllStarAccept ε v p) = ENNReal.ofReal (ww ε p - min (ww ε p) (ww ε (p - v))) := by
      rw [← ENNReal.ofReal_mul (ww_pos ε hε p).le, ← acc_mul ε hε]; congr 1; ring
    rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
    have a1 : ww ε (p - v + v) = ww ε p := by simp
    have a2 : ww ε (-p + v) = ww ε (p - v) := by rw [← ww_neg ε (p - v)]; congr 1; abel
    have a3 : ww ε (-p) = ww ε p := ww_neg ε p
    by_cases hp1 : p - v ∈ A <;> by_cases hp2 : -p ∈ A <;>
      simp [Set.indicator, hp1, hp2, hh1, hh2, a1, a2, a3, min_comm]
  have hm1 : Measurable h1 := by
    simp only [hh1]; exact ENNReal.measurable_ofReal.comp (by have := ww_meas (n := n) ε; fun_prop)
  have hm2 : Measurable h2 := by
    simp only [hh2]; exact ENNReal.measurable_ofReal.comp (by have := ww_meas (n := n) ε; fun_prop)
  refine (lintegral_congr (fun p => hpt p)).trans ?_
  have hsplit : (∫⁻ p : Fin n → ℝ, (A.indicator h1 (p - v) + A.indicator h2 (-p)))
      = (∫⁻ p : Fin n → ℝ, A.indicator h1 (p - v)) + ∫⁻ p : Fin n → ℝ, A.indicator h2 (-p) :=
    lintegral_add_left ((hm1.indicator hA).comp (measurable_id.sub_const v)) _
  rw [hsplit]
  rw [lintegral_sub_right_eq_self (A.indicator h1) v]
  rw [lintegral_neg_eq_self (A.indicator h2)]
  rw [← lintegral_add_left (hm1.indicator hA)]
  refine lintegral_congr (fun q => ?_)
  by_cases hq : q ∈ A
  · simp only [Set.indicator_of_mem hq, hh1, hh2]
    rw [← ENNReal.ofReal_add (le_min (ww_pos ε hε _).le (ww_pos ε hε _).le) (sub_nonneg.2 (min_le_right _ _))]
    congr 1; ring
  · simp [Set.indicator_of_notMem hq]


theorem main {n : ℕ} (ε : ℝ) (hε : 0 < ε) (s : ℕ → Fin n → ℝ) :
    ∀ t, 1 ≤ t → fllStarLaw ε s t = KalaiVempala.Multiplicative.laplaceLaw n ε := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp [fllStarLaw]
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    show (fllStarJoint ε (s (j + 1)) (fllStarLaw ε s (j + 1))).map Prod.snd = _
    rw [ih]
    exact step ε hε _

end KalaiVempala.Lazy

open MeasureTheory OracleRO.ApproxFPL

theorem solution {n : ℕ} (ε : ℝ) (hε : 0 < ε) (s : ℕ → Fin n → ℝ) :
    ∀ t, 1 ≤ t → KalaiVempala.Lazy.fllStarLaw ε s t = KalaiVempala.Multiplicative.laplaceLaw n ε :=
  KalaiVempala.Lazy.main ε hε s
