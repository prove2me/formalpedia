-- Prove2me | solution 1 for LEDPCount.lemma_2_16
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:29:04.474561+00:00
-- url     : https://prove2.me/submissions/40415126-5314-433a-a991-5f71ab37e613

import Mathlib
import Definitions.hex_0d.hex_85.Def_LEDPCount_IsLocalRandomizer
import Definitions.hex_01.hex_f8.Def_LEDPCount_rr

open MeasureTheory LEDPCount

lemma ledp216_apply (ε : ℝ) (b : Bool) (T : Set Bool) :
    rrBit ε b T = ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) * T.indicator 1 b +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) * T.indicator 1 (!b) := by
  simp [rrBit, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := T))]

lemma ledp216_dp (ε : ℝ) (hε : 0 < ε) (b : Bool) (T : Set Bool) :
    rrBit ε b T ≤ ENNReal.ofReal (Real.exp ε) * rrBit ε (!b) T := by
  rw [ledp216_apply, ledp216_apply, Bool.not_not]
  set E := Real.exp ε
  have hE : 1 ≤ E := Real.one_le_exp hε.le
  have hp : ENNReal.ofReal (E / (E + 1)) = ENNReal.ofReal E * ENNReal.ofReal (1 / (E + 1)) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
  have hE1 : (1 : ENNReal) ≤ ENNReal.ofReal E := by simpa using ENNReal.ofReal_le_ofReal hE
  set q := ENNReal.ofReal (1 / (E + 1))
  set Ee := ENNReal.ofReal E
  rw [hp, mul_add]
  have h1 : Ee * q * T.indicator 1 b ≤ Ee * (q * T.indicator 1 b) := by rw [mul_assoc]
  have h2 : q * T.indicator 1 (!b) ≤ Ee * (Ee * q * T.indicator 1 (!b)) := by
    calc q * T.indicator 1 (!b) = 1 * (1 * q * T.indicator 1 (!b)) := by simp
      _ ≤ Ee * (Ee * q * T.indicator 1 (!b)) := by gcongr
  calc Ee * q * T.indicator 1 b + q * T.indicator 1 (!b)
      ≤ Ee * (q * T.indicator 1 b) + Ee * (Ee * q * T.indicator 1 (!b)) := add_le_add h1 h2
    _ = _ := add_comm _ _

instance ledp216_finite (ε : ℝ) (b : Bool) : IsFiniteMeasure (rrBit ε b) :=
  ⟨by simp [rrBit, ENNReal.add_lt_top]⟩

lemma ledp216_singleton {t : ℕ} (ε : ℝ) (a y : Fin t → Bool) :
    rr ε a {y} = ∏ i, rrBit ε (a i) {y i} := by
  have : ({y} : Set (Fin t → Bool)) = Set.univ.pi fun i => {y i} := by
    ext z; simp [funext_iff]
  rw [rr, this, Measure.pi_pi]

lemma ledp216_point {t : ℕ} (ε : ℝ) (hε : 0 < ε) (a a' : Fin t → Bool)
    (h : PrivLearn.Generic.Neighbors a a') (y : Fin t → Bool) :
    rr ε a {y} ≤ ENNReal.ofReal (Real.exp ε) * rr ε a' {y} := by
  obtain ⟨i, hi, hj⟩ := h
  have hai : a' i = !(a i) := by cases h1 : a i <;> cases h2 : a' i <;> simp_all
  rw [ledp216_singleton, ledp216_singleton, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  have hrest : ∏ j ∈ Finset.univ.erase i, rrBit ε (a j) {y j} =
      ∏ j ∈ Finset.univ.erase i, rrBit ε (a' j) {y j} :=
    Finset.prod_congr rfl fun j hj' => by rw [hj j (Finset.ne_of_mem_erase hj')]
  rw [hrest, hai]
  gcongr
  exact ledp216_dp ε hε _ _

theorem solution (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    LEDPCount.IsLocalRandomizer (fun a : Fin t → Bool => LEDPCount.rr ε a) ε := by
  intro a a' h S _
  simp only [ENNReal.ofReal_zero, add_zero]
  have hS : S = ↑(Set.toFinite S).toFinset := (Set.Finite.coe_toFinset _).symm
  rw [hS, ← MeasureTheory.sum_measure_singleton, ← MeasureTheory.sum_measure_singleton, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => ledp216_point ε hε a a' h y
