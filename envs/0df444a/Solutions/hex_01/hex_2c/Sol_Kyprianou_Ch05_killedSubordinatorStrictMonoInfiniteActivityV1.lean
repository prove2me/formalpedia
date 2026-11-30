-- Prove2me | solution 1 for Kyprianou.Ch05.killedSubordinatorStrictMonoInfiniteActivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:18:56.79231+00:00
-- url     : https://prove2.me/submissions/114d2426-78b3-46d1-8896-c4cf72bea30e

import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_6c.hex_d6.Thm_Kyprianou_Ch05_killedSubordinator_fixedTime_noAtoms_of_infiniteActivity
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Stationary increments and fixed-time atomlessness give strict increase between deterministic times. Intersect the countable rational-pair events and use monotonicity plus density to obtain strict increase at all times. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤) :
    ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w) := by
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P Y death eta hKilled
  have hatom := killedSubordinator_fixedTime_noAtoms_of_infiniteActivity P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hU hInfinite
  have hFixed (s t : NNReal) (hst : s < t) : ∀ᵐ w ∂P, Y s w < Y t w := by
    have hstat := hKilled.1.1.stationary_increments s (t-s)
    have hsum : s+(t-s)=t := add_tsub_cancel_of_le hst.le
    rw [hsum] at hstat
    have hstat' : IdentDistrib (fun w => Y t w - Y s w) (Y (t-s)) P P := by
      have hf : increment Y s t = (fun w => Y t w - Y s w) := rfl
      have hg : increment Y 0 (t-s) = Y (t-s) := by
        funext w
        change Y (t-s) w - Y 0 w = Y (t-s) w
        rw [congrFun hKilled.1.1.start_zero w,sub_zero]
      rw [← hf,← hg]
      exact hstat
    clear hstat
    have hn : P {w | Y t w - Y s w = 0} = 0 := by
      calc
        _ = (P.map (fun w => Y t w - Y s w)) {0} :=
          (Measure.map_apply_of_aemeasurable hstat'.aemeasurable_fst (measurableSet_singleton _)).symm
        _ = (P.map (Y (t-s))) {0} := congrArg (fun M : Measure ℝ => M {0}) hstat'.map_eq
        _ = 0 := by
          rw [Measure.map_apply_of_aemeasurable hstat'.aemeasurable_snd (measurableSet_singleton _)]
          exact hatom (t-s) (tsub_pos_of_lt hst) 0
    have hne : ∀ᵐ w ∂P, Y t w - Y s w ≠ 0 := ae_iff.mpr (by simpa using hn)
    filter_upwards [hKilled.1.2,hne] with w hm h
    exact lt_of_le_of_ne (hm hst.le) (fun he => h (sub_eq_zero.mpr he.symm))
  let qtime : ℚ → NNReal := fun r => Real.toNNReal (r : ℝ)
  have hq : ∀ᵐ w ∂P, ∀ r s : ℚ, qtime r < qtime s → Y (qtime r) w < Y (qtime s) w := by
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    intro s
    by_cases h : qtime r < qtime s
    · filter_upwards [hFixed (qtime r) (qtime s) h] with w hw
      exact fun _ => hw
    · exact Filter.Eventually.of_forall (fun _ hh => False.elim (h hh))
  filter_upwards [hKilled.1.2,hq] with w hm hw
  intro s t hst
  have hst' : (s : ℝ) < (t : ℝ) := hst
  obtain ⟨r,hsr,hrt⟩ := exists_rat_btwn hst'
  obtain ⟨r',hrr,hr't⟩ := exists_rat_btwn hrt
  have hr0 : 0 ≤ (r : ℝ) := NNReal.coe_nonneg s |>.trans hsr.le
  have hr'0 : 0 ≤ (r' : ℝ) := hr0.trans hrr.le
  have h1 : s ≤ qtime r := by
    change (s : ℝ) ≤ (Real.toNNReal (r : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ hr0]
    exact hsr.le
  have h2 : qtime r < qtime r' := by
    change (Real.toNNReal (r : ℝ) : ℝ) < (Real.toNNReal (r' : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ hr0,Real.coe_toNNReal _ hr'0]
    exact hrr
  have h3 : qtime r' ≤ t := by
    change (Real.toNNReal (r' : ℝ) : ℝ) ≤ (t : ℝ)
    rw [Real.coe_toNNReal _ hr'0]
    exact hr't.le
  exact (hm h1).trans_lt ((hw r r' h2).trans_le (hm h3))

