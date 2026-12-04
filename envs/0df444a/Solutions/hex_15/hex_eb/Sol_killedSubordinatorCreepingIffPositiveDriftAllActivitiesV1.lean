-- Prove2me | solution 1 for killedSubordinatorCreepingIffPositiveDriftAllActivitiesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:52:22.29899+00:00
-- url     : https://prove2.me/submissions/b4537b60-13d8-4499-b912-826662057189

import Theorems.hex_55.hex_5b.Thm_Kyprianou_Ch05_creepingDiscountKernelV1
import Theorems.hex_00.hex_9d.Thm_Kyprianou_Ch05_unkilledCreepingMomentPathKernelV1
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_0c.hex_09.Thm_Kyprianou_Ch05_WorkerF_killedLeftLimitVersionExists
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch05_exercise55CreepingPositiveDriftV1
import Theorems.hex_82.hex_24.Thm_Kyprianou_Ch05_exercise55CreepingZeroFiniteActivityV1
import Theorems.hex_2a.hex_21.Thm_Kyprianou_Ch05_exercise55CreepingZeroInfiniteActivityV1
import Mathlib.Tactic.Linarith
import Theorems.hex_4d.hex_45.Thm_Kyprianou_Ch05_killedSubordinatorUnkillV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem independentKillingDoesNotChangeCreepingPositivityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η : ℝ) (hKilled : IsKilledSubordinator P Y death η)
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) :
    0 < creepingProbability P Y death x ↔
      0 < creepingProbability P Y (fun _ => ⊤) x := by
  classical
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨K,hK,kdef,keq⟩ := creepingDiscountKernelV1 P Y death η hKilled T hTm hT E hEm hE
  obtain ⟨K0,hK0,kdef0,keq0⟩ := creepingDiscountKernelV1 P Y (fun _ => ⊤) 0
    (killedSubordinatorUnkillV1 P Y death η hKilled) T hTm hT E hEm hE
  let Q := P.map (fun w t => Y t w)
  have hze (f : NNReal → ℝ) : K (x,f) = 0 ↔ K0 (x,f) = 0 := by
    rw [kdef,kdef0]
    split_ifs <;> simp [ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))]
  have hmK : Measurable (fun f => K (x,f)) := hK.comp (measurable_const.prodMk measurable_id)
  have hmK0 : Measurable (fun f => K0 (x,f)) := hK0.comp (measurable_const.prodMk measurable_id)
  have hz : (∫⁻ f, K (x,f) ∂Q) = 0 ↔ (∫⁻ f, K0 (x,f) ∂Q) = 0 := by
    rw [lintegral_eq_zero_iff hmK,lintegral_eq_zero_iff hmK0]
    constructor <;> intro h
    · filter_upwards [h] with f hf
      exact (hze f).mp hf
    · filter_upwards [h] with f hf
      exact (hze f).mpr hf
  change ((∫⁻ f, K (x,f) ∂(P.map (fun w t => Y t w))) = 0) ↔
    ((∫⁻ f, K0 (x,f) ∂(P.map (fun w t => Y t w))) = 0) at hz
  rw [keq x hx,keq0 x hx,ENNReal.ofReal_eq_zero,ENNReal.ofReal_eq_zero] at hz
  simpa only [not_le] using not_congr hz

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death η)
    (hTriplet : IsKilledLaplaceTriplet η d Pi Φ)
    (hLaplaceLaw : ∀ (t : NNReal) (θ : ℝ), 0 ≤ θ →
        (∫ w, Real.exp (-θ * Y t w) ∂P) = Real.exp (-(t : ℝ) * (Φ θ - η)))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) :
    0 < creepingProbability P Y death x ↔ 0 < d := by
  classical
  rw [independentKillingDoesNotChangeCreepingPositivityV1 P Y death η hKilled E hEm hE x hx]
  let infLife : Ω → WithTop NNReal := fun _ => ⊤
  let Φ0 : ℝ → ℝ := fun θ => Φ θ - η
  have hUn := killedSubordinatorUnkillV1 P Y death η hKilled
  have hTrip0 : IsKilledLaplaceTriplet 0 d Pi Φ0 := by
    refine ⟨le_refl _,hTriplet.2.1,hTriplet.2.2.1,hTriplet.2.2.2.1,?_⟩
    intro θ hθ
    dsimp [Φ0]
    linarith only [hTriplet.2.2.2.2 θ hθ]
  have hLaw0 : ∀ (t : NNReal) (θ : ℝ), 0 ≤ θ →
        (∫ w, Real.exp (-θ * Y t w) ∂P) = Real.exp (-(t : ℝ) * Φ0 θ) := hLaplaceLaw
  obtain ⟨Yleft,hLeft⟩ := WorkerF.killedLeftLimitVersionExists P Y infLife 0 hUn
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P Y infLife 0 hUn
  have hEq : exponentialCreepingMoment P Y infLife 0 x = creepingProbability P Y infLife x := by
    obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
    obtain ⟨K,hK,kdef,keq⟩ := creepingDiscountKernelV1 P Y infLife 0 hUn T hTm hT E hEm hE
    rw [unkilledCreepingMomentPathKernelV1 P Y infLife hUn T hTm hT E hEm hE 0 x (le_refl _) hx]
    have hk : (∫⁻ f, (if E (f, (T (x, f)).toNNReal) = x ∧ T (x, f) ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(0 : ℝ) * (T (x, f)).toReal)) else 0)
        ∂(P.map (fun w t => Y t w))) = ENNReal.ofReal (creepingProbability P Y infLife x) := by
      rw [← keq x hx]
      apply lintegral_congr
      intro f
      simp only [kdef,hx,true_and,and_comm]
    rw [hk,ENNReal.toReal_ofReal]
    exact ENNReal.toReal_nonneg
  rw [← hEq]
  constructor
  · intro hp
    by_contra! hd
    have hZero : d = 0 := le_antisymm hd hTriplet.2.1
    by_cases hPi : Pi (Ioi 0) = ⊤
    · exact hp.ne' (exercise55CreepingZeroInfiniteActivityV1 P Y Yleft infLife d Pi Φ0 U
        hUn hTrip0 hLaw0 hU hLeft hPi hZero 0 x (le_refl _) hx)
    · exact hp.ne' (exercise55CreepingZeroFiniteActivityV1 P Y Yleft infLife d Pi Φ0 U
        hUn hTrip0 hLaw0 hU hLeft hPi hZero 0 x (le_refl _) hx)
  · intro hd
    obtain ⟨u,_,hu,_,he,_⟩ := exercise55CreepingPositiveDriftV1 P Y Yleft infLife d Pi Φ0 U
      hUn hTrip0 hLaw0 hU hLeft hd 0 (le_refl _)
    rw [he x hx]
    exact mul_pos hd (hu x hx)

