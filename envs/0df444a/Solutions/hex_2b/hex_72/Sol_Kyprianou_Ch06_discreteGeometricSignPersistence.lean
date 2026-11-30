-- Prove2me | solution 1 for Kyprianou.Ch06.discreteGeometricSignPersistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:06:22.482884+00:00
-- url     : https://prove2.me/submissions/d89f3444-526f-44a0-bc28-894cf0366d91

import Theorems.hex_4c.hex_2a.Thm_Kyprianou_Ch06_geometricTimeRandomWalkSignedFactorsWithTies
import Theorems.hex_d4.hex_75.Thm_Kyprianou_Ch06_signedZeroEpochRealProbability
import Theorems.hex_4c.hex_68.Thm_Kyprianou_Ch06_finiteWalkMaximumSelectorEvents
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Strict and weak upward persistence at an independent geometric horizon. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i} =
        ∏ i : Fin k, P {w | S 1 w∈A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w=n}=ENNReal.ofReal (p*(1-p)^n))
    (hInd : ∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w=n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w∈A i)} =
        P {w | Gamma w=n}*P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i}) :
    ((P {w | ∀ j : Nat, 0<j → j≤Gamma w → S j w≤0}).toReal =
      Real.exp (-(∑' n : Nat, (1-p)^(n+1)/(n+1:Real)*(P {w | 0<S (n+1) w}).toReal))) ∧
    ((P {w | ∀ j : Nat, 0<j → j≤Gamma w → S j w<0}).toReal =
      Real.exp (-(∑' n : Nat, (1-p)^(n+1)/(n+1:Real)*(P {w | 0≤S (n+1) w}).toReal))) := by
  let high (w : Omega) := sSup ((fun n : Nat => S n w) '' {n : Nat | n≤Gamma w})
  let G (w : Omega) := sSup {n : Nat | n≤Gamma w ∧ S n w=high w}
  let K (w : Omega) := sInf {n : Nat | n≤Gamma w ∧ S n w=high w}
  obtain ⟨_,_,hG,_,hK,_,_,_,_,_,_,hStrict,_,_,_,_,_,hWeak,_,_,_⟩ :=
    geometricTimeRandomWalkSignedFactorsWithTies P S Gamma p hp hS hGamma hZero hRect hGeo hInd
  have hK0 : {w | K w=0} =ᵐ[P] {w | ∀ j : Nat, 0<j → j≤Gamma w → S j w≤0} := by
    filter_upwards [hZero] with w hw
    apply propext
    have h := (finiteWalkMaximumSelectorEvents (fun n => S n w) 0 (Gamma w)).1
    change K w=0 ↔ ∀ j : Nat, 0<j → j≤Gamma w → S j w≤0
    simpa only [K,high,Nat.zero_add,hw,sub_zero,Nat.not_lt_zero,IsEmpty.forall_iff,forall_const,true_and,false_implies] using h
  have hG0 : {w | G w=0} =ᵐ[P] {w | ∀ j : Nat, 0<j → j≤Gamma w → S j w<0} := by
    filter_upwards [hZero] with w hw
    apply propext
    have h := (finiteWalkMaximumSelectorEvents (fun n => S n w) 0 (Gamma w)).2
    change G w=0 ↔ ∀ j : Nat, 0<j → j≤Gamma w → S j w<0
    simpa [G,high,hw] using h
  have hs := signedZeroEpochRealProbability P K hK S hS (Ioi 0) measurableSet_Ioi (1-p)
    (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]) (fun s hs hs1 => by
      simpa [mem_Ioi] using hStrict s 0 hs hs1)
  have hw := signedZeroEpochRealProbability P G hG S hS (Ici 0) measurableSet_Ici (1-p)
    (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]) (fun s hs hs1 => by
      simpa [mem_Ici] using hWeak s 0 hs hs1)
  rw [measure_congr hK0] at hs
  rw [measure_congr hG0] at hw
  exact ⟨hs,hw⟩
