-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.gridLevyIncrementsAndClockIndependenceV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:21:15.993733+00:00
-- url     : https://prove2.me/submissions/9ebc4039-4385-4b7a-8b4c-60f49440f409

import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A regular positive mesh samples iid Lévy increments, and any measurable
integer-valued function of an independent clock is independent of those increments. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (G : NNReal → Nat) (hG : Measurable G)
    (d : NNReal) (hd : 0 < d)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let S := fun n : Nat => X ((n : NNReal)*d)
    let Gamma := G ∘ e
    (∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i}) ∧
    (∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i}) := by
  dsimp only
  let S := fun n : Nat => X ((n : NNReal)*d)
  constructor
  · intro k A hA
    let times : Fin (k+1) → NNReal := fun i => (i.val : NNReal)*d
    have ht : StrictMono times := by
      intro i j hij
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hd
    have hh := hX.2.2.2.1 k times ht A hA
    change P {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ A i} =
      ∏ i : Fin k, P {w | S (i.val+1) w - S i.val w ∈ A i} at hh
    rw [hh]
    apply Finset.prod_congr rfl
    intro i _
    have hm := hX.2.2.1 ((i.val : NNReal)*d) d
    have htime : ((i.val : NNReal)*d+d) = ((i.val+1 : Nat) : NNReal)*d := by
      push_cast
      ring
    rw [htime] at hm
    have h := congrArg (fun mu : Measure Real => mu (A i)) hm
    rw [Measure.map_apply (show Measurable (fun w => X (((i.val+1 : Nat) : NNReal)*d) w - X ((i.val : NNReal)*d) w) from (hX.1 _).sub (hX.1 _)) (hA i),
      Measure.map_apply (hX.1 _) (hA i)] at h
    simpa only [S,Nat.cast_one,one_mul,Set.preimage] using h
  · intro n k A hA
    let path := fun w t => X t w
    have hi : IndepFun e path P :=
      Bridges.finiteCylindersImplyPathIndependence P X e hX.1 he hind
    let B := {t : NNReal | G t = n}
    let C := {f : NNReal → Real | ∀ i : Fin k,
      f (((i.val+1 : Nat) : NNReal)*d) - f ((i.val : NNReal)*d) ∈ A i}
    have hB : MeasurableSet B := measurableSet_eq_fun hG measurable_const
    have hC : MeasurableSet C := by
      have hEq : C = ⋂ i : Fin k, (fun f : NNReal → Real =>
        f (((i.val+1 : Nat) : NNReal)*d) - f ((i.val : NNReal)*d)) ⁻¹' A i := by
        ext f
        simp [C]
      rw [hEq]
      apply MeasurableSet.iInter
      intro i
      have ha : Measurable (fun f : NNReal → Real => f (((i.val+1 : Nat) : NNReal)*d)) := measurable_pi_apply _
      have hb : Measurable (fun f : NNReal → Real => f ((i.val : NNReal)*d)) := measurable_pi_apply _
      exact (ha.sub hb) (hA i)
    exact hi.measure_inter_preimage_eq_mul B C hB hC
