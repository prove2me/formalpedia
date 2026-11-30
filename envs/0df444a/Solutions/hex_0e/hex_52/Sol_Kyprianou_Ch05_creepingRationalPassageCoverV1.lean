-- Prove2me | solution 1 for Kyprianou.Ch05.creepingRationalPassageCoverV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:29.699479+00:00
-- url     : https://prove2.me/submissions/489b2108-6119-4503-922e-01ccd12bebaf

import Theorems.hex_59.hex_2c.Thm_Kyprianou_Ch05_creepingRationalIntermediateV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_4c.hex_a8.Thm_Kyprianou_Ch05_monotoneMarkedCrossingClockUniqueV1
import Theorems.hex_d4.hex_b6.Thm_Kyprianou_Ch05_killedMarkedEventAtClockV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- On the common monotone left-limit event use the finite strict clock at x and the rational separator. The marked-clock uniqueness theorem identifies passage of the rational barrier at the same time. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w → passageOvershoot Y death x w = 0 →
      0 < passageUndershoot Y Yleft death x w →
      ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) < x ∧
        PassageFinite Y death r w ∧ 0 < passageOvershoot Y death r w ∧
        passageOvershoot Y death r w ∈ ({x - (r : ℝ)} : Set ℝ) ∧
        passageUndershoot Y Yleft death r w ∈ Icc 0 (r : ℝ) := by
  classical
  filter_upwards [hKilled.1.2, hLeft] with w hm hl
  intro hfin ho hu
  let f : NNReal → ℝ := fun s => Y s w
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  let T : ENNReal := sInf ((fun s : NNReal => (s : ENNReal)) ''
    {s : NNReal | 0 < s ∧ x < f s})
  have hk := strictKilledClockFromUnkilledV1 Y death x w T rfl
  have hd : T < (death w : ENNReal) := by
    by_contra h
    rw [if_neg h] at hk
    exact hfin hk
  rw [if_pos hd] at hk
  have ht : passageFiniteTime Y death x w = T.toNNReal :=
    congrArg ENNReal.toNNReal hk
  let t := T.toNNReal
  have hpost : f t = x := by
    unfold passageOvershoot at ho
    rw [ht] at ho
    exact sub_eq_zero.mp ho
  have htpos : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h bot_le
    rw [he,hz] at hpost
    linarith
  have hleft (s : NNReal) (hs : 0 < s) :
      Yleft s w = Function.leftLim f s := by
    letI : (nhdsWithin s (Iio s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
    exact (leftLim_eq_of_tendsto (hl s hs)).symm
  unfold passageUndershoot at hu
  rw [ht, hleft t htpos] at hu
  obtain ⟨r,hr,ha,hrx⟩ := creepingRationalIntermediateV1
    (Function.leftLim f t) x hx (by linarith)
  have hpre0 : 0 ≤ Function.leftLim f t := by
    rw [← hz]
    exact hm.le_leftLim htpos
  have hTr := monotoneMarkedCrossingClockUniqueV1 f hm r t htpos
    (by rw [hpost]; exact hrx) ha.le
  have htd : (t : ENNReal) < (death w : ENNReal) := by
    change (T.toNNReal : ENNReal) < _
    rw [ENNReal.coe_toNNReal (ne_of_lt (hd.trans_le le_top))]
    exact hd
  have hkr := strictKilledClockFromUnkilledV1 Y death r w (t : ENNReal) hTr.symm
  refine ⟨r,hr,hrx,?_⟩
  apply (killedMarkedEventAtClockV1 Y Yleft death r hr w {x - (r : ℝ)}
    (Icc 0 (r : ℝ)) (Subset.rfl) hz (t : ENNReal) hkr hleft).mpr
  change ((0 < t ∧ (r : ℝ) < f t ∧ Function.leftLim f t ∈ Icc 0 (r : ℝ) ∧
    f t - (r : ℝ) ∈ ({x-(r : ℝ)} : Set ℝ) ∧
    (r : ℝ) - Function.leftLim f t ∈ Icc 0 (r : ℝ)) ∧
    (t : ENNReal) < (death w : ENNReal))
  exact ⟨⟨htpos,by rw [hpost]; exact hrx,⟨hpre0,ha.le⟩,
    by rw [hpost]; simp,⟨by linarith,by linarith⟩⟩,htd⟩

