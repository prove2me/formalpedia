-- Prove2me | solution 1 for zeroCreepingProbabilityGivesStrictFiniteOvershootAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:28:15.612003+00:00
-- url     : https://prove2.me/submissions/49d1894a-40e1-4e25-b632-035f3408009b

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private lemma strictFiniteUnkilledPassageHasBarrierValueV1 (f : NNReal → ℝ) (b : ℝ)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (hT : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | 0 < t ∧ b < f t}) ≠ ⊤) :
    b ≤ f ((sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ b < f t})).untopD 0) := by
  let S : Set (WithTop NNReal) :=
    (fun u : NNReal => (u : WithTop NNReal)) '' {u : NNReal | 0 < u ∧ b < f u}
  let T := sInf S
  change T ≠ ⊤ at hT
  change b ≤ f (T.untopD 0)
  let t := T.untopD 0
  have htt : (t : WithTop NNReal) = T := by
    cases h : T
    · exact (hT h).elim
    · change ((T.untopD 0 : NNReal) : WithTop NNReal) = _
      rw [h, WithTop.untopD, WithTop.recTopCoe_coe]; rfl
  by_contra! hbad
  have hev : ∀ᶠ u in 𝓝[Ici t] t, f u < b :=
    (hr t).eventually (gt_mem_nhds hbad)
  obtain ⟨e,he,hev''⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let a : NNReal := t + ⟨e/2,by positivity⟩
  have hta : t < a := by
    change (t:ℝ) < (t:ℝ)+e/2
    linarith
  have hlt : T < (a : WithTop NNReal) := htt ▸ WithTop.coe_lt_coe.mpr hta
  have hw : ∃ u ∈ S, u < (a : WithTop NNReal) := by
    by_contra! hno
    exact (not_le_of_gt hlt) (le_sInf hno)
  obtain ⟨u',⟨u,hu,rfl⟩,hau⟩ := hw
  have htu : t ≤ u := by
    apply WithTop.coe_le_coe.mp
    rw [htt]
    exact sInf_le (Set.mem_image_of_mem _ hu)
  have huA : u < a := WithTop.coe_lt_coe.mp hau
  have hball : u ∈ Metric.ball t e := by
    change dist (u:ℝ) (t:ℝ) < e
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htu))]
    have he' : (u:ℝ) < (t:ℝ)+e/2 := by exact_mod_cast huA
    linarith
  exact (not_lt_of_ge (hev'' ⟨hball,htu⟩).le) hu.2

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (x : ℝ) (hX : IsRealLevyProcess P X)
    (hC : creepingProbability P X (fun _ => ⊤) x = 0) :
    ∀ᵐ w ∂P, let death : Ω → WithTop NNReal := fun _ => ⊤
      PassageFinite X death x w →
        0 < X (passageFiniteTime X death x w) w-x := by
  let death : Ω → WithTop NNReal := fun _ => ⊤
  let E : Set Ω := {w | PassageFinite X death x w ∧ passageOvershoot X death x w = 0}
  change (P E).toReal = 0 at hC
  have hz : P E = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E),hC,ENNReal.ofReal_zero]
  have ha : ∀ᵐ w ∂P, w ∉ E := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using hz
  filter_upwards [hX.2.2.2.2,ha] with w hw hne
  change PassageFinite X death x w → 0 < X (passageFiniteTime X death x w) w-x
  intro hFin
  have ht : sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ x < X t w}) ≠ ⊤ := by
    simpa only [PassageFinite,strictUpcrossing,death,WithTop.coe_lt_top,true_and] using hFin
  have hVal := strictFiniteUnkilledPassageHasBarrierValueV1
    (fun t => X t w) x (fun t => (hw t).1) ht
  have hVal' : x ≤ X (passageFiniteTime X death x w) w := by
    simpa only [passageFiniteTime,strictUpcrossing,death,WithTop.coe_lt_top,true_and] using hVal
  apply lt_of_le_of_ne (sub_nonneg.mpr hVal')
  intro hOpp
  exact hne ⟨hFin,hOpp.symm⟩
