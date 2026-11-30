-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialAndGeometricKillingOfCompoundPoissonAgreeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:58:39.711362+00:00
-- url     : https://prove2.me/submissions/5754dda6-ef3d-45eb-a24b-fb9cbd05abcc

import Theorems.hex_8a.hex_66.Thm_Kyprianou_Ch06_finiteCemeteryCylinderExtensionGeneral
import Theorems.hex_95.hex_16.Thm_Kyprianou_Ch06_orderedPoissonSurvivingCountPrefixMass
import Theorems.hex_44.hex_74.Thm_Kyprianou_Ch06_survivingMarkedCountPrefixLaw
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.Data.Finset.Sort
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem solution (rho lambda : Real) (hRho : 0 < rho ∧ rho ≤ 1) (hLambda : 0 < lambda)
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Nslow Nfast : NNReal → Omega → Nat) (Yslow Yfast : Nat → Omega → NNReal)
    (killTime : Omega → WithTop NNReal) (geometricCount : Omega → WithTop Nat)
    (hKillMeas : Measurable killTime) (hGeomMeas : Measurable geometricCount)
    (hSlowMeas : ∀ t, Measurable (Nslow t)) (hFastMeas : ∀ t, Measurable (Nfast t))
    (hSlowMarkMeas : ∀ n, Measurable (Yslow n))
    (hFastMarkMeas : ∀ n, Measurable (Yfast n))
    (hCountPaths : ∀ᵐ omega ∂P,
      Nslow 0 omega = 0 ∧ Nfast 0 omega = 0 ∧
      Monotone (fun t => Nslow t omega) ∧
      Monotone (fun t => Nfast t omega) ∧
      (∀ t, ContinuousWithinAt (fun s => Nslow s omega) (Set.Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => Nfast s omega) (Set.Ici t) t))
    (hSlow : ∀ t : NNReal, ∀ n : Nat,
      P {omega | Nslow t omega = n} =
        ProbabilityTheory.poissonMeasure
          (ENNReal.ofReal (lambda * rho * (t : Real))).toNNReal {n})
    (hFast : ∀ t : NNReal, ∀ n : Nat,
      P {omega | Nfast t omega = n} =
        ProbabilityTheory.poissonMeasure
          (ENNReal.ofReal (lambda * (t : Real))).toNNReal {n})
    (hKill : ∀ t : NNReal,
      P {omega | (t : WithTop NNReal) < killTime omega} =
        ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * (t : Real))))
    (hGeom : ∀ n : Nat,
      P {omega | geometricCount omega = (n : WithTop Nat)} =
        ENNReal.ofReal ((1-rho) * rho ^ n))
    (hGeomInfinity :
      P {omega | geometricCount omega = ⊤} =
        if rho = 1 then 1 else 0)
    (hMarkLaw : ∀ k : Nat, ∀ A : Fin k → Set NNReal,
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k, Yslow i omega ∈ A i} =
        P {omega | ∀ i : Fin k, Yfast i omega ∈ A i})
    (hSlowCountIncrements : ∀ (k : Nat)
      (times : Fin (k + 1) → NNReal) (counts : Fin k → Nat),
      StrictMono times →
      P {omega | ∀ i : Fin k,
        Nslow (times i.succ) omega -
          Nslow (times i.castSucc) omega = counts i} =
        ∏ i : Fin k,
          ProbabilityTheory.poissonMeasure
            (ENNReal.ofReal (lambda * rho *
              (((times i.succ - times i.castSucc) : NNReal) : Real))).toNNReal
              {counts i})
    (hFastCountIncrements : ∀ (k : Nat)
      (times : Fin (k + 1) → NNReal) (counts : Fin k → Nat),
      StrictMono times →
      P {omega | ∀ i : Fin k,
        Nfast (times i.succ) omega -
          Nfast (times i.castSucc) omega = counts i} =
        ∏ i : Fin k,
          ProbabilityTheory.poissonMeasure
            (ENNReal.ofReal (lambda *
              (((times i.succ - times i.castSucc) : NNReal) : Real))).toNNReal
              {counts i})
    (hSlowIndependence : ∀ (m k : Nat)
      (times : Fin m → NNReal) (counts : Fin m → Nat)
      (u : NNReal) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {omega | (∀ j : Fin m,
          Nslow (times j) omega = counts j) ∧
        (u : WithTop NNReal) < killTime omega ∧
        (∀ i : Fin k, Yslow i omega ∈ A i)} =
        P {omega | ∀ j : Fin m,
          Nslow (times j) omega = counts j} *
        P {omega | (u : WithTop NNReal) < killTime omega} *
        P {omega | ∀ i : Fin k, Yslow i omega ∈ A i})
    (hFastIndependence : ∀ (m k : Nat)
      (times : Fin m → NNReal) (counts : Fin m → Nat)
      (z : WithTop Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {omega | (∀ j : Fin m,
          Nfast (times j) omega = counts j) ∧
        geometricCount omega = z ∧
        (∀ i : Fin k, Yfast i omega ∈ A i)} =
        P {omega | ∀ j : Fin m,
          Nfast (times j) omega = counts j} *
        P {omega | geometricCount omega = z} *
        P {omega | ∀ i : Fin k, Yfast i omega ∈ A i}) :
    ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set (Option NNReal)), (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin m,
        (if (times i : WithTop NNReal) < killTime omega then
          some (∑ j ∈ Finset.range (Nslow (times i) omega),
            Yslow j omega) else none) ∈ A i} =
      P {omega | ∀ i : Fin m,
        (if (Nfast (times i) omega : WithTop Nat) ≤ geometricCount omega then
          some (∑ j ∈ Finset.range (Nfast (times i) omega),
            Yfast j omega) else none) ∈ A i} := by
  classical
  intro m times A hA
  let L : Fin m → Omega → Option NNReal := fun i w =>
    if (times i : WithTop NNReal) < killTime w then
      some (∑ j ∈ Finset.range (Nslow (times i) w), Yslow j w) else none
  let R : Fin m → Omega → Option NNReal := fun i w =>
    if (Nfast (times i) w : WithTop Nat) ≤ geometricCount w then
      some (∑ j ∈ Finset.range (Nfast (times i) w), Yfast j w) else none
  have someMeas : Measurable (Option.some : NNReal → Option NNReal) := by
    unfold Kyprianou.Ch06.instMeasurableSpaceOption_definitions
    exact measurable_comap_iff.mpr measurable_inr
  have sumMeas (N : Omega → Nat) (Y : Nat → Omega → NNReal)
      (hN : Measurable N) (hY : ∀ n, Measurable (Y n)) :
      Measurable (fun w => ∑ j ∈ Finset.range (N w), Y j w) := by
    exact (measurable_from_prod_countable_right
      (f := fun z : Nat × Omega => ∑ j ∈ Finset.range z.1, Y j z.2)
      (fun n => by change Measurable (fun w => ∑ j ∈ Finset.range n, Y j w); exact Finset.measurable_sum _ fun j _ => hY j)).comp
      (hN.prodMk measurable_id)
  have hL (i : Fin m) : Measurable (L i) := by
    apply Measurable.ite (measurableSet_lt measurable_const hKillMeas)
    · exact someMeas.comp (sumMeas _ _ (hSlowMeas _) hSlowMarkMeas)
    · exact measurable_const
  have hR (i : Fin m) : Measurable (R i) := by
    apply Measurable.ite (measurableSet_le
      ((measurable_of_countable (fun n : Nat => (n : WithTop Nat))).comp (hFastMeas _))
      hGeomMeas)
    · exact someMeas.comp (sumMeas _ _ (hFastMeas _) hFastMarkMeas)
    · exact measurable_const
  change P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i}
  apply finiteCemeteryCylinderExtensionGeneral P none m L R hL hR _ A hA
  intro U hU hUform
  by_cases hall : ∀ i, U i = Set.univ
  · simp [hall]
  let I := {i : Fin m // U i ≠ Set.univ}
  have hI : Nonempty I := by
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact ⟨⟨i, hi⟩⟩
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let u (i : Fin (Fintype.card I)) : NNReal := times (eI i).val
  let B (i : Fin (Fintype.card I)) : Set NNReal := Option.some ⁻¹' U (eI i).val
  have hB (i : Fin (Fintype.card I)) : MeasurableSet (B i) := someMeas (hU _)
  let s : Finset NNReal := insert 0 (Finset.univ.image u)
  have hsz : 0 < s.card := Finset.card_pos.mpr ⟨0, by simp [s]⟩
  let k := s.card - 1
  have hc : s.card = k+1 := by dsimp [k]; omega
  let t : Fin (k+1) → NNReal := s.orderEmbOfFin hc
  have ht : StrictMono t := (s.orderEmbOfFin hc).strictMono
  have hrange : Set.range t = (s : Set NNReal) := Finset.range_orderEmbOfFin s hc
  have htz : t 0 = 0 := by
    have hmem : (0 : NNReal) ∈ Set.range t := by rw [hrange]; simp [s]
    obtain ⟨i, hi⟩ := hmem
    exact le_antisymm (hi ▸ ht.monotone (Fin.zero_le i)) (by positivity)
  have hj (i : Fin (Fintype.card I)) : ∃ j, t j = u i := by
    have hm : u i ∈ Set.range t := by rw [hrange]; simp [s]
    exact hm
  choose j hj using hj
  have hlast (i : Fin (Fintype.card I)) : u i ≤ t (Fin.last k) :=
    hj i ▸ ht.monotone (Fin.le_last (j i))
  have hlastEq : ∃ i, u i = t (Fin.last k) := by
    have hm : t (Fin.last k) ∈ s := Finset.orderEmbOfFin_mem s hc _
    rcases Finset.mem_insert.mp hm with hzero | hmem
    · let i := eI.symm (Classical.choice hI)
      exact ⟨i, le_antisymm (hlast i) (hzero ▸ (by positivity : 0 ≤ u i))⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact ⟨i, hi⟩
  obtain ⟨imax, himax⟩ := hlastEq
  have hmass (a : Fin (k+1) → Nat) :
      P {w | ∀ i, Nslow (t i) w = a i} * P {w | (t (Fin.last k) : WithTop NNReal) < killTime w} =
      P {w | ∀ i, Nfast (t i) w = a i} * P {w | (a (Fin.last k) : WithTop Nat) ≤ geometricCount w} := by
    rw [hKill, geometricCountSurvivalWithInfinity P geometricCount hGeomMeas rho hRho hGeom]
    exact orderedPoissonSurvivingCountPrefixMass P rho lambda hRho hLambda Nslow Nfast
      (hCountPaths.mono fun w hw => ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1⟩)
      hSlowCountIncrements hFastCountIncrements k t ht htz a
  have heq := survivingMarkedCountPrefixLaw P k t ht.monotone Nslow Nfast Yslow Yfast
    killTime geometricCount hKillMeas hGeomMeas hSlowMeas hFastMeas hSlowMarkMeas
    hFastMarkMeas (hCountPaths.mono fun w hw => ⟨hw.2.2.1,hw.2.2.2.1⟩)
    hmass hMarkLaw (fun a n C hC => hSlowIndependence (k+1) n t a (t (Fin.last k)) C hC)
    (fun a z n C hC => hFastIndependence (k+1) n t a z C hC)
    (Fintype.card I) j B hB
  have hactive (F : Fin m → Omega → Option NNReal) (w : Omega) :
      (∀ i, F i w ∈ U i) ↔ ∀ i : Fin (Fintype.card I), F (eI i).val w ∈ U (eI i).val := by
    constructor
    · intro h i; exact h _
    · intro h i
      by_cases hi : U i = Set.univ
      · simp [hi]
      · simpa using h (eI.symm ⟨i,hi⟩)
  have hn (i : Fin (Fintype.card I)) : none ∉ U (eI i).val :=
    (hUform _).resolve_left (eI i).property
  have hleft : P {w | ∀ i, L i w ∈ U i} =
      P {w | (t (Fin.last k) : WithTop NNReal) < killTime w ∧
        ∀ i : Fin (Fintype.card I), (∑ l ∈ Finset.range (Nslow (t (j i)) w), Yslow l w) ∈ B i} := by
    congr 1
    ext w
    change (∀ i, L i w ∈ U i) ↔ _
    rw [hactive]
    constructor
    · intro hw
      have alive (i : Fin (Fintype.card I)) : (u i : WithTop NNReal) < killTime w := by
        by_contra hno
        have hh := hw i
        change (if (u i : WithTop NNReal) < killTime w then _ else none) ∈ _ at hh
        rw [if_neg hno] at hh
        exact hn i hh
      refine ⟨himax ▸ alive imax, fun i => ?_⟩
      rw [hj i]
      have hh := hw i
      change (if (u i : WithTop NNReal) < killTime w then _ else none) ∈ _ at hh
      rw [if_pos (alive i)] at hh
      exact hh
    · rintro ⟨hk,hm⟩ i
      have hi : (u i : WithTop NNReal) < killTime w :=
        lt_of_le_of_lt (by exact_mod_cast hlast i) hk
      have hmi := hm i
      rw [hj i] at hmi
      change (if (u i : WithTop NNReal) < killTime w then _ else none) ∈ _
      rw [if_pos hi]
      exact hmi
  have hright : P {w | ∀ i, R i w ∈ U i} =
      P {w | (Nfast (t (Fin.last k)) w : WithTop Nat) ≤ geometricCount w ∧
        ∀ i : Fin (Fintype.card I), (∑ l ∈ Finset.range (Nfast (t (j i)) w), Yfast l w) ∈ B i} := by
    apply measure_congr
    filter_upwards [hCountPaths] with w hw
    apply propext
    change (∀ i, R i w ∈ U i) ↔ _
    rw [hactive]
    constructor
    · intro hh
      have alive (i : Fin (Fintype.card I)) : (Nfast (u i) w : WithTop Nat) ≤ geometricCount w := by
        by_contra hno
        have htest := hh i
        change (if (Nfast (u i) w : WithTop Nat) ≤ geometricCount w then _ else none) ∈ _ at htest
        rw [if_neg hno] at htest
        exact hn i htest
      refine ⟨himax ▸ alive imax, fun i => ?_⟩
      rw [hj i]
      have htest := hh i
      change (if (Nfast (u i) w : WithTop Nat) ≤ geometricCount w then _ else none) ∈ _ at htest
      rw [if_pos (alive i)] at htest
      exact htest
    · rintro ⟨hk,hm⟩ i
      have hi : (Nfast (u i) w : WithTop Nat) ≤ geometricCount w :=
        le_trans (by exact_mod_cast hw.2.2.2.1 (hlast i)) hk
      have hmi := hm i
      rw [hj i] at hmi
      change (if (Nfast (u i) w : WithTop Nat) ≤ geometricCount w then _ else none) ∈ _
      rw [if_pos hi]
      exact hmi
  exact hleft.trans (heq.trans hright.symm)
