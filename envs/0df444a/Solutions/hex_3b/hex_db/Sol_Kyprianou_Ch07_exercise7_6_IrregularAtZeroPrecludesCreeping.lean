-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_6_IrregularAtZeroPrecludesCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:56:59.678987+00:00
-- url     : https://prove2.me/submissions/d33e711c-c44e-4351-a129-7f74382ffdbf

import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

open ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal

private theorem measurablePositiveGermOfRightContinuousPathsV1 :
    ∃ B : Set (NNReal → ℝ), MeasurableSet B ∧
      ∀ p : NNReal → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        (p ∈ B ↔ ∀ d : NNReal, 0 < d → ∃ t : NNReal, 0 < t ∧ t < d ∧ 0 < p t) := by
  let qs : Set ℚ≥0 := Ioi 0
  let G (d : ℚ≥0) : Set (NNReal → ℝ) :=
    ⋃ q : ℚ≥0, if 0 < q ∧ q < d then {f | 0 < f (q:NNReal)} else ∅
  let B := ⋂ d : qs, G d.1
  have hMeas : MeasurableSet B := by
    apply MeasurableSet.iInter
    intro d
    apply MeasurableSet.iUnion
    intro q
    split_ifs
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · exact MeasurableSet.empty
  refine ⟨B,hMeas,?_⟩
  intro p hp
  constructor
  · intro he d hd
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hdr
    let q : ℚ≥0 := ⟨r,by exact_mod_cast hr.le⟩
    have hq : 0 < q := by exact_mod_cast hr
    have hqd : (q:NNReal) < d := by exact_mod_cast hr'
    have H := (mem_iInter.mp he) (⟨q,hq⟩ : qs)
    obtain ⟨a,ha⟩ := mem_iUnion.mp H
    change p ∈ (if 0<a ∧ a<q then {f : NNReal → ℝ | 0<f (a:NNReal)} else ∅) at ha
    split_ifs at ha with h
    · exact ⟨a,by exact_mod_cast h.1,(by exact_mod_cast h.2 : (a:NNReal) < (q:NNReal)).trans hqd,ha⟩
    · exact False.elim ha
  · intro H
    apply mem_iInter.mpr
    intro d
    have hd : (0:NNReal) < (d.1:NNReal) := by exact_mod_cast d.2
    obtain ⟨t,ht,htd,hpt⟩ := H (d.1:NNReal) hd
    have he := (hp t).tendsto (eventually_gt_nhds hpt)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    have htdr : (t:ℝ) < (d.1:ℝ) := by exact_mod_cast htd
    have hbetween : (t:ℝ) < min ((t:ℝ)+ε) (d.1:ℝ) := lt_min (by linarith) htdr
    obtain ⟨r,htr,hr⟩ := exists_rat_btwn hbetween
    have hr0 : 0 < (r:ℝ) := (NNReal.coe_nonneg _).trans_lt htr
    let a : ℚ≥0 := ⟨r,by exact_mod_cast hr0.le⟩
    have ha0 : 0 < a := by exact_mod_cast hr0
    have had : a < d.1 := by exact_mod_cast (hr.trans_le (min_le_right _ _))
    have hat : t ≤ (a:NNReal) := by exact_mod_cast htr.le
    have hdist : dist (a:NNReal) t < ε := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hat))]
      change (r:ℝ)-(t:ℝ)<ε
      linarith [hr.trans_le (min_le_left _ _)]
    have hpa : 0 < p (a:NNReal) := hsub ⟨hdist,hat⟩
    apply mem_iUnion.mpr
    exact ⟨a,by simp [ha0,had,hpa]⟩

private theorem openUpperIrregularExcludesCreepingAtStrictNaturalStopV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ioi 0))
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (x : ℝ) (hx : 0 < x)
    (hτ : IsStoppingTime F (strictUpcrossing (fun t w => if t = 0 then 0 else X t w)
      (fun _ => ⊤) x)) :
    creepingProbability P X (fun _ => ⊤) x = 0 := by
  classical
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  have hEq := Bridges.genericZeroNormalisation P X hX.2.1
  let τ := strictUpcrossing Y (fun _ => ⊤) x
  let T (w : Ω) := (τ w).untopD 0
  have hTm : Measurable T := (WithTop.measurable_untopD 0).comp (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
  let V (w : Ω) (u : NNReal) := Y (T w+u) w-Y (T w) w
  let Z (w : Ω) (u : NNReal) := Y u w
  have hYm (u : NNReal) : Measurable (Y u) := by
    by_cases hu : u = 0 <;> simp [Y,hu,hX.1 u]
  have hZm : Measurable Z := measurable_pi_lambda _ hYm
  obtain ⟨E,hEm,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hYmrc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2,hEq] with w hc he t
    have hp : (fun u => Y u w) = fun u => X u w := funext he
    rw [hp]
    exact (hc t).1
  have hVm : AEMeasurable V P := by
    let V' (w : Ω) (u : NNReal) := E (Z w,T w+u)-E (Z w,T w)
    have hm : Measurable V' := by
      apply measurable_pi_lambda
      intro u
      exact (hEm.comp (hZm.prodMk (hTm.add measurable_const))).sub
        (hEm.comp (hZm.prodMk hTm))
    refine hm.aemeasurable.congr ?_
    filter_upwards [hYmrc] with w hw
    funext u
    simp [V',V,Z,hEval _ hw]
  let Q := P.restrict {w | τ w ≠ ⊤}
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F Y hY hNatural τ hτ T
    (fun w hw => by
      have hn : τ w ≠ ⊤ := by simpa using hw
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
      dsimp [T]
      rw [← hv]
      rfl) univ
    (fun s => MeasurableSet.univ.inter (hτ.measurableSet_le s))
  simp only [bne_iff_ne, Set.indicator_univ] at hLaw
  change Measure.map (fun w => ((1:ℝ),V w)) Q =
    (Measure.map (fun _ : Ω => (1:ℝ)) Q).prod (Measure.map Z P) at hLaw
  obtain ⟨B,hB,hBg⟩ := measurablePositiveGermOfRightContinuousPathsV1
  have hZzero : P (Z ⁻¹' B) = 0 := by
    apply measure_mono_null_ae _ hirr
    filter_upwards [hYmrc,hEq] with w hw he hBmem
    apply (Kyprianou.Ch06.entranceZeroAndPositivePersistence P X (Ioi 0)).1 w |>.mpr
    intro d hd
    obtain ⟨u,hu,hud,hval⟩ := (hBg (Z w) hw).mp hBmem d hd
    change ∀ t, Y t w = X t w at he
    have hval' : 0 < Y u w := hval
    rw [he u] at hval'
    exact ⟨u,hu,hud,hval'⟩
  have hRect := congrArg (fun M : Measure (ℝ × (NNReal → ℝ)) => M (univ ×ˢ B)) hLaw
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk (hVm.mono_measure Measure.restrict_le_self)) (MeasurableSet.univ.prod hB),
    Measure.prod_prod, Measure.map_apply hZm hB,hZzero,mul_zero] at hRect
  have hQzero : Q (V ⁻¹' B) = 0 := by
    convert hRect using 1
    congr 1
    ext w
    simp
  have hMeas : NullMeasurableSet (V ⁻¹' B) Q :=
    (hVm.mono_measure Measure.restrict_le_self).nullMeasurable hB
  have hFin : MeasurableSet {w | τ w ≠ ⊤} :=
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton ⊤).compl
  have hOut : ∀ᵐ w ∂P, τ w ≠ ⊤ → V w ∉ B := by
    have hz : ∀ᵐ w ∂Q, V w ∉ B := by
      apply ae_iff.mpr
      simpa only [not_not] using (show Q {w | V w ∈ B} = 0 from hQzero)
    exact (ae_restrict_iff' hFin).mp hz
  suffices h : P {w | PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0} = 0 by simp [creepingProbability,h]
  have hnull : ∀ᵐ w ∂P, ¬ (PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0) := by
    filter_upwards [hOut,hEq,hYmrc] with w hout he hR
    rintro ⟨hf,hz⟩
    change ∀ t, Y t w = X t w at he
    have hSame : strictUpcrossing X (fun _ => ⊤) x w = τ w := by
      simp only [τ,strictUpcrossing,he]
    change strictUpcrossing X (fun _ => ⊤) x w ≠ ⊤ at hf
    rw [hSame] at hf
    have hval : Y (T w) w = x := by
      change X ((strictUpcrossing X (fun _ => ⊤) x w).untopD 0) w - x = 0 at hz
      rw [hSame, sub_eq_zero] at hz
      rw [he]
      exact hz
    apply hout hf
    have hVrc (r : NNReal) : ContinuousWithinAt (V w) (Ici r) r := by
      let shift (u : NNReal) := T w+u
      have hShift : ContinuousWithinAt shift (Ici r) r :=
        (continuous_const.add continuous_id).continuousWithinAt
      have hMaps : MapsTo shift (Ici r) (Ici (shift r)) :=
        fun u hu => by simpa only [shift,mem_Ici,add_comm] using add_le_add_left hu (T w)
      have hc : ContinuousWithinAt (fun u : NNReal => Y (shift u) w) (Ici r) r :=
        (hR (shift r)).comp hShift hMaps
      exact hc.sub continuousWithinAt_const
    apply (hBg (V w) hVrc).mpr
    intro d hd
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    have ht' : T w = t := by
      change (τ w).untopD 0 = t
      rw [← ht,WithTop.untopD_coe]
    let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
      {r | 0 < r ∧ (r : WithTop NNReal) < ⊤ ∧ x < Y r w}
    have htC : sInf C = (t : WithTop NNReal) := ht.symm
    have hh : sInf C < ((t+d : NNReal) : WithTop NNReal) := by
      rw [htC]
      exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ hd)
    obtain ⟨_,⟨u,⟨hu0,huTop,huX⟩,rfl⟩,hu⟩ := sInf_lt_iff.mp hh
    have hut : t ≤ u := by
      apply WithTop.coe_le_coe.mp
      rw [← htC]
      exact sInf_le ⟨u,⟨hu0,huTop,huX⟩,rfl⟩
    have hut' : t < u := by
      refine lt_of_le_of_ne hut ?_
      intro heq
      rw [← heq,← ht',hval] at huX
      exact (lt_irrefl _ huX)
    refine ⟨u-t,tsub_pos_of_lt hut', (tsub_lt_iff_left hut).2 (WithTop.coe_lt_coe.mp hu),?_⟩
    rw [show V w (u-t) = Y (t + (u-t)) w - Y (T w) w by simp only [V,ht']]
    rw [add_comm t,tsub_add_cancel_of_le hut,hval]
    exact sub_pos.mpr huX
  simpa only [not_not] using ae_iff.mp hnull

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    let upCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1
    let downCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P (fun t omega => -X t omega)
          (fun _ => (⊤ : WithTop NNReal)) 1
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    (Kyprianou.Ch06.IsIrregularFor P X 0 (Set.Ioi 0) →
       ¬ upCreeps) := by
  dsimp only
  intro hIrr
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let Ωc := NullMeasurableSpace Omega P
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess P.completion Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hIc : IsIrregularFor P.completion Xc 0 (Ioi 0) := hIrr
  let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
  have hY : IsLevyProcess Y P.completion := Bridges.realLevySourceToPublished P.completion Xc hXc
  have hYm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hXc.1 t]
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P.completion Y hYm
  let e (w : Ωc) := (Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w).untopD 0
  let H (w : Ωc) := (Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w).untopD 0
  have hE (w : Ωc) (hw : Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w ≠ ⊤) :
      Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w = (e w : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [e,← ht,WithTop.untopD_coe]
  have hH (w : Ωc) (hw : Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w ≠ ⊤) :
      Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w = (H w : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [H,← ht,WithTop.untopD_coe]
  have hStop := Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime P.completion F Y hY hF
    (Ioi (1:ℝ)) (Or.inl isOpen_Ioi) e H
    (fun w hw => hE w (by simpa using hw)) (fun w hw => hH w (by simpa using hw))
  have ht : Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) = strictUpcrossing Y (fun _ => ⊤) 1 := by
    funext w
    simp only [Kyprianou.Ch03.firstHittingTime,strictUpcrossing,WithTop.coe_lt_top,true_and,mem_Ioi]
  rw [ht] at hStop
  have hz : creepingProbability P.completion Xc (fun _ => ⊤) 1 = 0 :=
    openUpperIrregularExcludesCreepingAtStrictNaturalStopV1 P.completion Xc hXc hIc F hF 1 zero_lt_one hStop
  exact fun hp => (lt_irrefl _ (hz ▸ (show 0 < creepingProbability P.completion Xc (fun _ => ⊤) 1 from hp)))
