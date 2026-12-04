-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markedClockPriorTailCondIndepV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:56:49.830497+00:00
-- url     : https://prove2.me/submissions/0fc3829e-39e1-4b76-b39d-90b9c0e21cfd

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_88.hex_6e.Thm_Kyprianou_Ch06_WorkerC_markedInverseContactAndResidual
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
import Theorems.hex_e5.hex_9b.Thm_configurationAgreementBeforeStrictCrossingV9
import Theorems.hex_c3.hex_b8.Thm_excursionStateTranslationAtMarkedCrossingV8
import Theorems.hex_75.hex_35.Thm_freshMarkIndependentOfAllOtherMarksAndPathV8
import Theorems.hex_58.hex_26.Thm_jointEncodedRestartLawOfMarkedClockV8
import Theorems.hex_5f.hex_24.Thm_jointEncodedRestartLawUnderPrefixSelectionV9
import Theorems.hex_65.hex_67.Thm_markedChronologicalContactShiftedPathLawGivenStoppedEventV8
import Theorems.hex_d5.hex_a1.Thm_markedChronologicalContactShiftedPathLawV8
import Theorems.hex_06.hex_52.Thm_markedClockCanonicalTriple
import Theorems.hex_83.hex_8d.Thm_markedClockRestartGeometry
import Theorems.hex_8e.hex_99.Thm_markedCrossingResidualFactorsFromRestartDataV8
import Theorems.hex_ba.hex_19.Thm_markedRawContactAndRestartDecoderV8
import Theorems.hex_a4.hex_1e.Thm_originalMarkedClockEncodedProductLawV8
import Theorems.hex_b7.hex_d7.Thm_stoppedPathAndTimeHistoryObservableV9
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem markedRawPathHistoryAndRestartLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Ω ℝ (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (H : (NNReal → ℝ) → Nat → WithTop NNReal)
    (G : Nat → (NNReal → ℝ) → (NNReal → ℝ))
    (hHm : Measurable H) (hGm : ∀ n, Measurable (G n))
    (hH : ∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard}))
    (hG : ∀ᵐ w ∂P, ∀ n t, G n (fun t => X t w) t =
      X ((H (fun t => X t w) n).untopD 0+t) w-X ((H (fun t => X t w) n).untopD 0) w) :
    let path (w : Ω) := fun t => X t w
    let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
    ∃ hist : Nat → (NNReal → ℝ) → (NNReal × (NNReal → ℝ)),
      (∀ n, Measurable (hist n)) ∧
      (∀ᵐ w ∂P, ∀ n, hist n (path w) =
        ((H (path w) n).untopD 0, fun u => X (min u ((H (path w) n).untopD 0)) w)) ∧
      ∀ (n : Nat) (A : Set (NNReal × (NNReal → ℝ))), MeasurableSet A →
        Measure.map (G n ∘ path) (P.restrict (path ⁻¹' ((hist n) ⁻¹' A ∩ live n))) =
        P (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) • Measure.map path P := by
  dsimp only
  let path (w : Ω) := fun t => X t w
  let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
  let T (n : Nat) (w : Ω) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})
  have hp : Measurable path := measurable_pi_lambda _ hX.1
  have hstop : ∀ n, IsStopTime F (T n) :=
    (Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration P F X L hX hLocal hComplete hMarked).1
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let time (n : Nat) (x : NNReal → ℝ) := (H x n).untopD 0
  have htime (n : Nat) : Measurable (time n) :=
    (WithTop.measurable_untopD 0).comp ((measurable_pi_apply n).comp hHm)
  let hist (n : Nat) (x : NNReal → ℝ) := (time n x,fun u => E (x,min u (time n x)))
  have hhist (n : Nat) : Measurable (hist n) := by
    apply (htime n).prodMk
    apply measurable_pi_lambda
    intro u
    exact hE.comp (measurable_id.prodMk (measurable_const.min (htime n)))
  have hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2] with w hw
    exact fun t => (hw t).1
  have hEq : ∀ᵐ w ∂P, ∀ n, hist n (path w) =
      (time n (path w),fun u => X (min u (time n (path w))) w) := by
    filter_upwards [hRight] with w hw
    intro n
    refine Prod.ext rfl ?_
    funext u
    exact hEval (path w) hw _
  refine ⟨hist,hhist,hEq,?_⟩
  intro n A hA
  let stopped (w : Ω) := ((T n w).untopD 0,fun u => X (min u ((T n w).untopD 0)) w)
  let B := stopped ⁻¹' A
  have hB : @MeasurableSet Ω (InformationAtStop F (T n)) B :=
    stoppedPathAndTimeHistoryObservableV9 P F X (T n) hLocal.1 hComplete hAdapted (hstop n) hRight hA
  have hLive : MeasurableSet (live n) :=
    (measurableSet_eq_fun ((measurable_pi_apply n).comp hHm) measurable_const).compl
  have hBA : MeasurableSet (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) := hp ((hhist n hA).inter hLive)
  ext C hC
  rw [Measure.map_apply ((hGm n).comp hp) hC,Measure.restrict_apply (((hGm n).comp hp) hC),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hp hC]
  have hLft : P ((G n ∘ path) ⁻¹' C ∩ path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) =
      P {w | T n w ≠ ⊤ ∧ w ∈ B ∧
        (fun u => X ((T n w).untopD 0+u) w-X ((T n w).untopD 0) w) ∈ C} := by
    apply measure_congr
    filter_upwards [hEq,hH,hG] with w he hh hg
    have hh' : H (path w) n = T n w := hh n
    have hg' : G n (path w) = (fun u => X ((T n w).untopD 0+u) w-X ((T n w).untopD 0) w) := by
      funext u
      rw [hg n u,hh']
    have he' : hist n (path w) = stopped w := by
      rw [he n]
      simp only [time,hh',stopped]
    apply propext
    change (G n (path w) ∈ C ∧ hist n (path w) ∈ A ∧ H (path w) n ≠ ⊤) ↔
      (T n w ≠ ⊤ ∧ stopped w ∈ A ∧ _)
    rw [hg',he',hh']
    tauto
  have hRgt : P (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) = P {w | T n w ≠ ⊤ ∧ w ∈ B} := by
    apply measure_congr
    filter_upwards [hEq,hH] with w he hh
    have hh' : H (path w) n = T n w := hh n
    have he' : hist n (path w) = stopped w := by
      rw [he n]
      simp only [time,hh',stopped]
    apply propext
    change (hist n (path w) ∈ A ∧ H (path w) n ≠ ⊤) ↔ (T n w ≠ ⊤ ∧ stopped w ∈ A)
    rw [he',hh']
    exact and_comm
  rw [hLft,hRgt]
  exact markedChronologicalContactShiftedPathLawGivenStoppedEventV8 P F X L hX hLocal
    hComplete hMarked n B hB C hC
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem fallingExtensionPreservesEarlierMaximumContactsV9
    (x : NNReal → ℝ) (T : NNReal)
    (hrc : ∀ q, ContinuousWithinAt x (Ici q) q)
    (hBd : ∀ q, BddAbove (x '' Icc 0 q))
    (hFin : ∀ q, {u | 0 < u ∧ u ≤ q ∧ x u = sSup (x '' Icc 0 u)}.Finite) :
    let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
    let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
    (∀ q, ContinuousWithinAt y (Ici q) q) ∧
    (∀ q, BddAbove (y '' Icc 0 q)) ∧
    (∀ q, S y q = S x (min q T)) ∧
    (∀ q, (S y q).Finite) ∧
    (∀ q, ∀ᶠ u in nhdsWithin q (Ici q), (S y u).ncard = (S y q).ncard) := by
  dsimp only
  let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
  let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
  have hh (q : NNReal) (hq : q ≤ T) : y q = x q := by
    simp [y,min_eq_left hq,tsub_eq_zero_of_le hq]
  have hyBd (q : NNReal) : BddAbove (y '' Icc 0 q) := by
    obtain ⟨b,hb⟩ := hBd q
    refine ⟨b, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    apply le_trans (sub_le_self _ (NNReal.coe_nonneg _))
    exact hb ⟨min u T,⟨zero_le,(min_le_left _ _).trans hu.2⟩,rfl⟩
  have hset (q : NNReal) : S y q = S x (min q T) := by
    ext u
    change (0 < u ∧ u ≤ q ∧ y u = sSup (y '' Icc 0 u)) ↔
      (0 < u ∧ u ≤ min q T ∧ x u = sSup (x '' Icc 0 u))
    by_cases hu : u ≤ T
    · have hsup : y '' Icc 0 u = x '' Icc 0 u := by
        ext r
        constructor <;> rintro ⟨v,hv,rfl⟩
        · exact ⟨v,hv,(hh v (hv.2.trans hu)).symm⟩
        · exact ⟨v,hv,hh v (hv.2.trans hu)⟩
      rw [hh u hu,hsup]
      simp only [le_min_iff,hu,and_true]
    · have hTu := lt_of_not_ge hu
      have he : y u < y T := by
        have hp : (0 : ℝ) < ((u-T : NNReal) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hTu)
        rw [hh T le_rfl,show y u = x T - ((u-T : NNReal) : ℝ) from by simp only [y,min_eq_right hTu.le]]
        exact sub_lt_self _ hp
      have hle : y T ≤ sSup (y '' Icc 0 u) := le_csSup (hyBd u) ⟨T,⟨zero_le,hTu.le⟩,rfl⟩
      simp only [(he.trans_le hle).ne,and_false,le_min_iff,hu,false_and,iff_self]
  have hyFin (q : NNReal) : (S y q).Finite := hset q ▸ hFin (min q T)
  refine ⟨?_,hyBd,hset,hyFin,?_⟩
  · intro q
    have hcont : ContinuousWithinAt (fun v : NNReal => min v T) (Ici q) q :=
      (continuous_id.min continuous_const).continuousWithinAt
    have ht : Tendsto (fun v : NNReal => min v T) (nhdsWithin q (Ici q))
        (nhdsWithin (min q T) (Ici (min q T))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ici q)] with v hv
      change q ≤ v at hv
      exact min_le_min hv le_rfl
    have hcx : ContinuousWithinAt (fun v => x (min v T)) (Ici q) q :=
      (hrc (min q T)).tendsto.comp ht
    have hct : Continuous (fun v : NNReal => ((v-T : NNReal) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_id.sub continuous_const)
    exact hcx.sub hct.continuousWithinAt
  · let C : Set NNReal := {u | y u = sSup (y '' Icc 0 u)}
    have he (q : NNReal) : S y q = C ∩ Ioc 0 q := by
      ext u
      simp [S,C,and_assoc,and_comm,and_left_comm]
    have hLoc := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C
      (fun q => he q ▸ hyFin q) (fun _ => 0)).2.2.2.2
    intro q
    filter_upwards [hLoc q] with u hu
    change (S y u).ncard = (S y q).ncard
    rw [he,he]
    exact hu.1
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem markedCappedPrefixClockMeasurableDecoderV9
    (Q : Measure ((Nat → NNReal) × (NNReal × (NNReal → ℝ)))) [IsFiniteMeasure Q]
    (c : NNReal) :
    ∃ K : (Nat → NNReal) × (NNReal × (NNReal → ℝ)) → NNReal → NNReal, Measurable K ∧
      ∀ᵐ z ∂Q, ∀ (x : NNReal → ℝ),
        (∀ u, z.2.2 u = x (min u z.2.1)) →
        (∀ u, ContinuousWithinAt x (Ici u) u) →
        (∀ u, BddAbove (x '' Icc 0 u)) →
        (∀ u, {v | 0 < v ∧ v ≤ u ∧ x v = sSup (x '' Icc 0 v)}.Finite) →
        ∀ u, K z u =
          if u < z.2.1 then ∑ j ∈ Finset.range
            ({v | 0 < v ∧ v ≤ u ∧ x v = sSup (x '' Icc 0 v)}.ncard+1), z.1 j
          else c+(u-z.2.1) := by
  let Z := (Nat → NNReal) × (NNReal × (NNReal → ℝ))
  let code (z : Z) (i : Sum NNReal Nat) : ℝ :=
    Sum.elim (fun u => z.2.2 u - ((u-z.2.1 : NNReal) : ℝ)) (fun j => z.1 (1+j)) i
  have hc : Measurable code := by
    apply measurable_pi_lambda
    rintro (u|j)
    · exact ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)).sub
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).coe_nnreal_real)
    · exact ((measurable_pi_apply (1+j)).comp measurable_fst).coe_nnreal_real
  let ν := Measure.map code Q
  obtain ⟨O,hO,hGood⟩ := markedClockCanonicalTriple ν
  have hg := ae_of_ae_map hc.aemeasurable hGood
  let K (z : Z) (u : NNReal) := if u < z.2.1 then
      z.1 0 + (O (code z) u).2.2 else c+(u-z.2.1)
  have hK : Measurable K := by
    apply measurable_pi_lambda
    intro u
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
      (((measurable_pi_apply 0).comp measurable_fst).add
        ((measurable_snd.comp measurable_snd).comp ((measurable_pi_apply u).comp (hO.comp hc))))
      (measurable_const.add (measurable_const.sub (measurable_fst.comp measurable_snd)))
  refine ⟨K,hK,?_⟩
  filter_upwards [hg] with z hz
  intro x hx hrc hBd hFin u
  let y (q : NNReal) := x (min q z.2.1) - ((q-z.2.1 : NNReal) : ℝ)
  let S (f : NNReal → ℝ) (q : NNReal) := {v | 0 < v ∧ v ≤ q ∧ f v = sSup (f '' Icc 0 v)}
  have hEq : (fun q => code z (.inl q)) = y := by
    funext q
    change z.2.2 q - _ = x (min q z.2.1) - _
    rw [hx]
  obtain ⟨hRy,hBy,hSy,hFy,hCy⟩ :=
    fallingExtensionPreservesEarlierMaximumContactsV9 x z.2.1 hrc hBd hFin
  change (∀ t, ContinuousWithinAt (fun q => code z (.inl q)) (Ici t) t) → _ at hz
  have hAt (q : NNReal) : code z (.inl q) = y q := congrFun hEq q
  simp only [hEq,hAt] at hz
  have hOeq := hz hRy hBy hFy hCy u
  by_cases h : u < z.2.1
  · change (if u < z.2.1 then z.1 0 + (O (code z) u).2.2 else _) = _
    rw [if_pos h,if_pos h]
    have hh := congrArg (fun a : ℝ × ℝ × NNReal => a.2.2) hOeq
    change (O (code z) u).2.2 =
      ∑ i ∈ Finset.range (S y u).ncard, ((z.1 (1+i) : ℝ)).toNNReal at hh
    have he : S y u = S x (min u z.2.1) := hSy u
    rw [hh,he,min_eq_left h.le]
    simp only [Real.toNNReal_coe]
    change z.1 0 + (∑ j ∈ Finset.range (S x u).ncard, z.1 (1+j)) =
      ∑ j ∈ Finset.range ((S x u).ncard+1), z.1 j
    rw [Finset.sum_range_succ',add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm]
  · simp only [K,if_neg h]
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem frozenCappedPrefixMarksValidV9 {Ω : Type} (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (w : Ω) (T c : NNReal)
    (hcap : ∀ u < T, L u w ≤ c)
    (hMon : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hRt : ∀ u, ContinuousWithinAt (fun v => X v w) (Ici u) u)
    (hLt : ∀ u : NNReal, 0 < u → ∃ y : ℝ, Tendsto (fun v => X v w) (nhdsWithin u (Iio u)) (nhds y))
    (hBd : ∀ u, BddAbove ((fun v => X v w) '' Icc 0 u)) :
    ∀ s z, indexedExcursionDataV2 (stoppedPrefixPathX X T)
      (fun u w => if u < T then L u w else c + (u-T)) s w = some z →
      ValidExcursionMarkV2 z := by
  let Y := stoppedPrefixPathX X T
  let K (u : NNReal) (w : Ω) := if u < T then L u w else c + (u-T)
  have hM : Monotone (fun u => K u w) := by
    intro u v huv
    by_cases hv : v < T
    · simp only [K,if_pos hv,if_pos (huv.trans_lt hv)]
      exact hMon huv
    · by_cases hu : u < T
      · simp only [K,if_neg hv,if_pos hu]
        exact (hcap u hu).trans le_self_add
      · simp only [K,if_neg hv,if_neg hu]
        exact add_le_add_right (tsub_le_tsub_right huv _) c
  have hK (u : NNReal) (hu : u < T) : K u w = L u w := if_pos hu
  have hK' (u : NNReal) (hu : T ≤ u) : K u w = c + (u-T) :=
    if_neg (not_lt_of_ge hu)
  have hY (u : NNReal) (hu : u ≤ T) : Y u w = X u w := by
    simp [Y,stoppedPrefixPathX,min_eq_left hu]
  have hMax (u : NNReal) (hu : u ≤ T) : runningMaximum Y u w = runningMaximum X u w := by
    unfold runningMaximum
    congr 1
    ext a
    constructor <;> rintro ⟨v,hv,rfl⟩
    · exact ⟨v,hv,(hY v (hv.2.trans hu)).symm⟩
    · exact ⟨v,hv,hY v (hv.2.trans hu)⟩
  have hMaxMon (a b : NNReal) (hab : a ≤ b) : runningMaximum X a w ≤ runningMaximum X b w := by
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact le_csSup (hBd b) ⟨u,⟨hu.1,hu.2.trans hab⟩,rfl⟩
  intro s z hz
  let a := excursionInverseClockLeftV2 K s w
  let b := excursionInverseClockV2 K s w
  have hbfin : b ≠ ⊤ := by
    have hle : b ≤ ((T+(s+1) : NNReal) : WithTop NNReal) := by
      apply sInf_le
      refine ⟨T+(s+1),?_,rfl⟩
      change s < K (T+(s+1)) w
      rw [hK' _ le_self_add,add_tsub_cancel_left,← add_assoc]
      exact (show s ≤ c + s by rw [add_comm]; exact le_self_add).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let life := if b = ⊤ then ⊤ else ((b.untopD 0-a.untopD 0 : NNReal) : WithTop NNReal)
  let path (r : NNReal) :=
    if life ≠ ⊤ ∧ life.untopD 0 ≤ r then
      runningMaximum Y (b.untopD 0) w - runningMaximum Y (a.untopD 0) w
    else Y (a.untopD 0+r) w - runningMaximum Y (a.untopD 0) w
  change (if a < b then some (path,life,
    ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life}, ENNReal.ofReal (-path r.1),
    if life = ⊤ then none else some (path (life.untopD 0)).toNNReal) else none) = some z at hz
  by_cases hab : a < b
  · rw [if_pos hab] at hz
    injection hz with he
    subst z
    obtain ⟨bv,hbv⟩ := WithTop.ne_top_iff_exists.mp hbfin
    obtain ⟨av,hav⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    change (bv : WithTop NNReal) = b at hbv
    change (av : WithTop NNReal) = a at hav
    have hab' : av < bv := WithTop.coe_lt_coe.mp (hav ▸ hbv ▸ hab)
    have hbt : bv ≤ T := by
      by_contra! hh
      have h := max_lt_iff.mpr ⟨hab',hh⟩
      obtain ⟨u,hu,hub⟩ := exists_between h
      obtain ⟨v,huv,hvb⟩ := exists_between hub
      have hPlateau (p : NNReal) (hp : av < p) (hq : p < bv) : K p w = s :=
        Bridges.inverseClockPlateauLevelV2 K w s p hM
          (by change a < _; rw [← hav,WithTop.coe_lt_coe]; exact hp)
          (by change _ < b; rw [← hbv,WithTop.coe_lt_coe]; exact hq)
      have htu : T < u := (le_max_right _ _).trans_lt hu
      have htv := htu.trans huv
      have heq := (hPlateau u ((le_max_left _ _).trans_lt hu) hub).trans
        (hPlateau v (((le_max_left _ _).trans_lt hu).trans huv) hvb).symm
      rw [hK' u htu.le,hK' v htv.le,add_left_cancel_iff] at heq
      have heq' := congrArg (fun x : NNReal => x + T) heq
      rw [tsub_add_cancel_of_le htu.le,tsub_add_cancel_of_le htv.le] at heq'
      exact huv.ne heq'
    have hat := hab'.le.trans hbt
    have hLife : life = ((bv-av : NNReal) : WithTop NNReal) := by
      simp only [life,← hav,← hbv,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    have hLiff : life.untopD 0 = bv-av := by rw [hLife,WithTop.untopD_coe]
    have hlfin : life ≠ ⊤ := by rw [hLife]; exact WithTop.coe_ne_top
    have hPQ (q : NNReal) (hq : q < bv-av) : av+q < bv := by
      rw [add_comm]
      exact lt_tsub_iff_right.mp hq
    have hP : path = fun r =>
        if life ≠ ⊤ ∧ life.untopD 0 ≤ r then runningMaximum X bv w - runningMaximum X av w
        else X (av+r) w - runningMaximum X av w := by
      funext q
      unfold path
      rw [← hav,← hbv,WithTop.untopD_coe,WithTop.untopD_coe,hMax _ hat,hMax _ hbt]
      by_cases hq : bv-av ≤ q
      · have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ q := ⟨hlfin,hLiff.symm ▸ hq⟩
        simp only [if_pos hp]
      · simp only [hlfin,hLiff,hq,not_false_eq_true,true_and,if_false,
          hY _ ((hPQ q (lt_of_not_ge hq)).le.trans hbt)]
    obtain ⟨hrc,hleft⟩ := Bridges.shiftedStoppedCadlagV2 (fun u => X u w) av
      (runningMaximum X av w) (runningMaximum X bv w - runningMaximum X av w)
      life hRt hLt
    refine ⟨?_,?_,?_,?_,rfl,?_⟩
    · change 0 < life
      rw [hLife]
      exact WithTop.coe_lt_coe.mpr (tsub_pos_of_lt hab')
    · intro r hr hr2
      change (r : WithTop NNReal) < life at hr2
      rw [hLife,WithTop.coe_lt_coe] at hr2
      have hrb := hPQ r hr2
      have hNo (v : NNReal) (hv : av < v) (hvr : v ≤ av+r) :
          X v w ≠ runningMaximum X v w := by
        obtain ⟨l,hal,hlv⟩ := exists_between hv
        obtain ⟨u,hvu,hub⟩ := exists_between (hvr.trans_lt hrb)
        have hp (p : NNReal) (hp : av < p) (hq : p < bv) : L p w = s := by
          rw [← hK p (hq.trans_le hbt)]
          exact Bridges.inverseClockPlateauLevelV2 K w s p hM
            (by change a < _; rw [← hav,WithTop.coe_lt_coe]; exact hp)
            (by change _ < b; rw [← hbv,WithTop.coe_lt_coe]; exact hq)
        exact Bridges.clockPlateauInteriorNoContactV2 X L w l v u s hlv hvu
          ⟨hp l hal (hlv.trans (hvr.trans_lt hrb)),hp u (hv.trans hvu) hub⟩ hSupp
      have hh := Bridges.noContactStrictBelowBaselineV2 X w av (av+r)
        (lt_add_of_pos_right _ hr) hRt hBd hNo
      change path r < 0
      have hn : ¬ (life ≠ ⊤ ∧ life.untopD 0 ≤ r) := by
        intro h
        exact hr2.not_ge (by simpa only [hLiff] using h.2)
      simp only [hP,if_neg hn]
      exact sub_neg.mpr hh
    · change ∀ r, ContinuousWithinAt path (Ici r) r
      rw [hP]
      exact hrc
    · change ∀ r : NNReal, 0 < r → ∃ y : ℝ, Tendsto path (nhdsWithin r (Iio r)) (nhds y)
      rw [hP]
      exact hleft
    · dsimp only
      rw [if_neg hlfin,if_neg hlfin]
      refine ⟨?_,rfl,?_⟩
      · have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ life.untopD 0 := ⟨hlfin,le_rfl⟩
        simp only [hP,if_pos hp]
        exact sub_nonneg.mpr (hMaxMon av bv hab'.le)
      · intro r hr
        have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ life.untopD 0 := ⟨hlfin,le_rfl⟩
        have hpr : life ≠ ⊤ ∧ life.untopD 0 ≤ r := ⟨hlfin,hr⟩
        simp only [hP,if_pos hp,if_pos hpr]
  · rw [if_neg hab] at hz
    cases hz


open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem actualMarkedExcursionPriorObservableFromHistoryV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w)
    (M : Nat → Ω → NNReal) (hM : ∀ j, Measurable (M j))
    (hCount : ∀ᵐ w ∂P, ∀ t, let C := {r | X r w = runningMaximum X r w} ∩ Ioc 0 t
      C.Finite ∧ L t w = ∑ j ∈ Finset.range (C.ncard+1), M j w)
    (n : Nat) (H : Ω → WithTop NNReal) (history : Ω → NNReal × (NNReal → ℝ))
    (hHist : Measurable history)
    (hH : ∀ᵐ w ∂P, H w = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard}))
    (hHis : ∀ᵐ w ∂P, history w =
      ((H w).untopD 0, fun u => X (min u ((H w).untopD 0)) w))
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    ∃ B : Set ((Nat → NNReal) × (NNReal × (NNReal → ℝ))), MeasurableSet B ∧
      ∀ᵐ w ∂P, H w ≠ ⊤ →
        (∑ j ∈ Finset.range n, M j w) ≤ s →
        s < (∑ j ∈ Finset.range (n+1), M j w) →
        (((fun j => if j < n then M j w else (0 : NNReal)),history w) ∈ B ↔
          (preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A) := by
  let Z := (Nat → NNReal) × (NNReal × (NNReal → ℝ))
  let src (w : Ω) : Z := ((fun j => if j < n then M j w else 0),history w)
  have hsrc : Measurable src := by
    apply Measurable.prodMk _ hHist
    apply measurable_pi_lambda
    intro j
    by_cases hj : j < n
    · simpa only [if_pos hj] using hM j
    · simp only [if_neg hj]
      exact measurable_const
  let Q := Measure.map src P
  obtain ⟨K,hKm,hGood⟩ := markedCappedPrefixClockMeasurableDecoderV9 Q (s+1)
  have hg := ae_of_ae_map hsrc.aemeasurable hGood
  let pack (z : Z) (u : NNReal) := (z.2.2 u,(0 : ℝ),K z u)
  have hpack : Measurable pack := by
    apply measurable_pi_lambda
    intro u
    exact ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_const.prodMk ((measurable_pi_apply u).comp hKm))
  let R : Set (NNReal × ExcursionMarkV2) := {a | a.1 ≤ s}
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  let J : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)) :=
    {z | z.2.2.restrict R ∈ A}
  have hr : Measurable (fun m : Measure (NNReal × ExcursionMarkV2) => m.restrict R) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simpa only [Measure.restrict_apply hB, Function.comp_def] using Measure.measurable_coe (hB.inter hR)
  have hJ : MeasurableSet J := (hr.comp (measurable_snd.comp measurable_snd)) hA
  obtain ⟨V,hV,hTrace⟩ := canonicalExcursionTraceTestMeasurableV7 J hJ
  refine ⟨pack ⁻¹' V,hpack hV,?_⟩
  filter_upwards [hg,hH,hHis,hL,hX.2.1,hX.2.2.2.2,hCount] with w hw hHw hh hl hzero hd hc
  intro hf hlo hhi
  let T := (H w).untopD 0
  let C : Set NNReal := {r | X r w = runningMaximum X r w}
  let S (u : NNReal) : Set NNReal := C ∩ Ioc 0 u
  let Y := stoppedPrefixPathX X T
  let J₀ (u : NNReal) (v : Ω) := if u < T then L u v else (s+1)+(u-T)
  have hT : (T : WithTop NNReal) = H w := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hf
    rw [show T = (H w).untopD 0 from rfl,← hv,WithTop.untopD_coe]
  have hsmall (u : NNReal) (hu : u < T) : (S u).ncard < n := by
    by_contra! h
    have ht : H w ≤ (u : WithTop NNReal) := (hHw.trans_le (sInf_le ⟨u,h,rfl⟩))
    exact hu.not_ge (WithTop.coe_le_coe.mp (hT.trans_le ht))
  have hLc (u : NNReal) (hu : u < T) : L u w ≤ s := by
    rw [(hc u).2]
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt (hsmall u hu)))).trans hlo
  have hInv : inverseLocalTime L s w = (T : WithTop NNReal) := by
    rw [hT,hHw]
    exact Kyprianou.Ch06.WorkerC.markedInverseCountThreshold L w
      (fun u => (S u).ncard) (fun j => M j w) (fun u => (hc u).2) s n hlo hhi
  have hCard := (Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual L w C
    (fun u => (hc u).1) (fun j => M j w) (fun u => (hc u).2) s T n hlo hhi hInv).2.1
  have hLcross : s < L T w := by rw [(hc T).2,hCard]; exact hhi
  have hBdd (u : NNReal) : BddAbove ((fun v => X v w) '' Icc 0 u) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hd r).1) (fun r => by
        rcases (hd r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) u
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  have hS (u : NNReal) : {v | 0 < v ∧ v ≤ u ∧ X v w = sSup ((fun r => X r w) '' Icc 0 v)} = S u := by
    ext v
    simp [S,C,runningMaximum,and_assoc,and_left_comm,and_comm]
  have hclock : ∀ u, K (src w) u = J₀ u w := by
    intro u
    have hSrc (r : NNReal) : (src w).2.2 r = X (min r (src w).2.1) w := by
      change (history w).2 r = X (min r (history w).1) w
      rw [hh]
    have hs := hw (fun r => X r w) hSrc
      (fun r => (hd r).1) hBdd (fun r => by rw [hS r]; exact (hc r).1) u
    have ht : (src w).2.1 = T := congrArg Prod.fst hh
    rw [ht,hS] at hs
    rw [hs]
    by_cases hu : u < T
    · rw [if_pos hu,show J₀ u w = L u w from if_pos hu,(hc u).2]
      apply Finset.sum_congr rfl
      intro j hj
      change (if j < n then M j w else 0) = M j w
      exact if_pos ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt (hsmall u hu))
    · rw [if_neg hu]
      exact (if_neg hu).symm
  have hEq : pack (src w) = (fun u => (Y u w,(0:ℝ),J₀ u w)) := by
    funext u
    change ((history w).2 u,(0:ℝ),K (src w) u) = (Y u w,(0:ℝ),J₀ u w)
    rw [hh,hclock]
    rfl
  have hCap (u : NNReal) (hu : u < T) : L u w ≤ s+1 := (hLc u hu).trans le_self_add
  have hMono : Monotone (fun u => J₀ u w) := by
    intro u v huv
    by_cases hv : v < T
    · simp only [J₀,if_pos hv,if_pos (huv.trans_lt hv)]
      exact hl.1 huv
    · by_cases hu : u < T
      · simp only [J₀,if_neg hv,if_pos hu]
        exact (hCap u hu).trans le_self_add
      · simp only [J₀,if_neg hv,if_neg hu]
        exact add_le_add_right (tsub_le_tsub_right huv _) _
  have hYrc (u : NNReal) : ContinuousWithinAt (fun v => Y v w) (Ici u) u := by
    change ContinuousWithinAt (fun v => X (min v T) w) (Ici u) u
    have hcont : ContinuousWithinAt (fun v : NNReal => min v T) (Ici u) u :=
      (continuous_id.min continuous_const).continuousWithinAt
    have ht : Tendsto (fun v : NNReal => min v T) (nhdsWithin u (Ici u))
        (nhdsWithin (min u T) (Ici (min u T))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ici u)] with v hv
      change u ≤ v at hv
      exact min_le_min hv le_rfl
    exact ((hd (min u T)).1).tendsto.comp ht
  have hYB (u : NNReal) : BddAbove ((fun v => Y v w) '' Icc 0 u) := by
    obtain ⟨b,hb⟩ := hBdd u
    refine ⟨b,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hb ⟨min r T,⟨zero_le,(min_le_left r T).trans hr.2⟩,rfl⟩
  have hYvalid := frozenCappedPrefixMarksValidV9 X L w T (s+1) hCap hl.1 hl.2
    (fun u => (hd u).1) (fun u hu => ((hd u).2).resolve_left hu.ne') hBdd
  have hTest := hTrace (fun u => (Y u w,(0:ℝ),J₀ u w)) (by
    refine ⟨?_,hYrc,hYB,hMono,?_⟩
    · simpa [Y,stoppedPrefixPathX] using hzero
    · intro r z hz
      apply hYvalid r z
      exact hz)
  have hSame := configurationAgreementBeforeStrictCrossingV9 X Y L J₀ w s T
    (fun u hu => by simp [Y,stoppedPrefixPathX,min_eq_left hu])
    (fun u hu => if_pos hu) hLcross (by simp [J₀])
  change pack (src w) ∈ V ↔ (preterminalExcursionConfigurationV2 X L w).restrict R ∈ A
  rw [hEq,← hTest,hSame]
  rfl
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem markedRestartTripleLawGivenActualPriorV9
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    ∀ (s : NNReal) (A : Set (NNReal → ℝ × ℝ × NNReal))
      (B : Set (Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (preterminalExcursionConfigurationV2 X L w).restrict
          {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ B ∧
        (fun t =>
          (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
            X ((excursionInverseClockV2 L s w).untopD 0) w, (0 : ℝ),
           L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) ∈ A} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (preterminalExcursionConfigurationV2 X L w).restrict
          {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ B} *
        P {w | (fun t => (X t w, (0 : ℝ), L t w)) ∈ A} := by
  classical
  intro s A B hA hB
  obtain ⟨rate,hrate,M,hM,hExp,hPrefix,hRect,hCount⟩ := hMarked
  obtain ⟨hIID,hInd⟩ := Kyprianou.Ch06.WorkerC.markedClockFullPathIndependence P M X hM hX.1 hPrefix hRect
  obtain ⟨H,G,hHm,hGm,hH,hG⟩ := markedRawContactAndRestartDecoderV8 P F X L hX hLocal hComplete
    ⟨rate,hrate,M,hM,hExp,hPrefix,hRect,hCount⟩
  let path (w : Omega) := fun t => X t w
  let times (w : Omega) (n : Nat) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})
  let μ := Measure.map path P
  have hp : Measurable path := measurable_pi_lambda _ hX.1
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hp.aemeasurable
  let ν := Measure.map (M 0) P
  have hν (n : Nat) : Measure.map (M n) P = ν := by
    letI : IsProbabilityMeasure (Measure.map (M n) P) := Measure.isProbabilityMeasure_map (hM n).aemeasurable
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hM 0).aemeasurable
    apply Measure.ext_of_Iic
    intro u
    rw [← Set.compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,measure_univ,
      show ν = Measure.map (M 0) P from rfl,
      Measure.map_apply (hM n) measurableSet_Ioi,Measure.map_apply (hM 0) measurableSet_Ioi]
    change 1 - P {w | u < M n w} = 1 - P {w | u < M 0 w}
    rw [hExp,hExp]
  let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
  have hv (n : Nat) : MeasurableSet (live n) :=
    (measurableSet_eq_fun ((measurable_pi_apply n).comp hHm) measurable_const).compl
  let C (w : Omega) : Set NNReal := {t | X t w = runningMaximum X t w}
  have hClock : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        C w ∩ Ioc 0 t := by ext u; simp [C,and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨hist,hhist,hIsHist,hhLaw⟩ := markedRawPathHistoryAndRestartLawV9 P F X L hX hLocal
    hComplete hAdapted ⟨rate,hrate,M,hM,hExp,hPrefix,hRect,hCount⟩ H G hHm hGm hH hG
  let prior (w : Omega) := (preterminalExcursionConfigurationV2 X L w).restrict
    {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
  let pre (n : Nat) (w : Omega) := ∑ j ∈ Finset.range n, M j w
  have hMon : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w := by
    filter_upwards [hLocal.2.2.2.1] with w hw
    exact hw.2
  have hSelExists (n : Nat) := actualMarkedExcursionPriorObservableFromHistoryV9 P X L hX hMon
    M hM hClock n (fun w => H (path w) n) (hist n ∘ path) ((hhist n).comp hp)
    (by filter_upwards [hH] with w hh; exact hh n)
    (by filter_upwards [hIsHist] with w hh; exact hh n)
    s B hB
  choose S₀ hSelMeas hSel using hSelExists
  let sel (n : Nat) (w : Omega) :=
    ((fun j => if j < n then M j w else (0 : NNReal)),hist n (path w))
  let D₀ (n : Nat) : Set Omega := {w | path w ∈ live n ∧ pre n w ≤ s ∧ s < pre (n+1) w}
  let W₀ := ⋃ n, D₀ n
  let D (n : Nat) : Set Omega :=
    {w | path w ∈ live n ∧ pre n w ≤ s ∧ s < pre (n+1) w ∧ sel n w ∈ S₀ n}
  let W := ⋃ n, D n
  obtain ⟨enc,hemp,henc,hDist⟩ := jointEncodedRestartLawUnderPrefixSelectionV9 P M X hM hX.1 hIID hInd
    ν hν rate hExp live hv G hGm μ hist hhist S₀ hSelMeas hhLaw s
  let orig (w : Omega) := (M 0 w,path w,fun j => M (1+j) w)
  have ho : Measurable orig := (hM 0).prodMk (hp.prodMk
    (measurable_pi_lambda _ (fun j => hM (1+j))))
  have hOrig := originalMarkedClockEncodedProductLawV8 P M X hM hX.1 hIID hInd ν hν
  change Measure.map orig P = ν.prod (μ.prod (Measure.map (fun w j => M j w) P)) at hOrig
  change Measure.map enc (P.restrict W) =
      (P W) • (ν.prod (μ.prod (Measure.map (fun w j => M j w) P))) at hDist
  rw [← hOrig] at hDist

  have hStage : ∀ᵐ w ∂P, ∀ n, pre n w ≤ s → s < pre (n+1) w →
      excursionInverseClockV2 L s w = H (path w) n := by
    filter_upwards [hH,hClock] with w hh hc
    intro n hlo hhi
    rw [show H (path w) n = times w n from hh n]
    exact Kyprianou.Ch06.WorkerC.markedInverseCountThreshold L w
      (fun t => (C w ∩ Ioc 0 t).ncard) (fun j => M j w) (fun t => (hc t).2) s n hlo hhi
  have hW₀ : ∀ᵐ w ∂P, w ∈ W₀ ↔ (s : WithTop NNReal) < totalLocalTimeV2 L w := by
    filter_upwards [hClock,hStage] with w hc hs
    constructor
    · intro hw
      obtain ⟨n,hf,hlo,hhi⟩ := Set.mem_iUnion.mp hw
      have hFin : excursionInverseClockV2 L s w ≠ ⊤ := (hs n hlo hhi).trans_ne hf
      by_contra! hn
      have he : {u : NNReal | s < L u w} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hle := le_iSup (fun u => (L u w : WithTop NNReal)) u
        exact (not_lt_of_ge (WithTop.coe_le_coe.mp (hle.trans hn))) hu
      exact hFin (by unfold excursionInverseClockV2; rw [he,Set.image_empty,sInf_empty])
    · intro hlive
      obtain ⟨t,ht⟩ := lt_iSup_iff.mp hlive
      have ht' := WithTop.coe_lt_coe.mp ht
      have hex : ∃ n, s < pre (n+1) w := by
        refine ⟨(C w ∩ Ioc 0 t).ncard,?_⟩
        change s < ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w
        rw [← (hc t).2]
        exact ht'
      let n := Nat.find hex
      have hhi : s < pre (n+1) w := Nat.find_spec hex
      have hlo : pre n w ≤ s := by
        cases hn : n with
        | zero => simp [pre]
        | succ k =>
          change Nat.find hex = k+1 at hn
          have hlt : k < Nat.find hex := by rw [hn]; exact Nat.lt_succ_self k
          exact le_of_not_gt (Nat.find_min hex hlt)
      have hFin : excursionInverseClockV2 L s w ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t,ht',rfl⟩)
      have hh : H (path w) n ≠ ⊤ := (hs n hlo hhi).symm.trans_ne hFin
      exact Set.mem_iUnion.mpr ⟨n,hh,hlo,hhi⟩
  have hSelAll := ae_all_iff.mpr hSel
  have hW : ∀ᵐ w ∂P, w ∈ W ↔
      (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ prior w ∈ B := by
    filter_upwards [hW₀,hSelAll] with w hw hh
    constructor
    · intro h
      obtain ⟨n,hf,hlo,hhi,hs⟩ := Set.mem_iUnion.mp h
      exact ⟨hw.mp (Set.mem_iUnion.mpr ⟨n,hf,hlo,hhi⟩),(hh n hf hlo hhi).mp hs⟩
    · rintro ⟨h,hp⟩
      obtain ⟨n,hf,hlo,hhi⟩ := Set.mem_iUnion.mp (hw.mpr h)
      exact Set.mem_iUnion.mpr ⟨n,hf,hlo,hhi,(hh n hf hlo hhi).mpr hp⟩
  have hMeasW : MeasurableSet W :=
    MeasurableSet.iUnion fun n => (hp (hv n)).inter
      ((measurableSet_le (Finset.measurable_sum _ fun j _ => hM j) measurable_const).inter
        ((measurableSet_lt (α := NNReal) measurable_const (Finset.measurable_sum _ fun j _ => hM j)).inter (by
          have hm : Measurable (fun w j => if j < n then M j w else (0 : NNReal)) := by
            apply measurable_pi_lambda
            intro j
            by_cases hj : j < n
            · simpa only [if_pos hj] using hM j
            · simp only [if_neg hj]; exact measurable_const
          exact (hm.prodMk ((hhist n).comp hp)) (hSelMeas n))))

  let Z := NNReal × ((NNReal → ℝ) × (Nat → NNReal))
  let Pack (z : Z) (i : Sum NNReal Nat) : ℝ :=
    Sum.elim z.2.1 (fun j => (z.2.2 j : ℝ)) i
  have hPack : Measurable Pack := by
    apply measurable_pi_lambda
    rintro (t | j)
    · exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
    · exact ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).coe_nnreal_real
  let ρ := Measure.map (Pack ∘ orig) P
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (hPack.comp ho).aemeasurable
  obtain ⟨O,hO,hOgood⟩ := markedClockCanonicalTriple ρ
  have hEncLaw : Measure.map enc (P.restrict W) = P W • Measure.map orig P := by
    first | exact hDist | simpa only [← hOrig] using hDist
  have hPackLaw : Measure.map (Pack ∘ enc) (P.restrict W) = P W • ρ := by
    rw [← Measure.map_map hPack hemp,hEncLaw,Measure.map_smul,Measure.map_map hPack ho]
  have hGoodOrig := ae_of_ae_map (hPack.comp ho).aemeasurable hOgood
  have hGoodEnc := ae_of_ae_map (hPack.comp hemp).aemeasurable
    (show ∀ᵐ p ∂(Measure.map (Pack ∘ enc) (P.restrict W)), _ from by
      rw [hPackLaw]
      apply ae_iff.mpr
      rw [Measure.smul_apply,smul_eq_mul,ae_iff.mp hOgood,mul_zero])
  have hGoodEnc' := (ae_restrict_iff' hMeasW).mp hGoodEnc
  let dec (z : Z) (t : NNReal) : ℝ × ℝ × NNReal :=
    (z.2.1 t, 0, z.1 + (O (Pack z) t).2.2)
  have hdec : Measurable dec := by
    apply measurable_pi_lambda
    intro t
    exact ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_const.prodMk (measurable_fst.add
        ((measurable_snd.comp measurable_snd).comp ((measurable_pi_apply t).comp (hO.comp hPack)))))
  have hCad (w : Omega) (hx : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds a)))
      (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hx r).1) (fun r => by
        rcases (hx r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  let S (x : NNReal → ℝ) (t : NNReal) : Set NNReal :=
    {u | 0 < u ∧ u ≤ t ∧ x u = sSup (x '' Icc 0 u)}
  have hSetX (w : Omega) (t : NNReal) : S (path w) t = C w ∩ Ioc 0 t := by
    ext u; simp [S,path,C,runningMaximum,and_assoc,and_left_comm,and_comm]
  have hOEq : ∀ᵐ w ∂P, dec (orig w) = (fun t => (X t w,(0:ℝ),L t w)) := by
    filter_upwards [hGoodOrig,hX.2.2.2.2,hClock] with w ho' hx hc
    have hLoc := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C w)
      (fun t => (hc t).1) (fun _ => 0)).2.2.2.2
    have hRight (t : NNReal) : ∀ᶠ u in nhdsWithin t (Ici t),
        (S (path w) u).ncard = (S (path w) t).ncard := by
      filter_upwards [hLoc t] with u hu
      simpa only [hSetX] using hu.1
    have hO' := ho' (fun t => (hx t).1) (hCad w hx)
      (fun t => by change (S (path w) t).Finite; rw [hSetX]; exact (hc t).1) hRight
    funext t
    have hOt := congrArg (fun z : ℝ × ℝ × NNReal => z.2.2) (hO' t)
    change (O (Pack (orig w)) t).2.2 =
      ∑ i ∈ Finset.range (S (path w) t).ncard, ((M (1+i) w : ℝ)).toNNReal at hOt
    change (X t w, (0 : ℝ), M 0 w + (O (Pack (orig w)) t).2.2) = _
    rw [hOt,hSetX,(hc t).2]
    simp only [Real.toNNReal_coe]
    rw [Finset.sum_range_succ']
    congr 2
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show j+1 = 1+j by omega]


  have hSEq : ∀ᵐ w ∂P, w ∈ W →
      dec (enc w) = (fun t =>
        (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
          X ((excursionInverseClockV2 L s w).untopD 0) w,(0:ℝ),
         L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) := by
    filter_upwards [hGoodEnc',hX.2.2.2.2,hClock,hStage,hG,hH] with w hg hx hCk hSt hGG hHH
    intro hw
    obtain ⟨n,hf,hlo,hhi,hSelw⟩ := Set.mem_iUnion.mp hw
    let U := (excursionInverseClockV2 L s w).untopD 0
    have hIdx : excursionInverseClockV2 L s w = H (path w) n := hSt n hlo hhi
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
    have hU : (u : WithTop NNReal) = excursionInverseClockV2 L s w := hu.trans hIdx.symm
    have hU' : U = u := by rw [show U = (excursionInverseClockV2 L s w).untopD 0 from rfl,
      ← hU,WithTop.untopD_coe]
    obtain ⟨hct,hCard,hClockShift⟩ := Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual
      L w (C w) (fun t => (hCk t).1) (fun j => M j w) (fun t => (hCk t).2)
        s u n hlo hhi hU.symm
    have hCon : X u w = runningMaximum X u w := by
      rcases hct with ⟨_,rfl⟩ | ⟨_,_,h⟩
      · simp [runningMaximum]
      · exact h
    let y (t : NNReal) := X (u+t) w-X u w
    have hGeq : G n (path w) = y := by
      funext t
      rw [hGG n t,← hu,WithTop.untopD_coe]
    obtain ⟨hrc,hBdy,hfy,hRightY,hAdd,_⟩ := markedClockRestartGeometry (path w) u
      (fun t => (hx t).1) (hCad w hx) hCon
      (fun t => by change (S (path w) t).Finite; rw [hSetX]; exact (hCk t).1)
    have hCardEq (t : NNReal) :
        ({r : NNReal | 0 < r ∧ r ≤ t ∧ u+r ∈ C w}).ncard = (S y t).ncard := by
      have hh := Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity (C w)
        (fun t => (hCk t).1) u t
      have hh' : (C w ∩ Ioc 0 (u+t)).ncard = (C w ∩ Ioc 0 u).ncard + (S y t).ncard := by
        have hh2 := hAdd t
        change (S (path w) (u+t)).ncard = (S (path w) u).ncard + (S y t).ncard at hh2
        simpa only [hSetX] using hh2
      exact Nat.add_left_cancel (hh.symm.trans hh')
    have hE : enc w = (pre (n+1) w-s,y,fun j => M (n+1+j) w) := by
      have h := henc n w (show w ∈ D n from ⟨hf,hlo,hhi,hSelw⟩)
      rw [hGeq] at h
      exact h
    have hg' := hg hw
    simp only [Function.comp_apply] at hg'
    rw [hE] at hg'
    have hO' := hg' hrc hBdy hfy hRightY
    funext t
    have hOt := congrArg (fun z : ℝ × ℝ × NNReal => z.2.2) (hO' t)
    change (O (Pack (pre (n+1) w-s,y,fun j => M (n+1+j) w)) t).2.2 =
      ∑ i ∈ Finset.range (S y t).ncard, ((M (n+1+i) w : ℝ)).toNNReal at hOt
    change dec (enc w) t = (X (U+t) w-X U w,(0:ℝ),L (U+t) w-s)
    rw [hE,hU']
    change (y t,(0:ℝ),pre (n+1) w-s+(O (Pack (pre (n+1) w-s,y,fun j => M (n+1+j) w)) t).2.2) =
      (y t,(0:ℝ),L (u+t) w-s)
    rw [hOt,← hCardEq t,hClockShift t]
    simp only [Real.toNNReal_coe,pre]
  let BA := dec ⁻¹' A
  have hB : MeasurableSet BA := hdec hA
  have hLawTest := congrArg (fun m : Measure Z => m BA) hEncLaw
  change (Measure.map enc (P.restrict W)) BA = (P W • Measure.map orig P) BA at hLawTest
  rw [Measure.map_apply hemp hB,Measure.restrict_apply (hemp hB),Measure.smul_apply,smul_eq_mul,
    Measure.map_apply ho hB] at hLawTest
  have hLft : P (enc ⁻¹' BA ∩ W) =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ prior w ∈ B ∧
        (fun t =>
          (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
            X ((excursionInverseClockV2 L s w).untopD 0) w,(0:ℝ),
            L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) ∈ A} := by
    apply measure_congr
    filter_upwards [hSEq,hW] with w hg hw
    apply propext
    change (dec (enc w) ∈ A ∧ w ∈ W) ↔ _
    constructor
    · rintro ⟨hb,hlive⟩
      rw [hg hlive] at hb
      exact ⟨(hw.mp hlive).1,(hw.mp hlive).2,hb⟩
    · rintro ⟨hlive,hp,hb⟩
      have h := hw.mpr ⟨hlive,hp⟩
      exact ⟨(hg h).symm ▸ hb,h⟩
  have hMass : P W = P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ prior w ∈ B} := by
    apply measure_congr
    filter_upwards [hW] with w hw
    exact propext hw
  have hRgt : P (orig ⁻¹' BA) = P {w | (fun t => (X t w,(0:ℝ),L t w)) ∈ A} := by
    apply measure_congr
    filter_upwards [hOEq] with w hw
    apply propext
    change dec (orig w) ∈ A ↔ (fun t => (X t w,(0:ℝ),L t w)) ∈ A
    rw [hw]
  rw [hLft,hMass,hRgt] at hLawTest
  exact hLawTest

open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i}) (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let prior (s : NNReal) (w : Omega) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) := (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
    forall (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A -> MeasurableSet B -> (MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧ MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ)) -> P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A /\ tail s w ∈ B} * P {w | (s : WithTop NNReal) < life w} = P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A} * P {w | (s : WithTop NNReal) < life w /\ tail s w ∈ B} := by
  have markedExcursionInverseSuppliesCrossingConditionsV8 {Ω : Type}
      (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
      (C : Set NNReal) (hC : ∀ t ∈ C, X t w = runningMaximum X t w)
      (hFin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
      (M : Nat → NNReal)
      (hL : ∀ t, L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i)
      (s T : NNReal) (n : Nat)
      (hlo : (∑ i ∈ Finset.range n, M i) ≤ s)
      (hhi : s < ∑ i ∈ Finset.range (n+1), M i)
      (hT : excursionInverseClockV2 L s w = (T : WithTop NNReal)) :
      (∀ t : NNReal, t < T → L t w ≤ s) ∧
      s < L T w ∧ X T w = runningMaximum X T w := by
    obtain ⟨hContact,hCount,_⟩ := Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual
      L w C hFin M hL s T n hlo hhi hT
    refine ⟨?_,?_,?_⟩
    · intro t ht
      by_contra! hh
      have he : excursionInverseClockV2 L s w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t,hh,rfl⟩
      exact ht.not_ge (WithTop.coe_le_coe.mp (hT ▸ he))
    · rw [hL,hCount]
      exact hhi
    · rcases hContact with ⟨_,rfl⟩ | ⟨_,_,hTc⟩
      · have he : ((fun t : NNReal => X t w) '' Icc 0 0) = {X 0 w} := by simp
        rw [runningMaximum,he,csSup_singleton]
      · exact hC T hTc
  
  have markedExcursionInverseCrossesAtContactV8
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
      (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
      ∀ s : NNReal, ∀ᵐ w ∂P, (s : WithTop NNReal) < totalLocalTimeV2 L w →
        let T := (excursionInverseClockV2 L s w).untopD 0
        (∀ t : NNReal, t < T → L t w ≤ s) ∧ s < L T w ∧ X T w = runningMaximum X T w := by
    classical
    obtain ⟨rate,hr,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
    intro s
    filter_upwards [hCount] with w hw
    intro hlive
    let C : Set NNReal := {t | X t w = runningMaximum X t w}
    have hC (t : NNReal) :
        {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} = C ∩ Ioc 0 t := by
      ext u
      simp [C,and_assoc,and_left_comm,and_comm]
    have hFin (t : NNReal) : (C ∩ Ioc 0 t).Finite := hC t ▸ (hw t).1
    have hL (t : NNReal) : L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i w := by
      obtain ⟨hf,he⟩ := hw t
      rw [he,← hC t,Set.ncard_eq_toFinset_card _ hf]
    obtain ⟨t,ht⟩ := lt_iSup_iff.mp hlive
    have ht' := WithTop.coe_lt_coe.mp ht
    have hex : ∃ n, s < ∑ i ∈ Finset.range (n+1), M i w := by
      exact ⟨(C ∩ Ioc 0 t).ncard,hL t ▸ ht'⟩
    let n := Nat.find hex
    have hhi : s < ∑ i ∈ Finset.range (n+1), M i w := Nat.find_spec hex
    have hlo : (∑ i ∈ Finset.range n, M i w) ≤ s := by
      cases hn : n with
      | zero => simp
      | succ k =>
        change Nat.find hex = k+1 at hn
        have hlt : k < Nat.find hex := by rw [hn]; exact Nat.lt_succ_self k
        exact le_of_not_gt (Nat.find_min hex hlt)
    have hfin : excursionInverseClockV2 L s w ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t,ht',rfl⟩)
    obtain ⟨T,hT⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hT,WithTop.untopD_coe]
    exact markedExcursionInverseSuppliesCrossingConditionsV8 X L w C (fun _ h => h)
      hFin (fun n => M n w) hL s T n hlo hhi hT.symm
  dsimp only
  intro s A B hA hB _hCover
  let prior (w : Omega) := (preterminalExcursionConfigurationV2 X L w).restrict
    {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
  let alive (w : Omega) := (s : WithTop NNReal) < totalLocalTimeV2 L w
  obtain ⟨C, hC, hTrace⟩ := canonicalExcursionTraceTestMeasurableV7 B hB
  let T (w : Omega) := (excursionInverseClockV2 L s w).untopD 0
  let o (w : Omega) (t : NNReal) : ℝ × ℝ × NNReal := (X t w, 0, L t w)
  let g (w : Omega) (t : NNReal) : ℝ × ℝ × NNReal :=
    (X (T w+t) w - X (T w) w, 0, L (T w+t) w-s)
  have hCad (w : Omega) (hx : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds a)))
      (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hx r).1) (fun r => by
        rcases (hx r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  have hV := Kyprianou.Ch06.canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete
    hAdapted hIndependentOfPast
  have hOriginal : ∀ᵐ w ∂P, o w ∈ C ↔
      (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) ∈ B := by
    filter_upwards [hX.2.1, hX.2.2.2.2, hLocal.2.2.2.1,hV] with w h0 hx hd hv
    have h := hTrace (o w) (by
      refine ⟨h0,fun t => (hx t).1,hCad w hx,hd.2.1,?_⟩
      intro s' z hz
      exact hv s' z hz)
    exact h.symm
  have hShift : ∀ᵐ w ∂P, (s : WithTop NNReal) < totalLocalTimeV2 L w →
      (g w ∈ C ↔
      ((if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)),
          terminalExcursionV2 X L w,
          ((preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) ∈ B) := by
    filter_upwards [hX.2.2.2.2, hLocal.2.2.2.1,hV,
      markedExcursionInverseCrossesAtContactV8 P X L hMarked s]
      with w hx hd hv ht hLive
    obtain ⟨hpre,hcross,hcontact⟩ := ht hLive
    obtain ⟨hValid,hEq⟩ := excursionStateTranslationAtMarkedCrossingV8 X L w (T w) s
      hd.2.1 hpre hcross (hCad w hx) hcontact hv
    have h := hTrace (g w) (by
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [g]
      · intro t
        change ContinuousWithinAt (fun u => X (T w + u) w - X (T w) w) (Ici t) t
        apply ContinuousWithinAt.sub _ continuousWithinAt_const
        exact ((hx (T w+t)).1).comp (continuousWithinAt_const.add continuousWithinAt_id)
          (fun u hu => add_le_add_right hu (T w))
      · intro t
        obtain ⟨b,hb⟩ := hCad w hx (T w+t)
        refine ⟨b-X (T w) w,?_⟩
        rintro _ ⟨u,hu,rfl⟩
        change X (T w+u) w - X (T w) w ≤ b - X (T w) w
        exact sub_le_sub_right (hb ⟨T w+u,⟨zero_le,add_le_add_right hu.2 (T w)⟩,rfl⟩) _
      · intro u v huv
        change L (T w+u) w-s ≤ L (T w+v) w-s
        exact tsub_le_tsub_right (hd.2.1 (add_le_add_right huv (T w))) _
      · intro r z hz
        exact hValid r z hz)
    change ((totalLocalTimeV2 (fun t v => L (T w+t) v-s) w,
      terminalExcursionV2 (fun t v => X (T w+t) v - X (T w) v) (fun t v => L (T w+t) v-s) w,
      preterminalExcursionConfigurationV2 (fun t v => X (T w+t) v - X (T w) v)
        (fun t v => L (T w+t) v-s) w) ∈ B ↔ g w ∈ C) at h
    rw [hEq] at h
    exact h.symm
  have h := markedRestartTripleLawGivenActualPriorV9 P X F L hX hLocal hComplete hAdapted
    hIndependentOfPast hMarked s C A hC hA
  have h' := markedRestartTripleLawGivenActualPriorV9 P X F L hX hLocal hComplete hAdapted
    hIndependentOfPast hMarked s C Set.univ hC MeasurableSet.univ
  let tail (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    (if totalLocalTimeV2 L w = ⊤ then ⊤ else
      (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal),
    terminalExcursionV2 X L w, ((preterminalExcursionConfigurationV2 X L w).restrict
       {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1-s,a.2)))
  change P {w | alive w ∧ prior w ∈ A ∧ tail w ∈ B} * P {w | alive w} =
    P {w | alive w ∧ prior w ∈ A} * P {w | alive w ∧ tail w ∈ B}
  have hLeft : P {w | alive w ∧ prior w ∈ A ∧ g w ∈ C} =
      P {w | alive w ∧ prior w ∈ A ∧ tail w ∈ B} := by
    apply measure_congr
    filter_upwards [hShift] with w hw
    exact propext ⟨fun h => ⟨h.1,h.2.1,(hw h.1).mp h.2.2⟩,
      fun h => ⟨h.1,h.2.1,(hw h.1).mpr h.2.2⟩⟩
  have hRight : P {w | alive w ∧ g w ∈ C} = P {w | alive w ∧ tail w ∈ B} := by
    apply measure_congr
    filter_upwards [hShift] with w hw
    exact propext ⟨fun h => ⟨h.1,(hw h.1).mp h.2⟩,fun h => ⟨h.1,(hw h.1).mpr h.2⟩⟩
  change P {w | alive w ∧ prior w ∈ A ∧ g w ∈ C} =
    P {w | alive w ∧ prior w ∈ A} * P {w | o w ∈ C} at h
  have hAall : P {w | alive w ∧ g w ∈ C} = P {w | alive w} * P {w | o w ∈ C} := by
    change P {w | alive w ∧ prior w ∈ (Set.univ : Set (Measure (NNReal × ExcursionMarkV2))) ∧ g w ∈ C} =
      P {w | alive w ∧ prior w ∈ (Set.univ : Set (Measure (NNReal × ExcursionMarkV2)))} *
      P {w | o w ∈ C} at h'
    simpa only [Set.mem_univ,true_and,and_true] using h'
  rw [hLeft] at h
  rw [hRight] at hAall
  rw [h,hAall]
  ac_rfl
