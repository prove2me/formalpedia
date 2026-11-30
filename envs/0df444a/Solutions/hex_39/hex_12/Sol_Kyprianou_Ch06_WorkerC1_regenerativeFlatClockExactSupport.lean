-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.regenerativeFlatClockExactSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:26:37.834305+00:00
-- url     : https://prove2.me/submissions/4785b2b3-bfea-4333-94c2-0cdac8194a84

import Theorems.hex_9b.hex_ae.Thm_Kyprianou_Ch06_WorkerC1_nontrivialFlatRegenerativeClockImmediateIncrease
import Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, Measurable[F t] (L t))
    (hPaths : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
      Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ a b : NNReal, a ≤ b →
        MaximumContactTimes X w ∩ Ioc a b = ∅ → L a w = L b w)
    (hNontrivial : ∃ t, 0 < P {w | L t w ≠ 0})
    (hReg : LocalTimeRegeneration P F X L) :
    ∀ᵐ w ∂P, HasLocalTimeSupportAtMaximum X L w := by
  classical
  have hpos := WorkerC1.nontrivialFlatRegenerativeClockImmediateIncrease P F X hX hF L hL hPaths hNontrivial hReg
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  letI : Countable D := hDc.to_subtype
  let T (a : D) (w : Omega) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | (a : NNReal) ≤ t ∧ t ∈ MaximumContactTimes X w})
  let R (a : D) (w : Omega) := (T a w).untopD 0
  have hT (a : D) : IsStopTime F (T a) ∧
      (∀ᵐ w ∂P, T a w ≠ ⊤ → (a : NNReal) ≤ R a w ∧ R a w ∈ MaximumContactTimes X w) :=
    WorkerC1.delayedContactInGivenFiltration P F X hX hF.1 hComplete hAdapted a
  have hg (a r : D) (hr : 0 < (r : NNReal)) :
      ∀ᵐ w ∂P, T a w ≠ ⊤ → L (R a w) w < L (R a w + r) w := by
    have hContact : P {w | T a w ≠ ⊤ ∧ X (R a w) w ≠ runningMaximum X (R a w) w} = 0 := by
      have he : ∀ᵐ w ∂P, ¬(T a w ≠ ⊤ ∧ X (R a w) w ≠ runningMaximum X (R a w) w) := by
        filter_upwards [(hT a).2] with w hw
        exact fun h => h.2 (hw h.1).2
      simpa only [not_not] using ae_iff.mp he
    let B : Set (NNReal → Real × Real × NNReal) := {f | (f r).2.2 = 0}
    have hB : MeasurableSet B :=
      measurableSet_eq_fun ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply r.val)) measurable_const
    have hNull : P {w | OriginalLocalTimeTriple X L w ∈ B} = 0 := by
      have hn : ∀ᵐ w ∂P, OriginalLocalTimeTriple X L w ∉ B := by
        filter_upwards [hpos,hPaths] with w hp hpath
        simp [B,OriginalLocalTimeTriple,hpath.2.2.1,ne_of_gt (hp r hr)]
      simpa only [not_not] using ae_iff.mp hn
    have he := hReg (T a) (hT a).1 hContact Set.univ
      (@MeasurableSet.univ Omega (InformationAtStop F (T a))) B hB
    rw [hNull,mul_zero] at he
    have hgood : ∀ᵐ w ∂P, ¬(T a w ≠ ⊤ ∧ w ∈ (Set.univ : Set Omega) ∧
        ShiftedLocalTimeTriple X L (T a) w ∈ B) := by
      apply ae_iff.mpr
      simpa only [not_not] using he
    filter_upwards [hgood] with w hw hf
    by_contra! hn
    apply hw
    refine ⟨hf,Set.mem_univ _,?_⟩
    simp [B,ShiftedLocalTimeTriple,hf,R,tsub_eq_zero_of_le hn]
  have hAll : ∀ᵐ w ∂P, ∀ a r : D, 0 < (r : NNReal) →
      T a w ≠ ⊤ → L (R a w) w < L (R a w + r) w := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro r
    by_cases hr : 0 < (r : NNReal)
    · exact (hg a r hr).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ h => (hr h).elim
  have hAtt : ∀ᵐ w ∂P, ∀ a : D, T a w ≠ ⊤ →
      (a : NNReal) ≤ R a w ∧ R a w ∈ MaximumContactTimes X w :=
    ae_all_iff.mpr fun a => (hT a).2
  filter_upwards [hPaths,hpos,hAll,hAtt] with w hp hposw hgrow hatt
  obtain ⟨hc,hm,hz,hflat⟩ := hp
  let C := MaximumContactTimes X w
  have h0 : (0 : NNReal) ∈ C := by
    simp [C,MaximumContactTimes,runningMaximum]
  let f : StieltjesFunction NNReal :=
    ⟨fun t => (L t w : Real),fun a b hab => by exact_mod_cast hm hab,
      fun t => NNReal.continuous_coe.continuousAt.comp_continuousWithinAt hc.continuousAt.continuousWithinAt⟩
  refine ⟨f,fun _ => rfl,?_⟩
  have hμ : f.measure + ENNReal.ofReal (L 0 w : Real) • Measure.dirac 0 = f.measure := by
    simp [hz]
  rw [hμ]
  have hI (a b : NNReal) : f.measure (Ioc a b) =
      ENNReal.ofReal ((L b w : Real) - (L a w : Real)) := StieltjesFunction.measure_Ioc _ _ _
  apply subset_antisymm
  · intro t ht
    by_contra hn
    have ht0 : t ≠ 0 := fun he => hn (he ▸ subset_closure h0)
    let U := (closure C)ᶜ
    have hU : U ∈ nhds t := isClosed_closure.isOpen_compl.mem_nhds hn
    obtain ⟨a,b,hab,hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0,bot_lt_iff_ne_bot.mpr ht0⟩
        ⟨t+1,by simp⟩).mp hU
    obtain ⟨v,htv,hvb⟩ := exists_between hab.2
    have he : C ∩ Ioc a v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hsub ⟨hx.2.1,hx.2.2.trans_lt hvb⟩) (subset_closure hx.1)
    have hnull : f.measure (Ioc a v) = 0 := by
      rw [hI,hflat a v (hab.1.le.trans htv.le) he]
      simp
    have hnhds : Ioc a v ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds hab.1 htv) Ioo_subset_Ioc_self
    exact (ne_of_gt ((Measure.mem_support_iff_forall t).mp ht _ hnhds)) hnull
  · apply closure_minimal _ f.measure.isClosed_support
    intro t ht
    apply (Measure.mem_support_iff_forall t).mpr
    intro U hU
    have hmass (a b : NNReal) (hab : L a w < L b w) (hsub : Ioc a b ⊆ U) :
        0 < f.measure U := by
      have hμpos : 0 < f.measure (Ioc a b) := by
        rw [hI]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (by exact_mod_cast hab))
      exact hμpos.trans_le (measure_mono hsub)
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨b,hb,hsub⟩ := exists_Ico_subset_of_mem_nhds hU ⟨1,by simp⟩
      obtain ⟨v,hv,hvb⟩ := exists_between hb
      apply hmass 0 v (by rw [hz]; exact hposw v hv)
      exact fun x hx => hsub ⟨hx.1.le,hx.2.trans_lt hvb⟩
    · obtain ⟨a,b,hab,hsub⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' ⟨0,bot_lt_iff_ne_bot.mpr ht0⟩
          ⟨t+1,by simp⟩).mp hU
      obtain ⟨q,hqD,hq⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab.1)
      let qd : D := ⟨q,hqD⟩
      have hle : T qd w ≤ (t : WithTop NNReal) := sInf_le ⟨t,⟨hq.2.le,ht⟩,rfl⟩
      have hfin : T qd w ≠ ⊤ := ne_of_lt (hle.trans_lt (WithTop.coe_lt_top t))
      have hcoe : (R qd w : WithTop NNReal) = T qd w := by
        obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
        dsimp [R]
        rw [← hu,WithTop.untopD_coe]
        rfl
      have hrt : R qd w ≤ t := WithTop.coe_le_coe.mp (hcoe.trans_le hle)
      have hra : a < R qd w := hq.1.trans_le (hatt qd hfin).1
      have hdiff : 0 < b - R qd w := tsub_pos_of_lt (hrt.trans_lt hab.2)
      obtain ⟨r,hrD,hr⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hdiff)
      let rd : D := ⟨r,hrD⟩
      have hrb : R qd w + r < b := by
        calc
          R qd w + r < R qd w + (b - R qd w) := add_lt_add_right hr.2 _
          _ = b := add_tsub_cancel_of_le (hrt.trans hab.2.le)
      apply hmass (R qd w) (R qd w + r) (hgrow qd rd hr.1 hfin)
      exact fun x hx => hsub ⟨hra.trans hx.1,hx.2.trans_lt hrb⟩
