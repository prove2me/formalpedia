-- Prove2me | solution 1 for exponentialMarkedFirstCrossingLawV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:12:36.714373+00:00
-- url     : https://prove2.me/submissions/4fecf21a-a8bd-4252-8ffa-cffec51a7084

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem exponentialMarkOvershootAtMeasurableThresholdV8
    {A : Type} [MeasurableSpace A]
    (μ : Measure A) (ν : Measure NNReal) [IsProbabilityMeasure ν]
    (rate : ℝ) (hExp : ∀ r : NNReal, ν (Ioi r) = ENNReal.ofReal (Real.exp (-rate*(r:ℝ))))
    (r : A → NNReal) (hr : Measurable r)
    (S : Set A) (hS : MeasurableSet S) (u : NNReal) :
    (μ.prod ν) {z : A × NNReal | z.1 ∈ S ∧ r z.1 + u < z.2} =
    (μ.prod ν) {z : A × NNReal | z.1 ∈ S ∧ r z.1 < z.2} *
      ENNReal.ofReal (Real.exp (-rate*(u:ℝ))) := by
  let F (y : NNReal) : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 + y < z.2}
  have hF (y : NNReal) : MeasurableSet (F y) :=
    (measurable_fst hS).inter (measurableSet_lt (α := NNReal) ((hr.comp measurable_fst).add_const y) measurable_snd)
  have hZ : F 0 = {z : A × NNReal | z.1 ∈ S ∧ r z.1 < z.2} := by
    ext z
    simp [F]
  change (μ.prod ν) (F u) = _
  rw [← hZ,Measure.prod_apply (hF u),Measure.prod_apply (hF 0)]
  let c := ENNReal.ofReal (Real.exp (-rate*(u:ℝ)))
  have he (a : A) : ν (Prod.mk a ⁻¹' F u) = ν (Prod.mk a ⁻¹' F 0) * c := by
    by_cases ha : a ∈ S
    · have hs (v : NNReal) : Prod.mk a ⁻¹' F v = Ioi (r a+v) := by
        ext x
        simp [F,ha]
      rw [hs u,hs 0,add_zero,hExp,hExp]
      have hh : -rate * ((r a+u : NNReal) : ℝ) = -rate*(r a:ℝ) + -rate*(u:ℝ) := by
        rw [NNReal.coe_add,mul_add]
      rw [hh,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · have hs (v : NNReal) : Prod.mk a ⁻¹' F v = ∅ := by
        ext x
        simp [F,ha]
      rw [hs u,hs 0,measure_empty,zero_mul]
  simp_rw [he]
  apply lintegral_mul_const''
  exact (measurable_measure_prodMk_left (ν := ν) (hF 0)).aemeasurable

private theorem exponentialMarkOvershootLawAtMeasurableThresholdV8
    {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure NNReal) [IsProbabilityMeasure ν]
    (rate : ℝ) (hExp : ∀ r : NNReal, ν (Ioi r) = ENNReal.ofReal (Real.exp (-rate*(r:ℝ))))
    (r : A → NNReal) (hr : Measurable r)
    (S : Set A) (hS : MeasurableSet S) :
    let crossed : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 < z.2}
    Measure.map (fun z : A × NNReal => z.2-r z.1) ((μ.prod ν).restrict crossed) =
      ((μ.prod ν) crossed) • ν := by
  dsimp only
  let crossed : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 < z.2}
  let residual (z : A × NNReal) : NNReal := z.2-r z.1
  let M := Measure.map residual ((μ.prod ν).restrict crossed)
  let N := ((μ.prod ν) crossed) • ν
  change M = N
  have hf : Measurable residual :=
    (show Measurable (Prod.snd : A × NNReal → NNReal) from measurable_snd).sub (hr.comp measurable_fst)
  have hc : MeasurableSet crossed := (measurable_fst hS).inter
    (measurableSet_lt (α := NNReal) (hr.comp measurable_fst) measurable_snd)
  have hM : M univ = (μ.prod ν) crossed := by
    rw [show M = Measure.map residual ((μ.prod ν).restrict crossed) from rfl,
      Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have hN : N univ = (μ.prod ν) crossed := by
    simp only [N,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hTail (u : NNReal) : M (Ioi u) = N (Ioi u) := by
    have hpre : residual ⁻¹' Ioi u ∩ crossed =
      {z : A × NNReal | z.1 ∈ S ∧ r z.1 + u < z.2} := by
      ext z
      change (u < z.2-r z.1 ∧ z.1 ∈ S ∧ r z.1 < z.2) ↔ _
      rw [lt_tsub_iff_right,add_comm u]
      constructor
      · rintro ⟨hp,hS',_⟩
        exact ⟨hS',hp⟩
      · rintro ⟨hS',hp⟩
        exact ⟨hp,hS',le_self_add.trans_lt hp⟩
    rw [show M = Measure.map residual ((μ.prod ν).restrict crossed) from rfl,
      Measure.map_apply hf measurableSet_Ioi,Measure.restrict_apply (hf measurableSet_Ioi),hpre]
    have ht := exponentialMarkOvershootAtMeasurableThresholdV8 μ ν rate hExp r hr S hS u
    exact ht.trans (by simp only [N,crossed,Measure.smul_apply,smul_eq_mul,hExp])
  letI : IsFiniteMeasure M := ⟨hM ▸ measure_lt_top (μ.prod ν) crossed⟩
  letI : IsFiniteMeasure N := ⟨hN ▸ measure_lt_top (μ.prod ν) crossed⟩
  apply Measure.ext_of_Iic
  intro u
  rw [← Set.compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top M _),
    measure_compl measurableSet_Ioi (measure_ne_top N _),hM,hN,hTail]

private theorem independentExponentialMarkPastOvershootLawV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Ω → A) (mark : Ω → NNReal)
    (hPast : Measurable past) (hMark : Measurable mark)
    (hInd : Measure.map (fun w => (past w,mark w)) P =
      (Measure.map past P).prod (Measure.map mark P))
    (rate : ℝ) (hExp : ∀ u : NNReal,
      P {w | u < mark w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (r : A → NNReal) (hr : Measurable r) (S : Set A) (hS : MeasurableSet S) :
    let C : Set Ω := {w | past w ∈ S ∧ r (past w) < mark w}
    Measure.map (fun w => mark w - r (past w)) (P.restrict C) =
      (P C) • Measure.map mark P := by
  dsimp only
  let μ := Measure.map past P
  let ν := Measure.map mark P
  let pair (w : Ω) := (past w, mark w)
  let residual (z : A × NNReal) := z.2 - r z.1
  let E : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 < z.2}
  have hp : Measurable pair := hPast.prodMk hMark
  have he : MeasurableSet E := (measurable_fst hS).inter
    (measurableSet_lt (α := NNReal) (hr.comp measurable_fst) measurable_snd)
  have hf : Measurable residual :=
    (show Measurable (Prod.snd : A × NNReal → NNReal) from measurable_snd).sub (hr.comp measurable_fst)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hPast.aemeasurable
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hMark.aemeasurable
  have hν (u : NNReal) : ν (Ioi u) = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))) := by
    rw [show ν = Measure.map mark P from rfl,Measure.map_apply hMark measurableSet_Ioi]; exact hExp u
  have hm : (μ.prod ν) E = P (pair ⁻¹' E) := by
    change Measure.map pair P = μ.prod ν at hInd
    rw [← hInd,Measure.map_apply hp he]
  change Measure.map (residual ∘ pair) (P.restrict (pair ⁻¹' E)) = (P (pair ⁻¹' E)) • ν
  rw [← Measure.map_map hf hp,← Measure.restrict_map hp he,hInd]
  exact (exponentialMarkOvershootLawAtMeasurableThresholdV8 μ ν rate hν r hr S hS).trans
    (congrArg (fun a : ENNReal => a • ν) hm)

private theorem exponentialMarkedCrossingPartitionLawV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Nat → Ω → A) (mark : Nat → Ω → NNReal)
    (hPast : ∀ n, Measurable (past n)) (hMark : ∀ n, Measurable (mark n))
    (hInd : ∀ n, Measure.map (fun w => (past n w,mark n w)) P =
      (Measure.map (past n) P).prod (Measure.map (mark n) P))
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (mark n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < mark n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (r : Nat → A → NNReal) (hr : ∀ n, Measurable (r n))
    (S : Nat → Set A) (hS : ∀ n, MeasurableSet (S n))
    (residual : Ω → NNReal) (hRes : Measurable residual)
    (hDisj : Pairwise (fun n m => Disjoint
      {w | past n w ∈ S n ∧ r n (past n w) < mark n w}
      {w | past m w ∈ S m ∧ r m (past m w) < mark m w}))
    (hEq : ∀ n w, past n w ∈ S n → r n (past n w) < mark n w →
      residual w = mark n w - r n (past n w)) :
    let C (n : Nat) : Set Ω := {w | past n w ∈ S n ∧ r n (past n w) < mark n w}
    Measure.map residual (P.restrict (⋃ n, C n)) = (P (⋃ n, C n)) • ν := by
  dsimp only
  let C (n : Nat) : Set Ω := {w | past n w ∈ S n ∧ r n (past n w) < mark n w}
  change Measure.map residual (P.restrict (⋃ n, C n)) = (P (⋃ n, C n)) • ν
  have hmC (n : Nat) : MeasurableSet (C n) :=
    (hPast n (hS n)).inter (measurableSet_lt (α := NNReal) ((hr n).comp (hPast n)) (hMark n))
  ext T hT
  have hp : MeasurableSet (residual ⁻¹' T) := hRes hT
  rw [Measure.map_apply hRes hT,Measure.restrict_apply hp,Measure.smul_apply,smul_eq_mul]
  rw [Set.inter_iUnion]
  have hd : Pairwise (fun i j => Disjoint (residual ⁻¹' T ∩ C i) (residual ⁻¹' T ∩ C j)) := by
    intro i j hij
    exact (hDisj hij).mono Set.inter_subset_right Set.inter_subset_right
  rw [measure_iUnion hd (fun i => hp.inter (hmC i)),measure_iUnion hDisj hmC,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  let f (w : Ω) := mark n w - r n (past n w)
  have hf : Measurable f := (hMark n).sub ((hr n).comp (hPast n))
  have hL := independentExponentialMarkPastOvershootLawV8 P (past n) (mark n)
    (hPast n) (hMark n) (hInd n) rate (hExp n) (r n) (hr n) (S n) (hS n)
  change Measure.map f (P.restrict (C n)) = P (C n) • Measure.map (mark n) P at hL
  rw [hν n] at hL
  have hEval := congrArg (fun m : Measure NNReal => m T) hL
  change (Measure.map f (P.restrict (C n))) T = (P (C n) • ν) T at hEval
  rw [Measure.map_apply hf hT,Measure.restrict_apply (hf hT),Measure.smul_apply,smul_eq_mul] at hEval
  convert hEval using 2
  ext w
  change (residual w ∈ T ∧ w ∈ C n) ↔ (f w ∈ T ∧ w ∈ C n)
  constructor
  · rintro ⟨hw,hc⟩
    have he : residual w = f w := hEq n w hc.1 hc.2
    exact ⟨he ▸ hw,hc⟩
  · rintro ⟨hw,hc⟩
    have he : residual w = f w := hEq n w hc.1 hc.2
    exact ⟨he.symm ▸ hw,hc⟩

theorem solution
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Nat → Ω → A) (mark : Nat → Ω → NNReal)
    (hPast : ∀ n, Measurable (past n)) (hMark : ∀ n, Measurable (mark n))
    (hInd : ∀ n, Measure.map (fun w => (past n w,mark n w)) P =
      (Measure.map (past n) P).prod (Measure.map (mark n) P))
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (mark n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < mark n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (score : Nat → A → NNReal) (hScore : ∀ n, Measurable (score n))
    (hStep : ∀ n w, score (n+1) (past (n+1) w) = score n (past n w) + mark n w)
    (S : Nat → Set A) (hS : ∀ n, MeasurableSet (S n)) (s : NNReal)
    (residual : Ω → NNReal) (hRes : Measurable residual)
    (hR : ∀ n w, past n w ∈ S n → score n (past n w) ≤ s → s < score (n+1) (past (n+1) w) →
      residual w = score (n+1) (past (n+1) w) - s) :
    let D (n : Nat) : Set Ω :=
      {w | past n w ∈ S n ∧ score n (past n w) ≤ s ∧ s < score (n+1) (past (n+1) w)}
    Measure.map residual (P.restrict (⋃ n, D n)) = (P (⋃ n, D n)) • ν := by
  dsimp only
  let prev (n : Nat) (w : Ω) := score n (past n w)
  let D (n : Nat) : Set Ω := {w | past n w ∈ S n ∧ prev n w ≤ s ∧ s < prev (n+1) w}
  change Measure.map residual (P.restrict (⋃ n, D n)) = (P (⋃ n, D n)) • ν
  let R (n : Nat) (a : A) := s - score n a
  let U (n : Nat) : Set A := S n ∩ {a | score n a ≤ s}
  let C (n : Nat) : Set Ω := {w | past n w ∈ U n ∧ R n (past n w) < mark n w}
  have hU (n : Nat) : MeasurableSet (U n) :=
    (hS n).inter (measurableSet_le (hScore n) measurable_const)
  have hRmeas (n : Nat) : Measurable (R n) :=
    (show Measurable (fun _ : A => s) from measurable_const).sub (hScore n)
  have hMon (w : Ω) : Monotone (fun n => prev n w) := by
    apply monotone_nat_of_le_succ
    intro n
    change prev n w ≤ prev (n+1) w
    rw [show prev (n+1) w = prev n w + mark n w from hStep n w]
    exact le_self_add
  have hCD (n : Nat) : C n = D n := by
    ext w
    change ((past n w ∈ S n ∧ prev n w ≤ s) ∧ s - prev n w < mark n w) ↔
      (past n w ∈ S n ∧ prev n w ≤ s ∧ s < prev (n+1) w)
    rw [show prev (n+1) w = prev n w + mark n w from hStep n w]
    constructor
    · rintro ⟨⟨hs,hp⟩,hm⟩
      exact ⟨hs,hp,by simpa only [add_comm] using (tsub_lt_iff_right hp).mp hm⟩
    · rintro ⟨hs,hp,hm⟩
      exact ⟨⟨hs,hp⟩,(tsub_lt_iff_right hp).mpr (by simpa only [add_comm] using hm)⟩
  have hSep : Pairwise (fun n m => Disjoint (C n) (C m)) := by
    intro n m hnm
    rw [hCD,hCD,Set.disjoint_left]
    intro w hn hm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact (hn.2.2.trans_le ((hMon w (Nat.succ_le_of_lt h)).trans hm.2.1)).false
    · exact (hm.2.2.trans_le ((hMon w (Nat.succ_le_of_lt h)).trans hn.2.1)).false
  have hEq (n : Nat) (w : Ω) (hU' : past n w ∈ U n) (hR' : R n (past n w) < mark n w) :
      residual w = mark n w - R n (past n w) := by
    have hw : w ∈ D n := hCD n ▸ (show w ∈ C n from ⟨hU',hR'⟩)
    rw [hR n w hw.1 hw.2.1 hw.2.2,hStep n w]
    have he : s = R n (past n w) + prev n w := by
      change s = (s-prev n w)+prev n w
      exact (tsub_add_cancel_of_le hw.2.1).symm
    rw [he]
    change prev n w + mark n w - (R n (past n w) + prev n w) =
      mark n w - R n (past n w)
    rw [add_comm (R n (past n w)),add_tsub_add_eq_tsub_left]
  have hh := exponentialMarkedCrossingPartitionLawV8 P past mark hPast hMark hInd ν hν rate hExp
    R hRmeas U hU residual hRes hSep hEq
  change Measure.map residual (P.restrict (⋃ n, C n)) = (P (⋃ n, C n)) • ν at hh
  simpa only [hCD] using hh

