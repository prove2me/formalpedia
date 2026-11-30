-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.driverMarginalsToSameSpaceCP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:44:37.107845+00:00
-- url     : https://prove2.me/submissions/9a07ee1b-5821-4a16-9799-6deffc891c3e

import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_cc.hex_e4.Thm_Kyprianou_Ch06_WorkerA_driverIsSourceLevyProcess
import Theorems.hex_a3.hex_a3.Thm_Kyprianou_Ch06_WorkerA_driverChronologicalPathSelectors
import Theorems.hex_2f.hex_d6.Thm_Kyprianou_Ch06_WorkerA_driverExplicitCountMarkLaws
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_74.hex_4a.Thm_levy_foundations_compoundDriverFirstArrivalPos
import Theorems.hex_5d.hex_38.Thm_Kyprianou_Ch01_jumpCountLocalRightConstOfRegularArrival
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Measurability of counts of arbitrary measurable arrival coordinates. -/
theorem rawCountMeasurable {S : Type} [MeasurableSpace S]
    (T : Nat → S → Real) (hT : ∀ k, Measurable (T k)) (u : Real) :
    Measurable (fun w => LevyFoundations.jumpCount (fun k => T k w) u) := by
  let τ : Nat → S → Real := fun k => match k with
    | 0 => T 0
    | k+1 => fun w => T (k+1) w - T k w
  have hτ (k : Nat) : Measurable (τ k) := by
    cases k with
    | zero => exact hT 0
    | succ k => exact (hT (k+1)).sub (hT k)
  have heq (w : S) (k : Nat) : LevyFoundations.arrival τ k w = T k w := by
    induction k with
    | zero => simp [LevyFoundations.arrival,τ]
    | succ k ih =>
      change (∑ j ∈ Finset.range (k+2), τ j w) = T (k+1) w
      rw [Finset.sum_range_succ]
      change LevyFoundations.arrival τ k w + (T (k+1) w - T k w) = _
      rw [ih]; ring
  simpa only [heq] using AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public τ hτ u
/-- Transfer driver count and mark laws by measurable path selectors, then use
right continuity to extend the reconstructed representation from rational times. -/
theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real)
    (hr : 0 < r) (hF : F {0} = 0)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hm : ∀ t : NNReal, P.map (X t) =
      Q.map (LevyFoundations.compoundPoisson 0 tau Y (t : Real))) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  classical
  let Path := NNReal → Real
  let Z : NNReal → Lambda → Real := fun t => LevyFoundations.compoundPoisson 0 tau Y (t : Real)
  have hZ := Kyprianou.Ch06.WorkerA.driverIsSourceLevyProcess Q r F tau Y hr hd
  let f : Omega → Path := fun w t => X t w
  let g : Lambda → Path := fun w t => Z t w
  have hf : Measurable f := measurable_pi_lambda _ hX.1
  have hg : Measurable g := measurable_pi_lambda _ hZ.1
  have hpath : P.map f = Q.map g :=
    Kyprianou.Ch06.Bridges.realSourceWholePathLawEq P Q X Z hX hZ hm
  have transfer (E : Set Path) (hE : MeasurableSet E) (B : Set Lambda)
      (he : g ⁻¹' E =ᵐ[Q] B) : P (f ⁻¹' E) = Q B := by
    rw [← Measure.map_apply hf hE, hpath, Measure.map_apply hg hE, measure_congr he]
  have transferAE (E : Set Path) (hE : MeasurableSet E)
      (he : ∀ᵐ w ∂Q, g w ∈ E) : ∀ᵐ w ∂P, f w ∈ E := by
    have h := (ae_map_iff hg.aemeasurable hE).mpr he
    rw [← hpath] at h
    exact (ae_map_iff hf.aemeasurable hE).mp h
  obtain ⟨A,M,hA,hM,hsel⟩ :=
    Kyprianou.Ch06.WorkerA.driverChronologicalPathSelectors Q r F tau Y hr hd hF
  let C (t : NNReal) (p : Path) := LevyFoundations.jumpCount
    (fun k => (A k p : Real)) (t : Real)
  have hC (t : NNReal) : Measurable (C t) :=
    rawCountMeasurable (fun k p => (A k p : Real))
      (fun k => NNReal.continuous_coe.measurable.comp (hA k)) (t : Real)
  let NQ (t : NNReal) (w : Lambda) := LevyFoundations.jumpCount
    (fun k => LevyFoundations.arrival tau k w) (t : Real)
  have hrec : ∀ᵐ w ∂Q, (∀ t : NNReal, C t (g w) = NQ t w) ∧
      (∀ k : Nat, M k (g w) = Y k w) ∧
      StrictMono (fun k => A k (g w)) ∧
      (∀ n : Nat, ∃ k : Nat, (n : NNReal) ≤ A k (g w)) := by
    filter_upwards [hsel,levy_foundations_compoundDriverArrivalStrictMono hd hr,
      levy_foundations_compoundDriverArrivalDiverges hd hr,
      levy_foundations_compoundDriverFirstArrivalPos hd hr] with w hs hT hdiv h0
    have htime (k : Nat) : (A k (g w) : Real) = LevyFoundations.arrival tau k w := by
      rw [(hs k).1]
      exact Real.coe_toNNReal _ (h0.le.trans (hT.monotone (Nat.zero_le k)))
    refine ⟨?_,fun k => (hs k).2,?_,?_⟩
    · intro t; change LevyFoundations.jumpCount (fun k => (A k (g w) : Real)) (t : Real) = _
      simp only [htime]
      rfl
    · intro i j hij; exact NNReal.coe_lt_coe.mp (by rw [htime,htime]; exact hT hij)
    · intro n; obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_atTop.mp hdiv) (n : Real))
      refine ⟨k,NNReal.coe_le_coe.mp ?_⟩
      rw [htime]
      exact_mod_cast hk k le_rfl
  let N (t : NNReal) (w : Omega) := C t (f w)
  let V (k : Nat) (w : Omega) := M k (f w)
  have hN (t : NNReal) : Measurable (N t) := (hC t).comp hf
  have hV (k : Nat) : Measurable (V k) := (hM k).comp hf
  obtain ⟨_,hCount,hMarkLaw,hMarkInd,hCountStat,hCountInd,hCross⟩ :=
    Kyprianou.Ch06.WorkerA.driverExplicitCountMarkLaws Q r F tau Y hr hd
  have countTransfer (t : NNReal) (n : Nat) :
      P {w | N t w = n} = Q {w | NQ t w = n} := by
    apply transfer {p | C t p = n} (hC t (measurableSet_singleton n))
    filter_upwards [hrec] with w hw
    apply propext; change (C t (g w) = n) ↔ NQ t w = n
    rw [hw.1 t]
  have markTransfer (k : Nat) :
      P.map (V k) = Q.map (Y k) := by
    calc
      _ = (P.map f).map (M k) := (Measure.map_map (hM k) hf).symm
      _ = (Q.map g).map (M k) := by rw [hpath]
      _ = Q.map (M k ∘ g) := Measure.map_map (hM k) hg
      _ = _ := Measure.map_congr (by
        filter_upwards [hrec] with w hw
        exact hw.2.1 k)
  have rectMeas {E : Type} [MeasurableSpace E] (m : Nat)
      (D : Fin m → Path → E) (B : Fin m → Set E)
      (hD : ∀ i, Measurable (D i)) (hB : ∀ i, MeasurableSet (B i)) :
      MeasurableSet {p : Path | ∀ i : Fin m, D i p ∈ B i} := by
    rw [show {p : Path | ∀ i : Fin m, D i p ∈ B i} = ⋂ i : Fin m, D i ⁻¹' B i by
      ext p; simp]
    exact MeasurableSet.iInter fun i => hD i (hB i)
  have markRect (m : Nat) (B : Fin m → Set Real) (hB : ∀ i, MeasurableSet (B i)) :
      P {w | ∀ i : Fin m, V i w ∈ B i} = Q {w | ∀ i : Fin m, Y i w ∈ B i} := by
    apply transfer _ (rectMeas m (fun i => M i.val) B (fun i => hM i.val) hB)
    filter_upwards [hrec] with w hw
    apply propext; change (∀ i : Fin m, M i (g w) ∈ B i) ↔ ∀ i : Fin m, Y i w ∈ B i
    simp only [hw.2.1]
  have markSingle (i : Nat) (B : Set Real) (hB : MeasurableSet B) :
      P {w | V i w ∈ B} = Q {w | Y i w ∈ B} := by
    have h := congrArg (fun m : Measure Real => m B) (markTransfer i)
    rwa [Measure.map_apply (hV i) hB, Measure.map_apply (hd.measurable_mark i) hB] at h
  have countIncTransfer (s t : NNReal) (B : Set Nat) (hB : MeasurableSet B) :
      P {w | N t w - N s w ∈ B} = Q {w | NQ t w - NQ s w ∈ B} := by
    apply transfer {p | C t p - C s p ∈ B} (((hC t).sub (hC s)) hB)
    filter_upwards [hrec] with w hw
    apply propext; change (C t (g w) - C s (g w) ∈ B) ↔ NQ t w - NQ s w ∈ B
    rw [hw.1 t,hw.1 s]
  have countRect (k : Nat) (times : Fin (k+1) → NNReal)
      (B : Fin k → Set Nat) (hB : ∀ i, MeasurableSet (B i)) :
      P {w | ∀ i : Fin k, N (times i.succ) w - N (times i.castSucc) w ∈ B i} =
        Q {w | ∀ i : Fin k, NQ (times i.succ) w - NQ (times i.castSucc) w ∈ B i} := by
    apply transfer _ (rectMeas k (fun i p => C (times i.succ) p - C (times i.castSucc) p)
      B (fun i => (hC _).sub (hC _)) hB)
    filter_upwards [hrec] with w hw
    apply propext; change (∀ i : Fin k, C (times i.succ) (g w) - C (times i.castSucc) (g w) ∈ B i) ↔
      ∀ i : Fin k, NQ (times i.succ) w - NQ (times i.castSucc) w ∈ B i
    simp only [hw.1]
  have countVector (k : Nat) (times : Fin k → NNReal) (counts : Fin k → Nat) :
      P {w | ∀ j : Fin k, N (times j) w = counts j} =
        Q {w | ∀ j : Fin k, NQ (times j) w = counts j} := by
    apply transfer _ (rectMeas k (fun j => C (times j)) (fun j => {counts j})
      (fun _ => hC _) (fun _ => measurableSet_singleton _))
    filter_upwards [hrec] with w hw
    apply propext; change (∀ j : Fin k, C (times j) (g w) = counts j) ↔
      ∀ j : Fin k, NQ (times j) w = counts j
    simp only [hw.1]
  have crossTransfer (k m : Nat) (times : Fin k → NNReal) (counts : Fin k → Nat)
      (B : Fin m → Set Real) (hB : ∀ i, MeasurableSet (B i)) :
      P {w | (∀ j : Fin k, N (times j) w = counts j) ∧ (∀ i : Fin m, V i w ∈ B i)} =
        Q {w | (∀ j : Fin k, NQ (times j) w = counts j) ∧ (∀ i : Fin m, Y i w ∈ B i)} := by
    have h1 := rectMeas k (fun j => C (times j)) (fun j => {counts j})
      (fun _ => hC _) (fun _ => measurableSet_singleton _)
    have h2 := rectMeas m (fun i => M i.val) B (fun i => hM i.val) hB
    apply transfer _ (h1.inter h2)
    filter_upwards [hrec] with w hw
    apply propext; change ((∀ j : Fin k, C (times j) (g w) = counts j) ∧
        (∀ i : Fin m, M i (g w) ∈ B i)) ↔
      ((∀ j : Fin k, NQ (times j) w = counts j) ∧ (∀ i : Fin m, Y i w ∈ B i))
    simp only [hw.1,hw.2.1]
  have hGood : ∀ᵐ w ∂P, StrictMono (fun k => A k (f w)) ∧
      (∀ n : Nat, ∃ k : Nat, (n : NNReal) ≤ A k (f w)) := by
    let G : Set Path := {p | StrictMono (fun k => A k p) ∧
      ∀ n : Nat, ∃ k : Nat, (n : NNReal) ≤ A k p}
    have h1 : MeasurableSet {p : Path | StrictMono (fun k => A k p)} := by
      rw [show {p : Path | StrictMono (fun k => A k p)} =
        ⋂ i : Nat, ⋂ j : Nat, ⋂ (_ : i < j), {p | A i p < A j p} by
        ext p; simp [StrictMono, Set.mem_ofPred_eq] <;> rfl]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (hA i) (hA j)
    have h2 : MeasurableSet {p : Path | ∀ n : Nat, ∃ k : Nat, (n : NNReal) ≤ A k p} := by
      rw [show {p : Path | ∀ n : Nat, ∃ k : Nat, (n : NNReal) ≤ A k p} =
        ⋂ n : Nat, ⋃ k : Nat, {p | (n : NNReal) ≤ A k p} by ext p; simp [Set.mem_ofPred_eq] <;> rfl]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
        measurableSet_le measurable_const (hA k)
    apply transferAE G (h1.inter h2)
    filter_upwards [hrec] with w hw
    exact hw.2.2
  let R (t : NNReal) (p : Path) := ∑ i ∈ Finset.range (C t p), M i p
  have hR (t : NNReal) : Measurable (R t) := by
    let S (z : Path × Nat) := ∑ i ∈ Finset.range z.2, M i z.1
    have hS : Measurable S := measurable_from_prod_countable_left
      (fun n => by
        change Measurable (fun p : Path => ∑ i ∈ Finset.range n, M i p)
        exact Finset.measurable_sum _ (fun i _ => hM i))
    exact hS.comp (measurable_id.prodMk (hC t))
  have hRat (q : ℚ≥0) : ∀ᵐ w ∂P, X (q : NNReal) w = R (q : NNReal) (f w) := by
    let E : Set Path := {p | p (q : NNReal) = R (q : NNReal) p}
    apply transferAE E (measurableSet_eq_fun (measurable_pi_apply _) (hR _))
    filter_upwards [hrec] with w hw
    change Z (q : NNReal) w = ∑ i ∈ Finset.range (C (q : NNReal) (g w)), M i (g w)
    rw [hw.1]
    simp only [hw.2.1]
    simp [Z,NQ,LevyFoundations.compoundPoisson,LevyFoundations.piecewisePath]
  have hsum : ∀ᵐ w ∂P, ∀ t : NNReal, X t w = ∑ i ∈ Finset.range (N t w), V i w := by
    filter_upwards [hGood,ae_all_iff.mpr hRat,hX.2.2.2.2] with w hw hrats hc
    let T : Nat → Real := fun k => (A k (f w) : Real)
    have hmono : StrictMono T := fun i j hij => NNReal.coe_lt_coe.mpr (hw.1 hij)
    have hdiv : Tendsto T atTop atTop := by
      apply tendsto_atTop.mpr
      intro b; obtain ⟨n,hn⟩ := exists_nat_gt b
      obtain ⟨k,hk⟩ := hw.2 n
      exact eventually_atTop.mpr ⟨k, fun j hj => hn.le.trans
        ((show (n : Real) ≤ T k from by exact_mod_cast hk).trans (hmono.monotone hj))⟩
    have hRC (t : NNReal) : ContinuousWithinAt (fun u => R u (f w)) (Ici t) t := by
      obtain ⟨c,hc',hcount⟩ :=
        Kyprianou.Ch01.jumpCountLocalRightConstOfRegularArrival T hmono hdiv t
      have heq : EqOn (fun u => R u (f w)) (fun _ => R t (f w)) (Ico t c) := by
        intro u hu; change (∑ i ∈ Finset.range (LevyFoundations.jumpCount T (u : Real)), M i (f w)) = _
        rw [show LevyFoundations.jumpCount T (u : Real) = C t (f w) from hcount u hu]
      have hmem : Ico t c ∈ 𝓝[Ici t] t := by
        rw [← Set.Ici_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hc')
      exact continuousWithinAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun u hu => heq hu) (heq (Set.left_mem_Ico.mpr hc'))
    intro t; change X t w = R t (f w)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hpos : 0 < R t (f w) - X t w := sub_pos.mpr h
      obtain ⟨q,_,_,hq⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun u => R u (f w) - X u w) t (t+1) (by simp) hpos ((hRC t).sub (hc t).1)
      simpa [hrats q] using hq
    · have hpos : 0 < X t w - R t (f w) := sub_pos.mpr h
      obtain ⟨q,_,_,hq⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun u => X u w - R u (f w)) t (t+1) (by simp) hpos ((hc t).1.sub (hRC t))
      simpa [hrats q] using hq
  right; refine ⟨r,N,V,hr,hN,hV,?_,hsum,?_,?_,?_,?_,?_⟩
  · intro t n; exact (countTransfer t n).trans (hCount t n)
  · intro i j; rw [markTransfer,markTransfer,hMarkLaw]
  · intro m B hB; rw [markRect m B hB,hMarkInd m B hB]
    exact Finset.prod_congr rfl fun i _ => (markSingle i (B i) (hB i)).symm
  · intro s t n; exact (countIncTransfer s (s+t) {n} (measurableSet_singleton n)).trans (hCountStat s t n)
  · intro k times ht B hB
    rw [countRect k times B hB,hCountInd k times ht B hB]
    exact Finset.prod_congr rfl fun i _ =>
      (countIncTransfer (times i.castSucc) (times i.succ) (B i) (hB i)).symm
  · intro k m times counts B hB; rw [crossTransfer k m times counts B hB,hCross k m times counts B hB,
      countVector k times counts,markRect m B hB]
