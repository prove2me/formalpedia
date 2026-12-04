-- Prove2me | solution 1 for realSourcePositivePointHittingLocusAdditiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:56:05.379541+00:00
-- url     : https://prove2.me/submissions/b5393756-522c-4982-b61f-84a806dc6533

import Mathlib
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (x y : ℝ)
    (hx : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})
    (hy : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = y}) :
    0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x+y} := by
  have delayedTranslatedOpenSetHasJointVersionV1
      {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ)
      (hm : ∀ t, Measurable (X t)) (d : NNReal) (O : Set ℝ) (hO : IsOpen O) :
      ∃ E : ℝ × Ω → WithTop NNReal, Measurable E ∧
        ∀ (x : ℝ) (w : Ω),
          (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) →
          E (x,w) = sInf {u : WithTop NNReal | ∃ t : NNReal,
            d ≤ t ∧ X t w - x ∈ O ∧ u = (t : WithTop NNReal)} := by
    classical
    let Q (q : ℚ) (z : ℝ × Ω) : WithTop NNReal :=
      if d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal z.2 - z.1 ∈ O then
        ((q:ℝ).toNNReal : WithTop NNReal) else ⊤
    have hQ (q : ℚ) : Measurable (Q q) := by
      by_cases hq : d ≤ (q:ℝ).toNNReal
      · simp only [Q,hq,true_and]
        have h : MeasurableSet {z : ℝ × Ω | X (q:ℝ).toNNReal z.2 - z.1 ∈ O} := by
          exact hO.measurableSet.preimage (((hm _).comp measurable_snd).sub measurable_fst)
        exact Measurable.ite h measurable_const measurable_const
      · simp only [Q,hq,false_and,if_false]
        exact measurable_const
    refine ⟨fun z => ⨅ q, Q q z,Measurable.iInf hQ,?_⟩
    intro x w hw
    let T : WithTop NNReal := ⨅ q, Q q (x,w)
    change T = sInf _
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      by_contra! hbad
      have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T := by
        by_cases he : T = ⊤
        · exact ⟨t+1, by simp, by rw [he]; exact WithTop.coe_lt_top _⟩
        · lift T to NNReal using he with z hz
          obtain ⟨b,htb,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
          exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
      obtain ⟨b,htb,hbT⟩ := hB
      have hGood : ∀ᶠ u in nhdsWithin t (Ici t), X u w - x ∈ O :=
        ((hw t).sub continuousWithinAt_const).tendsto (hO.mem_nhds htx)
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
      have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
      have hmid : (t : ℝ) < min ((t : ℝ) + δ) (b : ℝ) :=
        lt_min (by linarith) htbr
      obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
      let u := Real.toNNReal (q : ℝ)
      have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
      have hut : t < u := by exact_mod_cast (show (t : ℝ) < (u : ℝ) by rw [hu]; exact hqt)
      have hdist : dist u t < δ := by
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith [min_le_left ((t : ℝ)+δ) (b : ℝ)]
      have hux : X u w - x ∈ O := hBall ⟨hdist,hut.le⟩
      have hub : u < b := by
        exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
      have hle : T ≤ (u : WithTop NNReal) := by
        calc
          T ≤ Q q (x,w) := iInf_le _ _
          _ = (u : WithTop NNReal) := by
            change (if d ≤ u ∧ X u w - x ∈ O then (u : WithTop NNReal) else ⊤) = _
            rw [if_pos ⟨ht.trans hut.le,hux⟩]
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
    · apply le_iInf
      intro q
      by_cases hq : d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal w - x ∈ O
      · simp only [Q,hq,if_true]
        apply sInf_le
        exact ⟨_,hq.1,hq.2,rfl⟩
      · simp only [Q,hq,if_false]
        exact le_top



  have translatedThickeningMembershipV1 (K : Set ℝ) (x z d : ℝ) :
      z ∈ Metric.thickening d {y | y - x ∈ K} ↔ z - x ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y-x,hy,by rwa [Real.dist_eq,show z-x-(y-x)=z-y by ring,← Real.dist_eq]⟩
    · rintro ⟨y,hy,hd⟩
      refine ⟨y+x,?_,?_⟩
      · change y+x-x ∈ K
        simpa using hy
      · rwa [Real.dist_eq,show z-(y+x)=z-x-y by ring,← Real.dist_eq]


  have positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (B : Set ℝ) (hB : IsClosed B)
      (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
      (∀ t : NNReal, 0 < t → X t w ∈ B →
        Kyprianou.Ch03.firstHittingTime X B w ≤ (t : WithTop NNReal)) ∧
      (∀ s : NNReal, Kyprianou.Ch03.firstHittingTime X B w = (s:WithTop NNReal) → X s w ∈ B) := by
    let S := {t : NNReal | 0 < t ∧ X t w ∈ B}
    have hS : BddBelow S := ⟨0,fun _ _ => zero_le⟩
    change (∀ t : NNReal, 0 < t → X t w ∈ B →
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) ≤ t) ∧ _
    refine ⟨?_,?_⟩
    · intro t ht htB
      exact sInf_le ⟨t,⟨ht,htB⟩,rfl⟩
    · intro t hn
      change sInf ((fun z : NNReal => (z : WithTop NNReal)) '' S) = t at hn
      have hne : S.Nonempty := by
        by_contra! he
        exact WithTop.coe_ne_top (by simpa only [he, image_empty, sInf_empty] using hn.symm)
      rw [← WithTop.coe_sInf' hne hS,WithTop.coe_inj] at hn
      have hcl : t ∈ closure S := hn ▸ csInf_mem_closure hne hS
      have hsub : S ⊆ Ici t := by
        intro u hu
        exact hn ▸ csInf_le hS hu
      have hc := ((hX t).mono hsub).mem_closure hcl (show MapsTo (fun u => X u w) S B from fun u hu => hu.2)
      rwa [hB.closure_eq] at hc


  have universalRawPathPositivePointContactTestV1 :
      ∃ J : ℝ → (NNReal → ℝ) → Prop, MeasurableSet {xf : ℝ × (NNReal → ℝ) | J xf.1 xf.2} ∧
        (∀ (x : ℝ) (f : NNReal → ℝ),
          (∀ t, ContinuousWithinAt f (Ici t) t) → J x f → ∃ t : NNReal, 0 < t ∧ f t = x) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
          (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
          (X : NNReal → Ω → ℝ)
          (hX : IsLevyProcess X P)
          (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
          (h0 : ∀ᵐ w ∂P, X 0 w = 0)
          (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
          (x : ℝ), x ≠ 0 →
            ∀ᵐ w ∂P, J x (fun u => X u w) ↔ ∃ t : NNReal, 0 < t ∧ X t w = x := by
    let A := NNReal → ℝ
    let U (t : NNReal) (f : A) := f t
    have hU : ∀ t, Measurable (U t) := fun t => measurable_pi_apply t
    have hJE := fun m n : ℕ => delayedTranslatedOpenSetHasJointVersionV1 U hU
      (1/((m:NNReal)+1)) (Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ)) Metric.isOpen_thickening
    choose E hE hE' using hJE
    let T (xf : ℝ × A) : WithTop NNReal := ⨅ m, ⨆ n, E m n xf
    have hT : Measurable T := Measurable.iInf (fun m => Measurable.iSup (hE m))
    let S (xf : ℝ × A) : NNReal := (T xf).untopD 0
    have hS : Measurable S := hT.untopD _
    obtain ⟨V,hV,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let J (x : ℝ) (f : A) := 0 < S (x,f) ∧ V (f,S (x,f)) = x
    have hJ : MeasurableSet {xf : ℝ × A | J xf.1 xf.2} := by
      have hJ' : {xf : ℝ × A | J xf.1 xf.2} =
          {xf | 0 < S xf} ∩ {xf | V (xf.2,S xf) = xf.1} := by
        ext p
        cases p
        rfl
      rw [hJ']
      exact (measurableSet_lt measurable_const hS).inter
        (measurableSet_eq_fun (hV.comp (measurable_snd.prodMk hS)) measurable_fst)
    refine ⟨J,hJ,?_,?_⟩
    · intro x f hf h
      exact ⟨S (x,f),h.1,(hEval f hf _).symm.trans h.2⟩
    · intro Ω inst P instP instQ F X hX hF hFC h0 hr x hx
      have ha := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF {x}
        isClosed_singleton (fun j n => Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hFC
          (1 / ((j:NNReal)+1)) _ Metric.isOpen_thickening)
      filter_upwards [hr,ha,h0] with w hw htime hz
      have heT : T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by
        rw [htime]
        unfold T
        congr with j
        congr with n
        rw [hE' j n x (fun u => X u w) hw]
        congr 1
        apply Set.ext
        intro s
        have he (z : ℝ) : z-x ∈ Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ) ↔
            z ∈ Metric.thickening (1/((n:ℝ)+1)) {x} := by
          rw [← translatedThickeningMembershipV1 _ x z _]
          have he' : {u : ℝ | u-x ∈ ({0}:Set ℝ)} = {x} := by
            apply Set.ext
            intro u
            change u-x = 0 ↔ u = x
            exact sub_eq_zero
          rw [he']
        constructor
        · rintro ⟨t,ht,hz',rfl⟩
          exact ⟨t,⟨ht,(he _).mp hz'⟩,rfl⟩
        · rintro ⟨t,⟨ht,hz'⟩,rfl⟩
          exact ⟨t,ht,(he _).mpr hz',rfl⟩
      constructor
      · intro hj
        exact ⟨S (x,fun u => X u w),hj.1,(hEval _ hw _).symm.trans hj.2⟩
      · rintro ⟨t,ht,hEq⟩
        have hgeo := positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1 X w {x}
          isClosed_singleton hw
        have hfin : Kyprianou.Ch03.firstHittingTime X {x} w ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top (hgeo.1 t ht (mem_singleton_iff.mpr hEq))
        obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hS' : S (x,fun u => X u w) = s := by
          simp only [S,heT,← hs,WithTop.untopD_coe]
        have hsC := mem_singleton_iff.mp (hgeo.2 s hs.symm)
        have hspos : 0 < s := by
          by_contra! h0s
          have he : s = 0 := le_antisymm h0s zero_le
          rw [he,hz] at hsC
          exact hx hsC.symm
        exact ⟨hS'.symm ▸ hspos,by rw [hS',hEval _ hw]; exact hsC⟩

  have stoppedTimeFutureJointLawOfCumulativeRectanglesV1
      {Y : Type} [MeasurableSpace Y] (U : Measure (NNReal × Y)) [IsFiniteMeasure U]
      (W : Measure Y) [IsFiniteMeasure W]
      (h : ∀ (t : NNReal) (B : Set Y), MeasurableSet B →
        U (Iic t ×ˢ B) = U (Iic t ×ˢ univ) * W B) :
      U = (U.map Prod.fst).prod W := by
    apply Measure.ext_prod
    intro A B hA hB
    let L := (U.restrict (Prod.snd ⁻¹' B)).map Prod.fst
    let R := W B • U.map Prod.fst
    have he (S : Set NNReal) (hS : MeasurableSet S) : L S = U (S ×ˢ B) := by
      rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS)]
      rfl
    have he' (S : Set NNReal) (hS : MeasurableSet S) : R S = U (S ×ˢ univ) * W B := by
      simp only [R, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hS]
      rw [mul_comm]
      congr 2
      ext p
      simp
    have hLR : L = R := by
      have hcover : ⋃ n : ℕ, Iic ((n:ℕ):NNReal) = univ := by
        apply iUnion_Iic_of_not_bddAbove_range
        rintro ⟨r,hr⟩
        obtain ⟨n,hn⟩ := exists_nat_gt r
        exact hn.not_ge (hr ⟨n,rfl⟩)
      refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun n : ℕ => Iic (n:NNReal))
        (by rw [← borel_eq_generateFrom_Iic NNReal]; exact BorelSpace.measurable_eq) isPiSystem_Iic hcover (fun n => ⟨(n:NNReal),rfl⟩)
        (fun n => measure_ne_top _ _) ?_
      rintro _ ⟨t,rfl⟩
      rw [he _ measurableSet_Iic,he' _ measurableSet_Iic]
      exact h _ _ hB
    calc
      _ = L A := (he _ hA).symm
      _ = R A := congrArg (fun m : Measure NNReal => m A) hLR
      _ = _ := by
        rw [he' _ hA,Measure.prod_prod, Measure.map_apply measurable_fst hA]
        congr 2
        ext p
        simp

  have strongMarkovJointFiniteTimeAndFuturePathLawV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
      (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
      (S : Ω → NNReal) (hS : Measurable S)
      (hSτ : ∀ w, τ w ≠ ⊤ → τ w = (S w : WithTop NNReal))
      (hShift : AEMeasurable (fun w u => X (S w + u) w - X (S w) w)
        (P.restrict {w | τ w ≠ ⊤}))
      (hOrig : Measurable (fun w u => X u w)) :
      (P.restrict {w | τ w ≠ ⊤}).map (fun w => (S w, fun u => X (S w+u) w-X (S w) w)) =
        ((P.restrict {w | τ w ≠ ⊤}).map S).prod (P.map (fun w u => X u w)) := by
    let Q := P.restrict {w | τ w ≠ ⊤}
    let Z (w : Ω) := fun u => X (S w+u) w-X (S w) w
    let W := P.map (fun w u => X u w)
    let U := Q.map (fun w => (S w,Z w))
    have hU : AEMeasurable (fun w => (S w,Z w)) Q := hS.aemeasurable.prodMk hShift
    letI : IsFiniteMeasure U := Measure.isFiniteMeasure_map Q _
    letI : IsFiniteMeasure W := Measure.isFiniteMeasure_map P _
    have hfin : MeasurableSet {w | τ w ≠ ⊤} := (hτ.measurableSet_eq_top).compl
    have hπ : U.map Prod.fst = Q.map S := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hU]
      rfl
    change U = (Q.map S).prod W
    rw [← hπ]
    apply stoppedTimeFutureJointLawOfCumulativeRectanglesV1
    intro t B hB
    let D := {w | τ w ≤ (t : WithTop NNReal)}
    let I : Ω → ℝ := D.indicator (fun _ => 1)
    have hD : MeasurableSet D := F.le t _ (hτ t)
    have hI : Measurable I := measurable_const.indicator hD
    have hI1 : I ⁻¹' {1} = D := by
      ext w
      by_cases hw : w ∈ D
      · simp [I,indicator_of_mem hw,hw]
      · simp [I,indicator_of_notMem hw,hw]
    have ha : ∀ s : NNReal, MeasurableSet[F s]
        (D ∩ {w | τ w ≤ (s : WithTop NNReal)}) := by
      intro s
      have he : D ∩ {w | τ w ≤ (s : WithTop NNReal)} =
          {w | τ w ≤ ((min t s : NNReal) : WithTop NNReal)} := by
        ext w
        simp only [D,mem_inter_iff,mem_setOf_eq,WithTop.coe_min,le_min_iff]
      rw [he]
      exact F.mono (min_le_right t s) _ (hτ (min t s))
    have hSM := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F X hX hF τ hτ S (fun w hw => hSτ w (bne_iff_ne.mp hw)) D ha
    rw [show {w : Ω | τ w != ⊤} = {w | τ w ≠ ⊤} from Set.ext (fun w => bne_iff_ne)] at hSM
    change Q.map (fun w => (I w,Z w)) = (Q.map I).prod W at hSM
    have hComp : ∀ᵐ w ∂Q, (S w ≤ t) ↔ w ∈ D := by
      filter_upwards [ae_restrict_mem hfin] with w hw
      change S w ≤ t ↔ τ w ≤ (t:WithTop NNReal)
      rw [hSτ w hw,WithTop.coe_le_coe]
    have hComp' (B' : Set (NNReal → ℝ)) (hB' : MeasurableSet B') :
        U (Iic t ×ˢ B') = Q (D ∩ Z ⁻¹' B') := by
      rw [show U = Q.map (fun w => (S w,Z w)) from rfl,
        Measure.map_apply_of_aemeasurable hU (measurableSet_Iic.prod hB')]
      apply measure_congr
      filter_upwards [hComp] with w hw
      apply propext
      change (S w ≤ t ∧ Z w ∈ B') ↔ (w ∈ D ∧ Z w ∈ B')
      exact and_congr_left' hw
    have hRect : Q (D ∩ Z ⁻¹' B) = Q D * W B := by
      have htest := congrArg (fun m : Measure (ℝ × (NNReal → ℝ)) => m ({1} ×ˢ B)) hSM
      rw [Measure.map_apply_of_aemeasurable (hI.aemeasurable.prodMk hShift)
          ((measurableSet_singleton 1).prod hB),
        Measure.prod_prod, Measure.map_apply hI (measurableSet_singleton 1), hI1] at htest
      convert htest using 2
      ext w
      change (w ∈ D ∧ Z w ∈ B) ↔ (I w = 1 ∧ Z w ∈ B)
      exact and_congr_left' (by rw [← hI1]; rfl)
    rw [hComp' B hB,hComp' univ MeasurableSet.univ,preimage_univ,inter_univ]
    exact hRect

  have levyPositivePointHittingLocusAdditiveOnCompleteNormalizedSampleV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ)
      (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
      (h0 : ∀ᵐ w ∂P, X 0 w = 0)
      (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (x y : ℝ)
      (hx : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})
      (hy : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = y}) :
      0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x+y} := by
    classical
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    obtain ⟨J,hJ,hGood,hEq⟩ := universalRawPathPositivePointContactTestV1
    let Y (w : Ω) (u : NNReal) := X u w
    have hmY : Measurable Y := measurable_pi_lambda _ hm
    let K : Set (NNReal → ℝ) := {f | J y f}
    have hK : MeasurableSet K := hJ.preimage (measurable_const.prodMk measurable_id)
    let W := P.map Y
    have hwK : 0 < W K := by
      rw [show W = P.map Y from rfl, Measure.map_apply hmY hK]
      have he : Y ⁻¹' K =ᵐ[P] {w | ∃ t : NNReal, 0 < t ∧ X t w = y} := by
        filter_upwards [hEq P F X hX hF hFC h0 hr y hy0] with w hw
        exact propext hw
      rw [measure_congr he]
      exact hy
    let τ := Kyprianou.Ch03.firstHittingTime X {x}
    let τe := Kyprianou.Ch03.firstEntranceTime X {x}
    let S (w : Ω) := (τ w).untopD 0
    let A := {w | τ w ≠ ⊤}
    let Q := P.restrict A
    have hunt (t : WithTop NNReal) (h : t ≠ ⊤) : t = ((t.untopD 0 : NNReal) : WithTop NNReal) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp h
      simp only [← hs,WithTop.untopD_coe]
    have hstop := Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isClosed P F X hX hF {x}
      isClosed_singleton (fun w => (τe w).untopD 0) S
      (fun w hw => hunt _ (bne_iff_ne.mp hw)) (fun w hw => hunt _ (bne_iff_ne.mp hw))
    have hA : MeasurableSet A := hstop.measurableSet_eq_top.compl
    have hS : Measurable S := hstop.measurable'.untopD _
    have hApos : 0 < P A := by
      apply hx.trans_le
      apply measure_mono
      rintro w ⟨t,ht,hT⟩
      change τ w ≠ ⊤
      apply ne_top_of_le_ne_top WithTop.coe_ne_top
      unfold τ Kyprianou.Ch03.firstHittingTime
      exact sInf_le ⟨t,⟨ht,mem_singleton_iff.mpr hT⟩,rfl⟩
    let Z (w : Ω) (u : NNReal) := X (S w+u) w-X (S w) w
    obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Zm (w : Ω) (u : NNReal) := E (Y w,S w+u) - E (Y w,S w)
    have hZm : Measurable Zm := by
      apply measurable_pi_lambda
      intro u
      exact (hE.comp (hmY.prodMk (hS.add measurable_const))).sub (hE.comp (hmY.prodMk hS))
    have hZ : AEMeasurable Z Q := by
      refine hZm.aemeasurable.congr ?_
      filter_upwards [ae_restrict_of_ae hr] with w hw
      funext u
      change E (Y w,S w+u) - E (Y w,S w) = Z w u
      rw [hEval (Y w) hw,hEval (Y w) hw]
    have hLaw := strongMarkovJointFiniteTimeAndFuturePathLawV1 P F X hX hF τ hstop S hS
      (fun w hw => hunt _ hw) hZ hmY
    change Q.map (fun w => (S w,Z w)) = (Q.map S).prod W at hLaw
    have hpos : 0 < Q (Z ⁻¹' K) := by
      have h := congrArg (fun μ : Measure (NNReal × (NNReal → ℝ)) => μ (univ ×ˢ K)) hLaw
      rw [Measure.map_apply_of_aemeasurable (hS.aemeasurable.prodMk hZ)
        (MeasurableSet.univ.prod hK),Measure.prod_prod,Measure.map_apply hS MeasurableSet.univ,
        preimage_univ,show Q univ = P A from Measure.restrict_apply_univ A] at h
      have he : (fun w => (S w,Z w)) ⁻¹' univ ×ˢ K = Z ⁻¹' K := by ext w; simp
      rw [he] at h
      rw [h]
      exact ENNReal.mul_pos hApos.ne' hwK.ne'
    apply hpos.trans_le
    apply (measure_mono_ae ?_).trans (Measure.restrict_le_self (s := A) _)
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem hA] with w hw ha hK'
    have hcap := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1 X w {x}
      isClosed_singleton hw).2 (S w) (hunt _ ha)
    have hcap' : X (S w) w = x := mem_singleton_iff.mp hcap
    have hrc : ∀ t, ContinuousWithinAt (Z w) (Ici t) t := by
      intro t
      have hmap : MapsTo (fun u : NNReal => S w + u) (Ici t) (Ici (S w+t)) := by
        intro u hu; change t ≤ u at hu
        change S w+t ≤ S w+u
        exact add_le_add_right hu _
      exact ((hw (S w+t)).comp ((continuous_const.add continuous_id).continuousWithinAt) hmap).sub
        continuousWithinAt_const
    obtain ⟨t,ht,he⟩ := hGood y (Z w) hrc hK'
    exact ⟨S w+t,by positivity,by dsimp [Z] at he; linarith⟩

  have realLevyProcessPullsBackAlongMeasurePreservingV1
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


  classical
  let Q := P.completion
  let Ωc := NullMeasurableSpace Ω P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Ω := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
  have hY : IsLevyProcess Y Q := Kyprianou.Ch06.Bridges.realLevySourceToPublished Q Xc hXc
  obtain ⟨F,hF,hRC,_⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation Q Xc hXc
  have he := Kyprianou.Ch06.Bridges.genericZeroNormalisation Q Xc hXc.2.1
  have hm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hXc.1 t]
  have hr : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hXc.2.2.2.2,he] with w hp hw t
    rw [show (fun u => Y u w) = (fun u => Xc u w) from funext hw]
    exact (hp t).1
  have hzero : ∀ᵐ w ∂Q, Y 0 w = 0 := Eventually.of_forall (by intro w; simp [Y])
  have hP (x : ℝ) : Q {w : Ωc | ∃ t : NNReal, 0 < t ∧ Y t w = x} =
      P {w : Ω | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
    have hP' : {w : Ωc | ∃ t : NNReal, 0 < t ∧ Y t w = x} =
        {w : Ωc | ∃ t : NNReal, 0 < t ∧ Xc t w = x} := by
      apply Set.ext; intro w
      constructor
      · rintro ⟨t,ht,hw⟩
        exact ⟨t,ht,by simpa only [Y,if_neg ht.ne'] using hw⟩
      · rintro ⟨t,ht,hw⟩
        exact ⟨t,ht,by simpa only [Y,if_neg ht.ne'] using hw⟩
    rw [hP']
    rfl
  rw [← hP (x+y)]
  exact levyPositivePointHittingLocusAdditiveOnCompleteNormalizedSampleV1 Q F Y hY hm hF hRC
    hzero hr x y ((hP x).symm ▸ hx) ((hP y).symm ▸ hy)
