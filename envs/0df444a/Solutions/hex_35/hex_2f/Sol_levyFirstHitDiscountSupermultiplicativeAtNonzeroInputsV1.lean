-- Prove2me | solution 1 for levyFirstHitDiscountSupermultiplicativeAtNonzeroInputsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:44:48.653525+00:00
-- url     : https://prove2.me/submissions/05f40188-2a43-4786-b95a-f41057545cc7

import Mathlib
import Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_09.hex_2e.Thm_strongMarkovJointFiniteTimeAndFuturePathLawV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))
    let h (a : ℝ) := ∫⁻ w, k (Kyprianou.Ch03.firstHittingTime X {a} w) ∂P
    h x * h y ≤ h (x+y) := by
  have extendedNonnegativeRateOneDiscountContinuousV1 :
      Continuous (fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal) : ℝ)))) := by
    classical
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    let g (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
    have hg : Continuous g := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    have hk (s : WithTop NNReal) (hs : s ≠ ⊤) : k s = g (s.untopD 0) := if_neg hs
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto k (𝓝 t) (𝓝 (k t))
    by_cases ht : t = ⊤
    · subst t
      rw [show k ⊤ = 0 from if_pos rfl]
      apply tendsto_order.mpr
      constructor
      · intro y hy
        exact (not_lt_zero hy).elim
      · intro y hy
        have hReal : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
          change Tendsto (ENNReal.ofReal ∘ fun x : ℝ => Real.exp (-x)) atTop (𝓝 0)
          simpa only [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
        obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp hReal).2 y hy)
        let c : NNReal := b.toNNReal
        filter_upwards [((WithTop.tendsto_nhds_top_iff (fun z : WithTop NNReal => z)).mp
          (tendsto_id (x := 𝓝 (⊤ : WithTop NNReal)))) c] with s hs
        by_cases htop : s = ⊤
        · simpa only [k,if_pos htop] using hy
        · rw [hk _ htop]
          obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
          have hc : c < u := WithTop.coe_lt_coe.mp (hu ▸ hs)
          have hcu : (c:ℝ) < (u:ℝ) := hc
          rw [← hu,WithTop.untopD_coe]
          exact hb _ ((Real.le_coe_toNNReal b).trans hcu.le)
    · rw [hk _ ht]
      have he : ∀ᶠ s in 𝓝 t, s ∈ ({⊤} : Set (WithTop NNReal))ᶜ :=
        isClosed_singleton.isOpen_compl.mem_nhds (by exact ht)
      have hl : Tendsto (g ∘ WithTop.untopD (0:NNReal)) (𝓝 t) (𝓝 (g (t.untopD 0))) :=
        (hg.tendsto (t.untopD 0)).comp (WithTop.tendsto_untopD (0:NNReal) ht)
      exact hl.congr' (he.mono (fun s hs => (hk _ hs).symm))

  have separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1
      {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
      (Q : Measure Ω) [IsFiniteMeasure Q] (W : Measure B) [IsFiniteMeasure W]
      (T : Ω → A) (Z : Ω → B)
      (hT : AEMeasurable T Q) (hZ : AEMeasurable Z Q)
      (hLaw : Q.map (fun w => (T w,Z w)) = (Q.map T).prod W)
      (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ w, f (T w) * g (Z w) ∂Q) = (∫⁻ w, f (T w) ∂Q) * (∫⁻ z, g z ∂W) := by
    let k (p : A × B) := f p.1 * g p.2
    have hk : Measurable k := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      _ = ∫⁻ p, k p ∂Q.map (fun w => (T w,Z w)) :=
        (lintegral_map' hk.aemeasurable (hT.prodMk hZ)).symm
      _ = ∫⁻ p, k p ∂(Q.map T).prod W := by rw [hLaw]
      _ = (∫⁻ t, f t ∂Q.map T) * (∫⁻ z, g z ∂W) :=
        lintegral_prod_mul hf.aemeasurable hg.aemeasurable
      _ = _ := by rw [lintegral_map' hf.aemeasurable hT]
  classical
  let τ (a : ℝ) := Kyprianou.Ch03.firstHittingTime X {a}
  let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))
  let K (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
  have hK : Measurable K :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable
  have hk : Measurable k := extendedNonnegativeRateOneDiscountContinuousV1.measurable
  have hkCo (t : NNReal) : k (t:WithTop NNReal) = K t := by
    simp only [k,K,if_neg WithTop.coe_ne_top,WithTop.untopD_coe]
  have hkMono : Antitone k := by
    intro s t ht
    by_cases ht' : t = ⊤
    · simp [k,ht']
    · have hs' := ne_top_of_le_ne_top ht' ht
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hs'
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ht'
      rw [← hu,← hv] at ht ⊢
      rw [hkCo,hkCo]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have huv : u ≤ v := WithTop.coe_le_coe.mp ht
      exact neg_le_neg (by exact_mod_cast huv)
  let S (w : Ω) := (τ x w).untopD 0
  let A := {w | τ x w ≠ ⊤}
  let Q := P.restrict A
  let V (w : Ω) (u : NNReal) := X u w
  let ν := P.map V
  let Z (w : Ω) (u : NNReal) := X (S w+u) w - X (S w) w
  have hV : Measurable V := measurable_pi_lambda _ hm
  have hun (t : WithTop NNReal) (ht : t ≠ ⊤) : t = ((t.untopD 0:NNReal):WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
    simp only [← hu,WithTop.untopD_coe]
  have hstop (z : ℝ) : IsStoppingTime F (τ z) :=
    Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isClosed P F X hX hF {z}
      isClosed_singleton (fun w => (Kyprianou.Ch03.firstEntranceTime X {z} w).untopD 0)
      (fun w => (τ z w).untopD 0)
      (fun w hw => hun _ (bne_iff_ne.mp hw)) (fun w hw => hun _ (bne_iff_ne.mp hw))
  have hA : MeasurableSet A := (hstop x).measurableSet_eq_top.compl
  have hS : Measurable S := (hstop x).measurable'.untopD _
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let Zm (w : Ω) (u : NNReal) := E (V w,S w+u) - E (V w,S w)
  have hZm : Measurable Zm := by
    apply measurable_pi_lambda
    intro u
    exact (hE.comp (hV.prodMk (hS.add measurable_const))).sub (hE.comp (hV.prodMk hS))
  have hZ : AEMeasurable Z Q := by
    refine hZm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae hr] with w hw
    funext u
    change E (V w,S w+u) - E (V w,S w) = Z w u
    rw [hEval (V w) hw,hEval (V w) hw]
  have hLaw : Q.map (fun w => (S w,Z w)) = (Q.map S).prod ν :=
    strongMarkovJointFiniteTimeAndFuturePathLawV1 P F X hX hF (τ x) (hstop x) S hS
      (fun w hw => hun _ hw) hZ hV
  have hZLaw : Q.map Z = (Q.map S) univ • ν := by
    have he := congrArg (Measure.map (Prod.snd : NNReal × (NNReal→ℝ) → (NNReal→ℝ))) hLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hS.aemeasurable.prodMk hZ),
      Measure.map_snd_prod] at he
    exact he
  obtain ⟨T,hT,hDom,hEq⟩ := universalRawPathPositivePointCandidateV1
  let U (f : NNReal → ℝ) := T (y,f)
  have hU : Measurable U := hT.comp (measurable_const.prodMk measurable_id)
  let B (f : NNReal → ℝ) :=
    U f ≠ ⊤ → 0 < (U f).untopD 0 ∧ E (f,(U f).untopD 0) = y
  have hB : MeasurableSet {f | B f} := by
    have H : {f | B f} = {f | U f = ⊤} ∪
        ({f | 0 < (U f).untopD 0} ∩ {f | E (f,(U f).untopD 0) = y}) := by
      ext f; by_cases hf : U f = ⊤ <;> simp [B,hf]
    rw [H]
    exact ((measurableSet_singleton _).preimage hU).union
      ((measurableSet_lt measurable_const (hU.untopD _)).inter
        ((measurableSet_singleton _).preimage (hE.comp (measurable_id.prodMk (hU.untopD _)))))
  have hg : ∀ᵐ f ∂ν, B f := by
    change ∀ᵐ f ∂P.map V, B f
    apply (ae_map_iff hV.aemeasurable hB).mpr
    filter_upwards [hEq P F X hX hF hFC hr y,hr,h0] with w he hw hz hn
    change U (V w) = τ y w at he
    rw [he] at hn ⊢
    have hc := mem_singleton_iff.mp ((positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
      X w {y} isClosed_singleton hw).2 _ (hun _ hn))
    refine ⟨?_,?_⟩
    · by_contra! hh
      have hzero : (τ y w).untopD 0 = 0 := le_antisymm hh zero_le
      rw [hzero,hz] at hc
      exact hy hc.symm
    · rw [hEval (V w) hw _]
      exact hc
  have hgZ : ∀ᵐ w ∂Q, B (Z w) := by
    apply ae_of_ae_map hZ
    rw [hZLaw]
    exact Measure.ae_smul_measure hg _
  have hprod : (∫⁻ w, K (S w) * k (U (Z w)) ∂Q) =
      (∫⁻ w, k (τ x w) ∂P) * (∫⁻ w, k (τ y w) ∂P) := by
    rw [separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1 Q ν S Z
      hS.aemeasurable hZ hLaw K (fun f => k (U f)) hK (hk.comp hU)]
    congr 1
    · rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro w
      by_cases ht : τ x w = ⊤
      · rw [indicator_of_notMem (show w ∉ A from fun h => h ht)]
        exact (if_pos ht).symm
      · rw [indicator_of_mem (show w ∈ A from ht)]
        exact (if_neg ht).symm
    · have hm : Measurable (fun f => k (U f)) := hk.comp hU
      rw [show ν = P.map V from rfl,lintegral_map hm hV]
      apply lintegral_congr_ae
      filter_upwards [hEq P F X hX hF hFC hr y] with w hw
      exact congrArg k hw
  change (∫⁻ w, k (τ x w) ∂P) * (∫⁻ w, k (τ y w) ∂P) ≤ (∫⁻ w, k (τ (x+y) w) ∂P)
  rw [← hprod]
  refine le_trans (b := ∫⁻ w, k (τ (x+y) w) ∂Q) (lintegral_mono_ae ?_)
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  filter_upwards [hgZ,ae_restrict_of_ae hr,ae_restrict_mem hA] with w hg hw ha
  change K (S w) * k (U (Z w)) ≤ k (τ (x+y) w)
  by_cases hh : U (Z w) = ⊤
  · simp [k,hh,B]
  · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hh
    have h0v : 0 < v := by simpa only [← hv,WithTop.untopD_coe] using (hg hh).1
    have hrc : ∀ t, ContinuousWithinAt (Z w) (Ici t) t := by
      intro t
      have hmap : MapsTo (fun u : NNReal => S w+u) (Ici t) (Ici (S w+t)) := by
        intro u hu; change t ≤ u at hu
        change S w+t ≤ S w+u
        exact add_le_add_right hu _
      exact ((hw (S w+t)).comp ((continuous_const.add continuous_id).continuousWithinAt) hmap).sub
        continuousWithinAt_const
    have hvE : Z w v = y := by simpa only [← hv,WithTop.untopD_coe,hEval (Z w) hrc] using (hg hh).2
    have hxE : X (S w) w = x := mem_singleton_iff.mp
      ((positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
        X w {x} isClosed_singleton hw).2 _ (hun _ ha))
    have hxy : X (S w+v) w = x+y := by dsimp [Z] at hvE; linarith
    have htime := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
      X w {x+y} isClosed_singleton hw).1 (S w+v) (by positivity) (mem_singleton_iff.mpr hxy)
    have heK : K (S w) * K v = K (S w+v) := by
      dsimp [K]
      rw [neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [← hv,hkCo,heK,← hkCo]
    exact hkMono htime
