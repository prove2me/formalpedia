-- Prove2me | solution 1 for ContrastiveUnsupervised.k_negative_samples_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T12:49:55.099056+00:00
-- url     : https://prove2.me/submissions/dee22603-ba67-45cd-8c1f-39bc2c328ebc

import Mathlib
import Definitions.hex_1a.hex_43.Def_ContrastiveUnsupervised_Basic

open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

theorem _root_.solution :
    ∃ K c' : ℝ, 0 < c' ∧
      ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d : ℕ}
      (D : C → Measure X) (ρ : C → ℝ), IsLatentClassModel D ρ →
      ∀ (k : ℕ), 1 ≤ k → tauK ρ k < 1 →
      ∀ (pT : Finset C → C → ℝ), IsTaskDistFamily pT →
      ∀ (hinge : Bool) (R : ℝ), 0 < R →
      ∀ (F : Set (X → Rep d)), (∀ f ∈ F, IsBoundedRep f R) → IsPointwiseSeparable F →
      ∀ (M : ℕ), 1 ≤ M →
      ∀ (fhat : (Fin M → X × X × (Fin k → X)) → X → Rep d),
        (∀ S, fhat S ∈ F ∧ ∀ f ∈ F, empUnsupLoss hinge k (fhat S) S ≤ empUnsupLoss hinge k f S) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        sampleMeasure D ρ k M {S | ¬ ∀ f ∈ F,
            weightedTaskMeanSupLoss (stdLoss hinge) D ρ k pT (fhat S) ≤
              (1 - tauAll ρ k) / (1 - tauK ρ k) * unsupLossNeq hinge D ρ k f +
                c' * k * (collisionProb ρ / (1 - tauK ρ k)) * intraclassDeviation D ρ f +
                1 / (1 - tauK ρ k) * genError K R k M (rademacherAvg F S) δ} ≤
          ENNReal.ofReal δ := by
  classical
  have transfer {W Lhat Lf N B V G τ τ' c : ℝ}
      (hτ : τ < 1) (lower : (1-τ)*W + B ≤ Lhat)
      (erm : Lhat ≤ Lf + G) (upper : Lf ≤ (1-τ')*N + B + c*V) :
      W ≤ (1-τ')/(1-τ)*N + c/(1-τ)*V + 1/(1-τ)*G := by
    apply le_of_mul_le_mul_left (a := 1-τ) _ (sub_pos.mpr hτ)
    have e : (1-τ)*((1-τ')/(1-τ)*N + c/(1-τ)*V + 1/(1-τ)*G) =
        (1-τ')*N + c*V + G := by field_simp [(sub_pos.mpr hτ).ne']
    rw [e]
    linarith only [lower,erm,upper]
  refine ⟨512,2*(1+1/Real.log 2),by positivity,?_⟩
  intro X _ C _ d D ρ hm k hk hτ pT hp hinge R hR F hF hsep M hM fhat hopt δ hδ hδ'
  apply (measure_mono ?_).trans (empirical D ρ hm k hk hinge R hR F hF hsep M hM fhat hopt δ hδ hδ')
  intro S hs he
  apply hs
  intro f hf
  have H := transfer hτ (lowerPopulation D ρ hm pT hp (fhat S) R (hF _ (hopt S).1) hinge hτ)
    (he f hf) (upperPopulation D ρ hm f R (hF f hf) hinge hk hτ)
  convert H using 1 <;> ring
where
  lowerPopulation : ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
      {k d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ)
      (pT : Finset C → C → ℝ) (hp : IsTaskDistFamily pT)
      (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (hinge : Bool) (hk : tauK ρ k < 1),
      (1-tauK ρ k) * weightedTaskMeanSupLoss (stdLoss hinge) D ρ k pT f +
        (∑' p : C × (Fin k → C), (ρ p.1 * tupleWeight ρ p.2) * stdLoss hinge (collisionIdx p.1 p.2) (fun _ => 0)) ≤ unsupLoss hinge D ρ k f := by
    classical
    as_aux_lemma =>
      have hweight {C : Type v} (pT : Finset C → C → ℝ) (hp : IsTaskDistFamily pT)
          (T : Finset C) (hT : T.Nonempty) (q : C → ℝ) (hq : ∀ c ∈ T, 0 ≤ q c)
          (L : C → ℝ) (hL : ∀ c ∈ T, 0 ≤ L c) :
          (T.inf' hT q / pMax T (pT T)) * (∑ c ∈ T, pT T c * L c)
            ≤ ∑ c ∈ T, q c * L c := by
        obtain ⟨hn,hs⟩ := hp T hT
        have hm (c) (hc : c ∈ T) : pT T c ≤ pMax T (pT T) := by
          simpa only [pMax,dif_pos hT] using Finset.le_sup' (pT T) hc
        have hpos : 0 < pMax T (pT T) := by
          by_contra! hh
          have hz := Finset.sum_nonpos (s := T) (fun c hc => (hm c hc).trans hh)
          linarith
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro c hc
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hL c hc)
        calc
          _ ≤ (T.inf' hT q / pMax T (pT T)) * pMax T (pT T) :=
            mul_le_mul_of_nonneg_left (hm c hc) (div_nonneg (Finset.le_inf' hT q hq) hpos.le)
          _ = _ := div_mul_cancel₀ _ hpos.ne'
          _ ≤ _ := Finset.inf'_le q hc
      have hlog {ι : Type} (s : Finset ι) (v : ι → ℝ) :
          logisticLoss s v - logisticLoss s (fun _ => 0) ≤
            (∑ i ∈ s, |v i|) / Real.log 2 := by
        let A := ∑ i ∈ s, |v i|
        have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
        have he : 1 ≤ Real.exp A := Real.one_le_exp hA
        have hs : (∑ i ∈ s, Real.exp (-v i)) ≤ ∑ _i ∈ s, Real.exp A := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) hi))
        have hb : 1 + (∑ i ∈ s, Real.exp (-v i)) ≤ (1 + (s.card : ℝ)) * Real.exp A := by
          simpa [add_mul] using add_le_add he hs
        have hp : 0 < 1 + (∑ i ∈ s, Real.exp (-v i)) := by positivity
        have h := Real.log_le_log hp hb
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
        simp only [logisticLoss, neg_zero, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Real.logb]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
      have sumTupleProduct {C : Type v} (k : ℕ)
          (w : Fin k → C → ℝ) (a : Fin k → ℝ) (hw : ∀ i, HasSum (w i) (a i)) :
          HasSum (fun y : Fin k → C => ∏ i, w i (y i)) (∏ i, a i) := by
        induction k with
        | zero => simpa using (hasSum_fintype (fun _ : Fin 0 → C => (1 : ℝ)))
        | succ k ih =>
          have ht := ih (fun i => w i.succ) (fun i => a i.succ) (fun i => hw i.succ)
          let tail (y : Fin k → C) : ℝ := ∏ i, w i.succ (y i)
          change HasSum tail _ at ht
          have hs : Summable (fun z : C × (Fin k → C) => w 0 z.1 * tail z.2) := by
            apply summable_mul_of_summable_norm (f := w 0) (g := tail)
            · exact (hw 0).summable.norm
            · exact ht.summable.norm
          have hp := (hw 0).mul ht hs
          apply (Fin.consEquiv (fun _ : Fin (k+1) => C)).hasSum_iff.mp
          simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv, tail] using hp
      have complementMass {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c)
          (hr : HasSum ρ 1) (k : ℕ) (E : C → (Fin k → C) → Prop) :
          tupleProb ρ k (fun c y => ¬ E c y) + tupleProb ρ k E = 1 := by
        have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
          simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hr)
        let mass (c : C) (y : Fin k → C) := ρ c * tupleWeight ρ y
        have hm (c) : HasSum (mass c) (ρ c) := by simpa [mass] using ht.mul_left (ρ c)
        have hp (c y) : 0 ≤ mass c y := mul_nonneg (hn _) (Finset.prod_nonneg fun i _ => hn _)
        let A (c : C) (y : Fin k → C) := if E c y then mass c y else 0
        let B (c : C) (y : Fin k → C) := if ¬ E c y then mass c y else 0
        have hb (c y) : 0 ≤ B c y ∧ B c y ≤ mass c y := by by_cases h : E c y <;> simp [B,h,hp]
        have ha (c y) : 0 ≤ A c y ∧ A c y ≤ mass c y := by by_cases h : E c y <;> simp [A,h,hp]
        have sb (c) := Summable.of_nonneg_of_le (fun y => (hb c y).1) (fun y => (hb c y).2) (hm c).summable
        have sa (c) := Summable.of_nonneg_of_le (fun y => (ha c y).1) (fun y => (ha c y).2) (hm c).summable
        have H (c) : (∑' y, B c y) + (∑' y, A c y) = ρ c := by
          rw [← (sb c).tsum_add (sa c), ← (hm c).tsum_eq]
          exact tsum_congr fun y => by by_cases h : E c y <;> simp [B,A,h]
        have SB := Summable.of_nonneg_of_le (fun c => tsum_nonneg fun y => (hb c y).1)
          (fun c => ((sb c).tsum_le_tsum (fun y => (hb c y).2) (hm c).summable).trans_eq (hm c).tsum_eq) hr.summable
        have SA := Summable.of_nonneg_of_le (fun c => tsum_nonneg fun y => (ha c y).1)
          (fun c => ((sa c).tsum_le_tsum (fun y => (ha c y).2) (hm c).summable).trans_eq (hm c).tsum_eq) hr.summable
        have hB : tupleProb ρ k (fun c y => ¬ E c y) = ∑' c, ∑' y, B c y := by
          unfold tupleProb
          apply tsum_congr
          intro c
          apply tsum_congr
          intro y
          by_cases h : E c y <;> simp [h, B, mass]
        rw [hB]
        change (∑' c, ∑' y, B c y) + (∑' c, ∑' y, A c y) = 1
        rw [← SB.tsum_add SA]
        exact (tsum_congr H).trans hr.tsum_eq
      have logSupportingPlane {ι : Type} (s : Finset ι) (m v : ι → ℝ) :
          (∑ i ∈ s, Real.exp (-m i) * (m i - v i)) ≤
            (1 + ∑ i ∈ s, Real.exp (-m i)) *
              (Real.log (1 + ∑ i ∈ s, Real.exp (-v i)) -
               Real.log (1 + ∑ i ∈ s, Real.exp (-m i))) := by
        let Z (u : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-u i)
        have hZ (u) : 0 < Z u := by dsimp [Z]; positivity
        let b := Real.log (Z v) - Real.log (Z m)
        have hscale : Real.exp (-b) * Z v = Z m := by
          dsimp [b]
          rw [neg_sub, Real.exp_sub, Real.exp_log (hZ m), Real.exp_log (hZ v)]
          exact div_mul_cancel₀ _ (hZ v).ne'
        have h (i) : Real.exp (-m i) * (m i - v i - b + 1) ≤
            Real.exp (-b) * Real.exp (-v i) := by
          refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have H := Finset.sum_le_sum (s := s) fun i _ => h i
        have hd (i) : Real.exp (-m i) * (m i - v i - b + 1) =
            Real.exp (-m i) * (m i - v i) - Real.exp (-m i) * b + Real.exp (-m i) := by ring
        simp_rw [hd] at H
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum] at H
        change Real.exp (-b) * (1 + ∑ i ∈ s, Real.exp (-v i)) =
          1 + ∑ i ∈ s, Real.exp (-m i) at hscale
        change _ ≤ (1 + ∑ i ∈ s, Real.exp (-m i)) * b
        nlinarith only [H,hscale,Real.add_one_le_exp (-b)]
      have logisticJensen {Y : Type u} [MeasurableSpace Y] (μ : Measure Y)
          [IsProbabilityMeasure μ] {ι : Type} (s : Finset ι) (v : Y → ι → ℝ)
          (hv : ∀ i ∈ s, Integrable (fun y => v y i) μ)
          (hL : Integrable (fun y => Real.log (1 + ∑ i ∈ s, Real.exp (-v y i))) μ) :
          logisticLoss s (fun i => ∫ y, v y i ∂μ) ≤ ∫ y, logisticLoss s (v y) ∂μ := by
        let m (i : ι) := ∫ y, v y i ∂μ
        let Z := 1 + ∑ i ∈ s, Real.exp (-m i)
        let L (y : Y) := Real.log (1 + ∑ i ∈ s, Real.exp (-v y i))
        let a (i : ι) (y : Y) := Real.exp (-m i) * (m i - v y i)
        have ha (i) (hi : i ∈ s) : Integrable (a i) μ :=
          ((integrable_const (m i)).sub (hv i hi)).const_mul _
        have hz (i) (hi : i ∈ s) : ∫ y, a i y ∂μ = 0 := by
          dsimp [a]
          rw [integral_const_mul, integral_sub (integrable_const _) (hv i hi)]
          simp [m]
        have h := integral_mono (integrable_finsetSum s ha)
          ((hL.sub (integrable_const (Real.log Z))).const_mul Z)
          (fun y => logSupportingPlane s m (v y))
        change (∫ y, ∑ i ∈ s, a i y ∂μ) ≤ ∫ y, Z * (L y - Real.log Z) ∂μ at h
        rw [integral_finsetSum s ha, Finset.sum_eq_zero hz, integral_const_mul,
          integral_sub hL (integrable_const _), integral_const, probReal_univ, one_smul] at h
        have hZ : 0 < Z := by dsimp [Z]; positivity
        have hlog := sub_nonneg.mp (nonneg_of_mul_nonneg_right h hZ)
        change Real.log Z / Real.log 2 ≤ ∫ y, L y / Real.log 2 ∂μ
        rw [integral_div]
        exact div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num))
      have hingeJensen {Y : Type u} [MeasurableSpace Y] (μ : Measure Y)
          [IsProbabilityMeasure μ] {ι : Type} (s : Finset ι) (v : Y → ι → ℝ)
          (hv : ∀ i ∈ s, Integrable (fun y => v y i) μ)
          (hL : Integrable (fun y => hingeLoss s (v y)) μ) :
          hingeLoss s (fun i => ∫ y, v y i ∂μ) ≤ ∫ y, hingeLoss s (v y) ∂μ := by
        by_cases hs : s.Nonempty
        · rw [hingeLoss, dif_pos hs]
          apply max_le
          · exact integral_nonneg fun y => by simp [hingeLoss,hs]
          · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' hs (fun i => -(∫ y, v y i ∂μ))
            rw [he]
            have h := integral_mono ((integrable_const (1 : ℝ)).add (hv j hj).neg) hL
              (fun y => (add_le_add (le_refl (1 : ℝ)) (Finset.le_sup' (fun i => -v y i) hj)).trans
                (by simpa [hingeLoss,hs] using le_max_right (0 : ℝ) (1 + s.sup' hs (fun i => -v y i))))
            change (∫ y, 1 + -(v y j) ∂μ) ≤ _ at h
            have heq : (∫ y, 1 + -(v y j) ∂μ) =
                (∫ _ : Y, (1 : ℝ) ∂μ) + (∫ y, -(v y j) ∂μ) :=
              integral_add (f := fun _ : Y => (1 : ℝ)) (g := fun y => -(v y j))
                (integrable_const _) (hv j hj).neg
            rw [heq, integral_neg, integral_const, probReal_univ, one_smul] at h
            exact h
        · simp [hingeLoss,hs]
      have multiclassLipschitz {ι : Type} (s : Finset ι) (u v : ι → ℝ)
          (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, |u i - v i| ≤ r) (hinge : Bool) :
          |stdLoss hinge s u - stdLoss hinge s v| ≤ (1 + 1 / Real.log 2) * r := by
        have oneSide (a b : ι → ℝ) (hab : ∀ i ∈ s, a i - b i ≤ r) :
            stdLoss hinge s b - stdLoss hinge s a ≤ (1 + 1 / Real.log 2) * r := by
          have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          cases hinge
          · let Z (g : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-g i)
            have hZ : 0 < Z b := by dsimp [Z]; positivity
            have H := logSupportingPlane s b a
            have hs : -(∑ i ∈ s, Real.exp (-b i) * r) ≤ ∑ i ∈ s, Real.exp (-b i) * (b i - a i) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_le_sum fun i hi => by
                rw [← mul_neg]
                exact mul_le_mul_of_nonneg_left (by linarith only [hab i hi]) (Real.exp_pos _).le
            rw [← Finset.sum_mul] at hs
            have hlog : Real.log (Z b) - Real.log (Z a) ≤ r := by
              apply le_of_mul_le_mul_left (a := Z b) _ hZ
              change _ ≤ (1 + ∑ i ∈ s, Real.exp (-b i)) * r
              dsimp [Z]
              nlinarith only [hs.trans H, hr]
            change Real.log (Z b) / Real.log 2 - Real.log (Z a) / Real.log 2 ≤ _
            rw [← sub_div]
            refine (div_le_div_of_nonneg_right hlog hl2.le).trans ?_
            rw [add_mul, one_mul, one_div, div_eq_mul_inv, mul_comm r]
            linarith
          · change hingeLoss s b - hingeLoss s a ≤ _
            have hh : hingeLoss s b ≤ hingeLoss s a + r := by
              by_cases hs : s.Nonempty
              · simp only [hingeLoss,dif_pos hs]
                apply max_le
                · positivity
                · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs (fun j => -b j)
                  rw [he]
                  linarith only [hab i hi, Finset.le_sup' (fun j => -a j) hi,
                    le_max_right (0 : ℝ) (1 + s.sup' hs (fun j => -a j))]
              · simpa [hingeLoss,hs] using hr
            have : 0 ≤ 1 / Real.log 2 * r := by positivity
            rw [add_mul,one_mul]
            linarith
        exact abs_sub_le_iff.mpr ⟨oneSide v u (fun i hi => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h i hi))),
          oneSide u v (fun i hi => (le_abs_self _).trans (h i hi))⟩
      have enProductMass {C : Type v} (k : ℕ) (w : Fin k → C → ENNReal) :
          (∑' y : Fin k → C, ∏ i, w i (y i)) = ∏ i, ∑' c, w i c := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← (Fin.consEquiv (fun _ : Fin (k+1) => C)).tsum_eq
            (fun y => ∏ i, w i (y i)), Fin.prod_univ_succ]
          simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [ENNReal.tsum_prod (f := fun (c : C) (z : Fin k → C) => w 0 c * ∏ i, w i.succ (z i))]
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right, ih]
      have tupleMixture {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
          (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ) (k : ℕ) :
          tupleMeasure D ρ k = Measure.sum (fun p : C × (Fin k → C) =>
            ENNReal.ofReal (ρ p.1) • ENNReal.ofReal (tupleWeight ρ p.2) •
              classTupleMeasure D k p.1 p.2) := by
        letI : ∀ c, IsProbabilityMeasure (D c) := hm.1
        have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hm.2.1 hm.2.2.summable, hm.2.2.tsum_eq]
          simp
        letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
          simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
        have hneg : Measure.pi (fun _ : Fin k => negMeasure D ρ) =
            Measure.sum (fun y : Fin k → C => ENNReal.ofReal (tupleWeight ρ y) •
              Measure.pi (fun i => D (y i))) := by
          apply Measure.pi_eq
          intro s hs
          rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
          simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, tupleWeight,
            ENNReal.ofReal_prod_of_nonneg (fun i _ => hm.2.1 _), ← Finset.prod_mul_distrib]
          rw [enProductMass k (fun i c => ENNReal.ofReal (ρ c) * D c (s i))]
          apply Finset.prod_congr rfl
          intro i _
          simp [negMeasure,Measure.sum_apply _ (hs i),Measure.smul_apply]
        unfold tupleMeasure simMeasure
        rw [hneg, Measure.prod_sum]
        simp_rw [Measure.prod_smul_left, Measure.prod_smul_right,
          Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable,
          Measure.map_smul, Measure.prodAssoc_prod]
        rfl
      have distinctLoss {C : Type v} {k : ℕ} (c : C) (y : Fin k → C)
          (hn : collisionIdx c y = ∅) (v : C → ℝ) (hinge : Bool) :
          stdLoss hinge ((tupleClasses c y).erase c) v ≤
            stdLoss hinge Finset.univ (fun i => v (y i)) := by
        have hy (i : Fin k) : y i ≠ c := by
          intro h
          have hi : i ∈ collisionIdx c y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          simpa [hn] using hi
        have he : (tupleClasses c y).erase c = Finset.univ.image y := by
          apply Finset.erase_insert
          simpa using fun (i : Fin k) => hy i
        rw [he]
        cases hinge
        · change Real.log _ / Real.log 2 ≤ Real.log _ / Real.log 2
          apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le))
          apply add_le_add_right
          exact Finset.sum_image_le_of_nonneg (fun a _ => (Real.exp_pos (-v a)).le)
        · by_cases hs : (Finset.univ : Finset (Fin k)).Nonempty
          · simp only [stdLoss, if_true, hingeLoss, dif_pos hs, dif_pos (hs.image y), Finset.sup'_image]
            <;> rfl
          · simp [Finset.not_nonempty_iff_eq_empty.mp hs, stdLoss, hingeLoss]
      have conditionalScore {X : Type u} [MeasurableSpace X] {C : Type v} {k d : ℕ}
          (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)] (c : C) (y : Fin k → C)
          (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (x : X) (i : Fin k) :
          let μ := (D c).prod (Measure.pi fun j => D (y j))
          let s := fun z : X × (Fin k → X) => contrastScores f (x,z) i
          Integrable s μ ∧ (∫ z, s z ∂μ) =
            inner ℝ (classMean D f c) (f x) - inner ℝ (classMean D f (y i)) (f x) := by
        dsimp only
        let μ := (D c).prod (Measure.pi fun j => D (y j))
        have marginal (l : C) (p : X × (Fin k → X) → X) (hp : MeasurePreserving p μ (D l)) :
            Integrable (fun z => f (p z)) μ ∧ (∫ z, f (p z) ∂μ) = classMean D f l := by
          refine ⟨Integrable.of_bound (hf.1.comp hp.measurable).aestronglyMeasurable R
            (ae_of_all _ fun z => hf.2 _), ?_⟩
          rw [← integral_map hp.measurable.aemeasurable hf.1.aestronglyMeasurable, hp.map_eq]
          rfl
        have hp := marginal c Prod.fst measurePreserving_fst
        have hn := marginal (y i) (Function.eval i ∘ Prod.snd)
          ((measurePreserving_eval (fun j => D (y j)) i).comp measurePreserving_snd)
        have hsub : Integrable (fun z : X × (Fin k → X) => f z.1 - f ((Function.eval i ∘ Prod.snd) z)) μ := hp.1.sub hn.1
        refine ⟨hsub.const_inner (f x), ?_⟩
        change (∫ z, inner ℝ (f x) (f z.1 - f ((Function.eval i ∘ Prod.snd) z)) ∂μ) = _
        rw [integral_inner (𝕜 := ℝ) hsub (f x), integral_sub hp.1 hn.1, hp.2, hn.2,
          inner_sub_right, real_inner_comm (f x) (classMean D f c),
          real_inner_comm (f x) (classMean D f (y i))]
      have conditionalJensen {X : Type u} [MeasurableSpace X] {C : Type v} {k d : ℕ}
          (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)] (c : C) (y : Fin k → C)
          (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (x : X) (s : Finset (Fin k)) (hinge : Bool) :
          let μ := (D c).prod (Measure.pi fun j => D (y j))
          let v := fun z : X × (Fin k → X) => contrastScores f (x,z)
          Integrable (fun z => stdLoss hinge s (v z)) μ →
            stdLoss hinge s (fun i => inner ℝ (classMean D f c) (f x) -
              inner ℝ (classMean D f (y i)) (f x)) ≤ ∫ z, stdLoss hinge s (v z) ∂μ := by
        intro μ v hL
        have hs (i : Fin k) := conditionalScore D c y f R hf x i
        have he : (fun i => inner ℝ (classMean D f c) (f x) - inner ℝ (classMean D f (y i)) (f x)) =
            fun i => ∫ z, v z i ∂μ := funext fun i => (hs i).2.symm
        rw [he]
        cases hinge
        · apply logisticJensen μ s v (fun i _ => (hs i).1)
          have h := hL.mul_const (Real.log 2)
          simpa only [stdLoss, Bool.false_eq_true, if_false, logisticLoss, Real.logb,
            div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] using h
        · exact hingeJensen μ s v (fun i _ => (hs i).1) hL
      have lossIntegrable {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
          {ι : Type} (s : Finset ι) (v : Y → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
          (hm : ∀ i ∈ s, Measurable fun z => v z i)
          (hb : ∀ z i, i ∈ s → |v z i| ≤ B) (hinge : Bool) :
          Integrable (fun z => stdLoss hinge s (v z)) μ := by
        have hmeas : Measurable (fun z => stdLoss hinge s (v z)) := by
          cases hinge
          · change Measurable (fun z => Real.log (1 + ∑ i ∈ s, Real.exp (-v z i)) / Real.log 2)
            exact (measurable_const.add (Finset.measurable_sum s fun i hi => (hm i hi).neg.exp)).log.div_const _
          · by_cases hs : s.Nonempty
            · simp only [stdLoss, if_true, hingeLoss, dif_pos hs]
              apply measurable_const.max
              apply measurable_const.add
              have e : (fun z => s.sup' hs (fun i => -v z i)) = s.sup' hs (fun i z => -v z i) :=
                funext fun z => (Finset.sup'_apply hs (fun i z => -v z i) z).symm
              rw [e]
              exact
                (Finset.measurable_sup' hs (f := fun i z => -(v z i)) fun i hi => (hm i hi).neg)
            · simpa only [stdLoss, if_true, hingeLoss, dif_neg hs] using (measurable_const (a := (0:ℝ)) : Measurable (fun _ : Y => (0:ℝ)))
        apply Integrable.of_bound hmeas.aestronglyMeasurable
          ((1 + 1 / Real.log 2)*B + |stdLoss hinge s (fun _ => 0)|)
        apply ae_of_all
        intro z
        rw [Real.norm_eq_abs]
        have h := multiclassLipschitz s (v z) (fun _ => 0) B hB (by simpa only [sub_zero] using hb z) hinge
        let a := stdLoss hinge s (v z)
        let b := stdLoss hinge s (fun _ => 0)
        calc
          |a| = |(a - b) + b| := by rw [sub_add_cancel]
          _ ≤ |a - b| + |b| := abs_add_le _ _
          _ ≤ _ := add_le_add_left h _
      have maskLoss {ι : Type} (s t : Finset ι) (h : s ⊆ t) (v : ι → ℝ) (hinge : Bool) :
          stdLoss hinge s v ≤ stdLoss hinge t v := by
        cases hinge
        · change Real.log _ / Real.log 2 ≤ Real.log _ / Real.log 2
          apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le))
          exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (Real.exp_pos _).le)) _
        · by_cases hs : s.Nonempty
          · have ht := hs.mono h
            simp only [stdLoss, if_true, hingeLoss, dif_pos hs, dif_pos ht]
            exact max_le_max_left _ (add_le_add_right (Finset.sup'_le _ _ fun i hi => Finset.le_sup' (fun j => -v j) (h hi)) _)
          · simp only [stdLoss, if_true, hingeLoss, dif_neg hs]
            split <;> simp
      have scoreIntegralLower {X : Type u} [MeasurableSpace X] {C : Type v} {k d : ℕ}
          (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)] (c : C) (y : Fin k → C)
          (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (s : Finset (Fin k)) (hinge : Bool) :
          (∫ x, stdLoss hinge s (fun i => inner ℝ (classMean D f c) (f x) -
              inner ℝ (classMean D f (y i)) (f x)) ∂D c) ≤ condUnsupLoss hinge D k f c y s := by
        let μ := (D c).prod (Measure.pi fun j => D (y j))
        have hm := hf.1
        have hb (z : X × X × (Fin k → X)) (i : Fin k) : |contrastScores f z i| ≤ 2*R^2 := by
          apply (abs_real_inner_le_norm _ _).trans
          have hn := (norm_sub_le (f z.2.1) (f (z.2.2 i))).trans (add_le_add (hf.2 _) (hf.2 _))
          exact (mul_le_mul (hf.2 _) hn (norm_nonneg _) ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring)
        have hint := lossIntegrable ((D c).prod μ) s (contrastScores f) (2*R^2) (by positivity)
          (fun i _ => by unfold contrastScores; fun_prop) (fun z i _ => hb z i) hinge
        change _ ≤ ∫ z, stdLoss hinge s (contrastScores f z) ∂(D c).prod μ
        rw [integral_prod _ hint]
        have hmean (l : C) : ‖classMean D f l‖ ≤ R := by
          simpa [classMean] using norm_integral_le_of_norm_le_const (ae_of_all (D l) hf.2)
        have hinner (l : C) (x : X) : |inner ℝ (classMean D f l) (f x)| ≤ R^2 :=
          (abs_real_inner_le_norm _ _).trans (by rw [pow_two]; exact mul_le_mul (hmean l) (hf.2 _) (norm_nonneg _) ((norm_nonneg _).trans (hf.2 x)))
        refine integral_mono ?_ hint.integral_prod_left ?_
        · refine lossIntegrable (D c) s _ (2*R^2) (by positivity) ?_ ?_ hinge
          · intro i hi
            fun_prop
          · intro x i hi
            exact (abs_sub _ _).trans (by linarith only [hinner c x, hinner (y i) x])
        · intro x
          apply conditionalJensen D c y f R hf x s hinge
          refine lossIntegrable μ s _ (2*R^2) (by positivity) ?_ ?_ hinge
          · intro i _
            unfold contrastScores
            fun_prop
          · exact fun z i _ => hb (x,z) i
      have taskMassComparison {C : Type v} (ρ : C → ℝ) (hr : ∀ c, 0 ≤ ρ c) (k : ℕ)
          (T : Finset C) (hT : T.Nonempty) (pT : Finset C → C → ℝ) (hp : IsTaskDistFamily pT)
          (L : C → ℝ) (hL : ∀ c ∈ T, 0 ≤ L c) :
          let m := tupleProb ρ k (fun c y => tupleClasses c y = T ∧ collisionIdx c y = ∅)
          let a := fun l => tupleProb ρ k (fun c y => c = l ∧ tupleClasses c y = T ∧ collisionIdx c y = ∅)
          m * (rhoPlusMin ρ k T / pMax T (pT T) * (∑ l ∈ T, pT T l * L l)) ≤
            ∑ l ∈ T, a l * L l := by
        intro m a
        have hprob (E : C → (Fin k → C) → Prop) : 0 ≤ tupleProb ρ k E := by
          apply tsum_nonneg
          intro c
          apply tsum_nonneg
          intro y
          split
          · exact mul_nonneg (hr _) (Finset.prod_nonneg fun i _ => hr _)
          · exact le_rfl
        have hm : 0 ≤ m := hprob _
        by_cases hz : m = 0
        · rw [hz, zero_mul]
          exact Finset.sum_nonneg fun l hl => mul_nonneg (hprob _) (hL l hl)
        · have H := hweight pT hp T hT (fun l => a l / m)
              (fun l _ => div_nonneg (hprob _) hm) L hL
          have h := mul_le_mul_of_nonneg_left H hm
          change m * (T.inf' hT (fun l => a l / m) / pMax T (pT T) *
              (∑ l ∈ T, pT T l * L l)) ≤ _ at h
          calc
            _ ≤ m * (∑ l ∈ T, (a l / m) * L l) := by
              simpa only [rhoPlusMin, dif_pos hT] using h
            _ = _ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l hl
              rw [← mul_assoc, mul_div_cancel₀ _ hz]
      have hprob {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
          (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ) (k : ℕ) :
          IsProbabilityMeasure (tupleMeasure D ρ k) := by
        letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
        have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hDρ.2.1 hDρ.2.2.summable, hDρ.2.2.tsum_eq]
          simp
        letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
          simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
        letI : IsProbabilityMeasure (simMeasure D ρ) := ⟨by
          simpa [simMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
        unfold tupleMeasure
        exact Measure.isProbabilityMeasure_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
      have riskMixture {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d k : ℕ}
          (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ) (f : X → Rep d)
          (R : ℝ) (hf : IsBoundedRep f R) (hinge : Bool) :
          unsupLoss hinge D ρ k f = ∑' p : C × (Fin k → C),
            ρ p.1 * (tupleWeight ρ p.2 * condUnsupLoss hinge D k f p.1 p.2 Finset.univ) := by
        letI : IsProbabilityMeasure (tupleMeasure D ρ k) := hprob D ρ hm k
        have hmeas := hf.1
        have hi := lossIntegrable (tupleMeasure D ρ k) Finset.univ (contrastScores f) (2*R^2) (by positivity)
          (fun i _ => by unfold contrastScores; fun_prop) (fun z i _ => by
            exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 z.1)
              ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
              ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))) hinge
        have hw (y : Fin k → C) : 0 ≤ tupleWeight ρ y := Finset.prod_nonneg fun i _ => hm.2.1 _
        have he := tupleMixture D ρ hm k
        rw [he] at hi
        unfold unsupLoss
        rw [he, integral_sum_measure hi]
        simp only [integral_smul_measure, ENNReal.toReal_ofReal (hm.2.1 _), ENNReal.toReal_ofReal (hw _), smul_eq_mul, condUnsupLoss]
      have denominatorIdentities {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c) (hr : HasSum ρ 1)
          (k : ℕ) :
          tupleProb ρ k (fun c y => collisionIdx c y = ∅) = 1 - tauK ρ k ∧
          tupleProb ρ k (fun c y => (collisionIdx c y).card < k) = 1 - tauAll ρ k := by
        constructor
        · have H := complementMass ρ hn hr k (fun c y => (collisionIdx c y).Nonempty)
          have he : (fun c (y : Fin k → C) => ¬ (collisionIdx c y).Nonempty) =
              (fun c y => collisionIdx c y = ∅) := by
            funext c y
            exact propext Finset.not_nonempty_iff_eq_empty
          rw [he] at H
          exact eq_sub_of_add_eq H
        · have H := complementMass ρ hn hr k (fun c y => ∀ i, y i = c)
          have he (c : C) (y : Fin k → C) : (collisionIdx c y).card < k ↔ ¬ ∀ i, y i = c := by
            have hcard := (collisionIdx c y).card_lt_iff_ne_univ
            rw [Fintype.card_fin] at hcard
            rw [hcard]
            apply not_congr
            constructor
            · intro h i
              have hi : i ∈ collisionIdx c y := h.symm ▸ Finset.mem_univ i
              exact (Finset.mem_filter.mp hi).2
            · intro h
              ext i
              simp [collisionIdx,h]
          simpa only [he,tauAll] using eq_sub_of_add_eq H
      have fixedLower {X : Type u} [MeasurableSpace X] {C : Type v} {k d : ℕ}
          (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)] (c : C) (y : Fin k → C)
          (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (hinge : Bool) :
          (if collisionIdx c y = ∅ then
            ∫ x, stdLoss hinge ((tupleClasses c y).erase c)
              (fun l => inner ℝ (classMean D f c) (f x) - inner ℝ (classMean D f l) (f x)) ∂D c
           else stdLoss hinge (collisionIdx c y) (fun _ => 0)) ≤ condUnsupLoss hinge D k f c y Finset.univ := by
        let v (x : X) (l : C) := inner ℝ (classMean D f c) (f x) - inner ℝ (classMean D f l) (f x)
        let a (x : X) (i : Fin k) := v x (y i)
        have hm := hf.1
        have hmean (l : C) : ‖classMean D f l‖ ≤ R := by
          simpa [classMean] using norm_integral_le_of_norm_le_const (ae_of_all (D l) hf.2)
        have hb (l : C) (x : X) : |inner ℝ (classMean D f l) (f x)| ≤ R^2 :=
          (abs_real_inner_le_norm _ _).trans (by rw [pow_two]; exact mul_le_mul (hmean l) (hf.2 _) (norm_nonneg _) ((norm_nonneg _).trans (hf.2 x)))
        have hI := lossIntegrable (D c) Finset.univ a (2*R^2) (by positivity) (fun i _ => by dsimp [a,v]; fun_prop)
          (fun x i _ => (abs_sub _ _).trans (by linarith only [hb c x,hb (y i) x])) hinge
        apply le_trans _ (scoreIntegralLower D c y f R hf Finset.univ hinge)
        split
        · rename_i h
          apply integral_mono_of_nonneg _ hI (ae_of_all _ fun x => distinctLoss c y h (v x) hinge)
          apply ae_of_all
          intro x
          cases hinge
          · apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num))
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
          · change 0 ≤ hingeLoss _ _
            unfold hingeLoss
            split <;> simp
        · let t := collisionIdx c y
          let b := stdLoss hinge t (fun _ => 0)
          calc
            b = ∫ _ : X, b ∂D c := by simp
            _ ≤ ∫ x, stdLoss hinge Finset.univ (a x) ∂D c := by
              apply integral_mono (integrable_const _) hI
              intro x
              have he : stdLoss hinge t (a x) = b := by
                apply sub_eq_zero.mp
                apply abs_nonpos_iff.mp
                have H := multiclassLipschitz t (a x) (fun _ => 0) 0 le_rfl (fun i hi => by
                  have e : y i = c := (Finset.mem_filter.mp hi).2
                  simp [a,v,e]) hinge
                simpa only [mul_zero] using H
              exact he.symm.le.trans (maskLoss t Finset.univ (Finset.subset_univ t) (a x) hinge)
      have tupleFiberMass {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c) (hr : HasSum ρ 1)
          (k : ℕ) (E : C → (Fin k → C) → Prop) {T : Type v} (q : C × (Fin k → C) → T) (t : T) :
          let w (p : C × (Fin k → C)) := if E p.1 p.2 then ρ p.1 * tupleWeight ρ p.2 else 0
          (∑' p : q ⁻¹' {t}, w p) =
            tupleProb ρ k (fun c y => q (c,y) = t ∧ E c y) := by
        intro w
        let A (p : C × (Fin k → C)) := if q p = t ∧ E p.1 p.2 then ρ p.1 * tupleWeight ρ p.2 else 0
        have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
          simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hr)
        have hw (y : Fin k → C) : 0 ≤ tupleWeight ρ y := Finset.prod_nonneg fun i _ => hn _
        have hs := hr.summable.mul_of_nonneg ht.summable hn hw
        have hA : Summable A := by
          apply Summable.of_nonneg_of_le _ _ hs
          · intro p
            dsimp [A]
            split
            · exact mul_nonneg (hn _) (hw _)
            · exact le_rfl
          · intro p
            dsimp [A]
            split
            · exact le_rfl
            · exact mul_nonneg (hn _) (hw _)
        calc
          _ = ∑' p, A p := by
            rw [tsum_subtype]
            apply tsum_congr
            intro p
            by_cases h : q p = t <;> simp [A,w,Set.indicator, h]
          _ = _ := by
            rw [hA.tsum_prod]
            apply tsum_congr
            intro a
            apply tsum_congr
            intro y
            by_cases h : q (a,y) = t ∧ E a y <;> simp [A,h]
      have sumByLabel {Ω C : Type v} (w : Ω → ℝ) (hw : Summable w) (l : Ω → C) (T : Finset C)
          (hl : ∀ z, l z ∈ T) (L : C → ℝ) :
          (∑ c ∈ T, (∑' z, if l z = c then w z else 0) * L c) = ∑' z, w z * L (l z) := by
        have h (c : C) : Summable (fun z => (if l z = c then w z else 0) * L c) := by
          have A := (hw.indicator {z | l z = c}).mul_right (L c)
          simpa only [Set.indicator, Set.mem_setOf_eq] using A
        simp_rw [← tsum_mul_right]
        rw [← Summable.tsum_finsetSum (fun i _ => h i)]
        apply tsum_congr
        intro z
        simpa only [ite_mul, zero_mul, Finset.sum_ite_eq, hl z, if_true]
      have fiberTaskBound {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c) (hr : HasSum ρ 1)
          (k : ℕ) (pT : Finset C → C → ℝ) (hp : IsTaskDistFamily pT) (T : Finset C) (hT : T.Nonempty)
          (L : C → ℝ) (hL : ∀ c ∈ T, 0 ≤ L c) :
          let q := fun p : C × (Fin k → C) => tupleClasses p.1 p.2
          let w := fun p : C × (Fin k → C) => if collisionIdx p.1 p.2 = ∅ then ρ p.1 * tupleWeight ρ p.2 else 0
          (∑' p : q ⁻¹' {T}, w p) * (rhoPlusMin ρ k T / pMax T (pT T) * ∑ c ∈ T, pT T c * L c) ≤
            ∑' p : q ⁻¹' {T}, w p * L p.val.1 := by
        intro q w
        let E := fun (c : C) (y : Fin k → C) => collisionIdx c y = ∅
        have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
          simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hr)
        have hs := hr.summable.mul_of_nonneg ht.summable hn (fun y => Finset.prod_nonneg fun i _ => hn (y i))
        have hw : Summable w := by
          apply (hs.indicator {p | E p.1 p.2}).congr
          intro p
          by_cases e : collisionIdx p.1 p.2 = ∅ <;> simp [Set.indicator,w,E,e]
        have he := tupleFiberMass ρ hn hr k E q T
        have ha (c : C) : (∑' p : q ⁻¹' {T}, if p.val.1 = c then w p else 0) =
            tupleProb ρ k (fun a y => a = c ∧ tupleClasses a y = T ∧ collisionIdx a y = ∅) := by
          have H := tupleFiberMass ρ hn hr k (fun a y => a = c ∧ E a y) q T
          calc
            _ = ∑' p : q ⁻¹' {T}, if p.val.1 = c ∧ E p.val.1 p.val.2 then ρ p.val.1 * tupleWeight ρ p.val.2 else 0 := by
              apply tsum_congr
              intro p
              by_cases h : p.val.1 = c <;> simp [w,E,h]
            _ = tupleProb ρ k (fun a y => q (a,y) = T ∧ (a = c ∧ E a y)) := by
              convert H using 1
              apply tsum_congr
              intro p
              by_cases e : p.val.1 = c ∧ E p.val.1 p.val.2 <;> simp [e]
            _ = _ := congrArg (tupleProb ρ k) (by funext a y; apply propext; exact and_left_comm)
        have hmem (p : q ⁻¹' {T}) : p.val.1 ∈ T := by
          exact (congrArg (fun t => p.val.1 ∈ t) (show q p.val = T from p.property)).mp (Finset.mem_insert_self _ _)
        have H := taskMassComparison ρ hn k T hT pT hp L hL
        change _ ≤ ∑ c ∈ T, _ at H
        rw [← he] at H
        simp_rw [← ha] at H
        have hmass : (∑' p : q ⁻¹' {T}, w p) = ∑' p : q ⁻¹' {T},
            @ite ℝ (E p.val.1 p.val.2) (Classical.propDecidable _) (ρ p.val.1 * tupleWeight ρ p.val.2) 0 := by
          apply tsum_congr
          intro p
          by_cases e : collisionIdx p.val.1 p.val.2 = ∅ <;> simp [w,E,e]
        rw [hmass]
        exact H.trans_eq (sumByLabel _ (hw.subtype _) _ T hmem L)
      have sumFiberBounds {Ω T : Type v} (q : Ω → T) (w B : Ω → ℝ) (A : T → ℝ)
          (sw : Summable w) (sB : Summable B) (hw : ∀ x, 0 ≤ w x) (hA : ∀ t, 0 ≤ A t)
          (hle : ∀ t, (∑' x : q ⁻¹' {t}, w x) * A t ≤ ∑' x : q ⁻¹' {t}, B x) :
          Summable (fun x => w x * A (q x)) ∧ (∑' x, w x * A (q x)) ≤ ∑' x, B x := by
        let f (x : Ω) := w x * A (q x)
        have hn : 0 ≤ f := fun x => mul_nonneg (hw x) (hA _)
        have he (t : T) (x : q ⁻¹' {t}) : f x = w x * A t :=
          congrArg (fun z => w x * A z) x.property
        have h (t : T) : (∑' x : q ⁻¹' {t}, f x) ≤ ∑' x : q ⁻¹' {t}, B x := by
          simpa only [he, tsum_mul_right] using (show (∑' x : q ⁻¹' {t}, w x) * A t ≤ _ from hle t)
        have S := sB.hasSum.tsum_fiberwise q
        have H := Summable.of_nonneg_of_le (fun t => tsum_nonneg fun x => hn (x : q ⁻¹' {t})) h S.summable
        have sf : Summable f := by
          apply (summable_partition hn (s := fun t => q ⁻¹' {t}) (fun x => ⟨q x,rfl,fun _ e => Eq.symm e⟩)).2
          refine ⟨fun t => ?_, H⟩
          simp_rw [he]
          exact (sw.subtype _).mul_right _
        exact ⟨sf, (sf.hasSum.tsum_fiberwise q).tsum_eq.symm.le.trans ((H.tsum_le_tsum h S.summable).trans_eq S.tsum_eq)⟩
      have lossNN {ι : Type v} (s : Finset ι) (v : ι → ℝ) (hinge : Bool) :
          0 ≤ stdLoss hinge s v := by
        cases hinge
        · apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num))
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
        · change 0 ≤ hingeLoss _ _
          unfold hingeLoss
          split <;> simp
      let baseline {C : Type v} (ρ : C → ℝ) (k : ℕ) (hinge : Bool) :=
        ∑' p : C × (Fin k → C), (ρ p.1 * tupleWeight ρ p.2) *
          stdLoss hinge (collisionIdx p.1 p.2) (fun _ => 0)
      intro X _ C _ k d D ρ hm pT hp f R hf hinge hk
      letI (c : C) : IsProbabilityMeasure (D c) := hm.1 c
      let W (p : C × (Fin k → C)) := ρ p.1 * tupleWeight ρ p.2
      have hn (p) : 0 ≤ W p := mul_nonneg (hm.2.1 _) (Finset.prod_nonneg fun i _ => hm.2.1 _)
      have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
        simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hm.2.2)
      have sw : Summable W := hm.2.2.summable.mul_of_nonneg ht.summable hm.2.1
        (fun y => Finset.prod_nonneg fun i _ => hm.2.1 _)
      let q (p : C × (Fin k → C)) := tupleClasses p.1 p.2
      let w (p : C × (Fin k → C)) := if collisionIdx p.1 p.2 = ∅ then W p else 0
      let L (T : Finset C) (c : C) := ∫ x, stdLoss hinge (T.erase c)
        (fun l => inner ℝ (classMean D f c) (f x) - inner ℝ (classMean D f l) (f x)) ∂D c
      let A (T : Finset C) := rhoPlusMin ρ k T / pMax T (pT T) * meanSupLoss (stdLoss hinge) D T (pT T) f
      let B (p : C × (Fin k → C)) := w p * L (q p) p.1
      let J (p : C × (Fin k → C)) := W p * stdLoss hinge (collisionIdx p.1 p.2) (fun _ => 0)
      let U (p : C × (Fin k → C)) := W p * condUnsupLoss hinge D k f p.1 p.2 Finset.univ
      have lw (p) : 0 ≤ w p := by dsimp only [w]; split <;> simp [hn]
      have lL (T c) : 0 ≤ L T c := integral_nonneg fun _ => lossNN .. 
      have lB (p) : 0 ≤ B p := mul_nonneg (lw p) (lL _ _)
      have lJ (p) : 0 ≤ J p := mul_nonneg (hn p) (by
        cases hinge
        · apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num))
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
        · unfold stdLoss hingeLoss
          simp only [if_true]
          split <;> simp)
      have ub (p) : B p + J p ≤ U p := by
        have h := mul_le_mul_of_nonneg_left (fixedLower D p.1 p.2 f R hf hinge) (hn p)
        by_cases e : collisionIdx p.1 p.2 = ∅
        · have z : stdLoss hinge (∅ : Finset (Fin k)) (fun _ => 0) = 0 := by
            cases hinge <;> simp [stdLoss,hingeLoss,logisticLoss,Real.logb]
          simpa only [B,J,U,w,e,if_true,z,mul_zero,add_zero,L,q] using h
        · simpa only [B,J,U,w,e,if_false,zero_mul,zero_add] using h
      let Z := stdLoss hinge (Finset.univ : Finset (Fin k)) (fun _ => 0)
      let H := (1+1/Real.log 2)*(2*R^2) + Z
      have sU : Summable U := by
        apply Summable.of_nonneg_of_le (fun p => (add_nonneg (lB p) (lJ p)).trans (ub p)) _ (sw.mul_right H)
        intro p
        apply mul_le_mul_of_nonneg_left _ (hn p)
        let μ := classTupleMeasure D k p.1 p.2
        letI : IsProbabilityMeasure μ := by dsimp [μ,classTupleMeasure]; infer_instance
        have hs (z : X × X × (Fin k → X)) (i : Fin k) : |contrastScores f z i| ≤ 2*R^2 :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 _)
            ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
            ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))
        have hm' := hf.1
        have hi := lossIntegrable μ Finset.univ (contrastScores f) (2*R^2) (by positivity)
          (fun i _ => by unfold contrastScores; fun_prop) (fun z i _ => hs z i) hinge
        calc
          _ ≤ ∫ _ : X × X × (Fin k → X), H ∂μ := by
            apply integral_mono hi (integrable_const _)
            intro z
            have h := multiclassLipschitz Finset.univ (contrastScores f z) (fun _ => 0) (2*R^2)
              (by positivity) (fun i _ => by simpa only [sub_zero] using hs z i) hinge
            exact (sub_le_iff_le_add.mp (abs_le.mp h).2)
          _ = H := by simp
      have sJ := Summable.of_nonneg_of_le lJ (fun p => (le_add_of_nonneg_left (lB p)).trans (ub p)) sU
      have sB := Summable.of_nonneg_of_le lB (fun p => (le_add_of_nonneg_right (lJ p)).trans (ub p)) sU
      have hprob (E : C → (Fin k → C) → Prop) : 0 ≤ tupleProb ρ k E := by
        apply tsum_nonneg
        intro c
        apply tsum_nonneg
        intro y
        split
        · exact hn (c,y)
        · exact le_rfl
      have lA (T) : 0 ≤ A T := by
        by_cases e : T.Nonempty
        · refine mul_nonneg (div_nonneg ?_ ?_) ?_
          · simp only [rhoPlusMin,dif_pos e]
            exact Finset.le_inf' _ _ fun _ _ => div_nonneg (hprob _) (hprob _)
          · simp only [pMax,dif_pos e]
            exact ((hp T e).1 e.choose).trans (Finset.le_sup' _ e.choose_spec)
          · exact Finset.sum_nonneg fun c _ => mul_nonneg ((hp T e).1 c) (lL T c)
        · simp [A,rhoPlusMin,e]
      have sfw := Summable.of_nonneg_of_le lw (fun p => by dsimp only [w]; split <;> simp [hn]) sw
      have hF (T) : (∑' p : q ⁻¹' {T}, w p) * A T ≤ ∑' p : q ⁻¹' {T}, B p := by
        by_cases e : T.Nonempty
        · have h := fiberTaskBound ρ hm.2.1 hm.2.2 k pT hp T e (L T) (fun c _ => lL T c)
          apply le_trans h
          apply le_of_eq
          apply tsum_congr
          intro p
          change w p * L T p.val.1 = w p * L (q p) p.val.1
          rw [show q p = T from p.property]
        · simp only [A,rhoPlusMin,dif_neg e,zero_div,zero_mul,mul_zero]
          exact tsum_nonneg fun p => lB p
      obtain ⟨sA,hAB⟩ := sumFiberBounds q w B A sfw sB lw lA hF
      have hnum : (1-tauK ρ k) * weightedTaskMeanSupLoss (stdLoss hinge) D ρ k pT f =
          ∑' p, w p * A (q p) := by
        unfold weightedTaskMeanSupLoss
        rw [(denominatorIdentities ρ hm.2.1 hm.2.2 k).1,mul_div_cancel₀ _ (sub_pos.mpr hk).ne',sA.tsum_prod]
        apply tsum_congr
        intro c
        apply tsum_congr
        intro y
        by_cases e : collisionIdx c y = ∅ <;> simp [W,w,A,q,e]
      rw [hnum,riskMixture D ρ hm f R hf hinge]
      change _ + ∑' p, J p ≤ _
      calc
        _ ≤ (∑' p, B p) + ∑' p, J p := add_le_add hAB le_rfl
        _ = ∑' p, (B p + J p) := (sB.tsum_add sJ).symm
        _ ≤ ∑' p, U p := (sB.add sJ).tsum_le_tsum ub sU
        _ = _ := tsum_congr fun p => mul_assoc _ _ _
  upperPopulation : ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
      {k d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ)
      (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (hinge : Bool)
      (hk : 1 ≤ k) (hτ : tauK ρ k < 1),
      unsupLoss hinge D ρ k f ≤ (1-tauAll ρ k) * unsupLossNeq hinge D ρ k f +
        (∑' p : C × (Fin k → C), (ρ p.1 * tupleWeight ρ p.2) * stdLoss hinge (collisionIdx p.1 p.2) (fun _ => 0)) + (2*(1+1/Real.log 2)*k*collisionProb ρ)*intraclassDeviation D ρ f := by
    classical
    as_aux_lemma =>
      try? => first_par
      | exact (by
        have hhinge {ι : Type} (s : Finset ι) (v : ι → ℝ) :
            hingeLoss s v - hingeLoss s (fun _ => 0) ≤ ∑ i ∈ s, |v i| := by
          classical
          unfold hingeLoss
          split_ifs with h
          · have h0 : s.sup' h (fun _ => -(0 : ℝ)) = 0 := by
              simp [Finset.sup'_const]
            have hmax0 : max (0 : ℝ) (1 + 0) = 1 := by norm_num
            rw [h0, hmax0]
            have hle : s.sup' h (fun i => -v i) ≤ ∑ i ∈ s, |v i| := by
              refine Finset.sup'_le h _ (fun i hi => ?_)
              calc -v i ≤ |v i| := neg_le_abs (v i)
              _ ≤ ∑ j ∈ s, |v j| := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) hi
            have hsum_nonneg : 0 ≤ ∑ i ∈ s, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg (v i))
            linarith [max_le (by linarith : (0 : ℝ) ≤ 1 + ∑ i ∈ s, |v i|) (by linarith : 1 + s.sup' h (fun i => -v i) ≤ 1 + ∑ i ∈ s, |v i|)]
          · simp [Finset.not_nonempty_iff_eq_empty.mp h]
        have hlog {ι : Type} (s : Finset ι) (v : ι → ℝ) :
            logisticLoss s v - logisticLoss s (fun _ => 0) ≤
              (∑ i ∈ s, |v i|) / Real.log 2 := by
          let A := ∑ i ∈ s, |v i|
          have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
          have he : 1 ≤ Real.exp A := Real.one_le_exp hA
          have hs : (∑ i ∈ s, Real.exp (-v i)) ≤ ∑ _i ∈ s, Real.exp A := by
            apply Finset.sum_le_sum
            intro i hi
            exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) hi))
          have hb : 1 + (∑ i ∈ s, Real.exp (-v i)) ≤ (1 + (s.card : ℝ)) * Real.exp A := by
            simpa [add_mul] using add_le_add he hs
          have hp : 0 < 1 + (∑ i ∈ s, Real.exp (-v i)) := by positivity
          have h := Real.log_le_log hp hb
          rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
          simp only [logisticLoss, neg_zero, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Real.logb]
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
        have splitLoss {ι : Type} (s t : Finset ι) (hd : Disjoint s t) (v : ι → ℝ)
            (hinge : Bool) : stdLoss hinge (s ∪ t) v ≤ stdLoss hinge s v + stdLoss hinge t v := by
          cases hinge
          · simp only [stdLoss, Bool.false_eq_true, if_false, logisticLoss, Finset.sum_union hd]
            rw [← Real.logb_mul (by positivity) (by positivity)]
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            nlinarith [mul_nonneg (Finset.sum_nonneg (s := s) (fun i _ => (Real.exp_pos (-v i)).le))
              (Finset.sum_nonneg (s := t) (fun i _ => (Real.exp_pos (-v i)).le))]
          · simp only [stdLoss, if_true]
            by_cases hs : s.Nonempty
            · by_cases ht : t.Nonempty
              · have hu : (s ∪ t).Nonempty := hs.mono Finset.subset_union_left
                simp only [hingeLoss, dif_pos hs, dif_pos ht, dif_pos hu]
                apply max_le
                · positivity
                · rw [← le_sub_iff_add_le']
                  apply Finset.sup'_le
                  intro i hi
                  rcases Finset.mem_union.mp hi with h | h
                  · linarith [Finset.le_sup' (fun i => -v i) h,
                      le_max_right (0:ℝ) (1 + s.sup' hs (fun i => -v i)),
                      le_max_left (0:ℝ) (1 + t.sup' ht (fun i => -v i))]
                  · linarith [Finset.le_sup' (fun i => -v i) h,
                      le_max_right (0:ℝ) (1 + t.sup' ht (fun i => -v i)),
                      le_max_left (0:ℝ) (1 + s.sup' hs (fun i => -v i))]
              · simp [Finset.not_nonempty_iff_eq_empty.mp ht, hingeLoss]
            · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hingeLoss]
        have collisionSplit {C : Type v} {k : ℕ} (cp : C) (cn : Fin k → C)
            (v : Fin k → ℝ) (hinge : Bool) :
            stdLoss hinge Finset.univ v ≤
              stdLoss hinge (Finset.univ.filter (fun i => cn i ≠ cp)) v +
              stdLoss hinge (collisionIdx cp cn) (fun _ => 0) +
              (1 + 1 / Real.log 2) * ∑ i ∈ collisionIdx cp cn, |v i| := by
          let s := Finset.univ.filter (fun i => cn i ≠ cp)
          let t := collisionIdx cp cn
          have hd : Disjoint s t := Finset.disjoint_left.mpr (by
            intro i hi hj
            exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
          have hu : @Union.union _ (@Finset.instUnion _ (fun a b => Classical.propDecidable (a = b))) s t = Finset.univ := by
            ext i
            by_cases h : cn i = cp <;> simp [s,t,collisionIdx,h]
          have h : stdLoss hinge Finset.univ v ≤ stdLoss hinge s v + stdLoss hinge t v :=
            (congrArg (fun a => stdLoss hinge a v) hu).symm.le.trans (splitLoss s t hd v hinge)
          let A := ∑ i ∈ t, |v i|
          have hn : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
          have hm : 0 ≤ (1 / Real.log 2) * A := by positivity
          have ht : stdLoss hinge t v ≤ stdLoss hinge t (fun _ => 0) + (1 + 1 / Real.log 2) * A := by
            rw [add_mul, one_mul]
            cases hinge
            · change logisticLoss t v ≤ logisticLoss t (fun _ => 0) + (A + 1 / Real.log 2 * A)
              have hl : logisticLoss t v - logisticLoss t (fun _ => 0) ≤ A / Real.log 2 := hlog t v
              rw [div_eq_mul_inv] at hl
              rw [one_div, mul_comm (Real.log 2)⁻¹ A]
              linarith only [hl, hn]
            · change hingeLoss t v ≤ hingeLoss t (fun _ => 0) + (A + 1 / Real.log 2 * A)
              have hl : hingeLoss t v - hingeLoss t (fun _ => 0) ≤ A := hhinge t v
              linarith only [hl, hm]
          exact h.trans ((add_le_add (le_refl (stdLoss hinge s v)) ht).trans_eq (add_assoc _ _ _).symm)
        have matchingScore {X : Type u} [MeasurableSpace X] {C : Type v} {d t : ℕ}
            (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)]
            (c : C) (cn : Fin t → C) (i : Fin t) (hi : cn i = c)
            (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) :
            Integrable (fun z => |contrastScores f z i|) (classTupleMeasure D t c cn) ∧
            (∫ z, |contrastScores f z i| ∂classTupleMeasure D t c cn) ≤
              2 * (Real.sqrt (specNorm (classCov D f c)) * ∫ x, ‖f x‖ ∂D c) := by
          let m := classMean D f c
          let g (y : X) := f y - m
          have hc (p : Rep d → ℝ) (hp : Continuous p) :
              Integrable (fun y => p (f y)) (D c) := by
            obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Rep d) R).exists_bound_of_continuousOn hp.continuousOn
            exact Integrable.of_bound (hp.measurable.comp hf.1).aestronglyMeasurable B
              (ae_of_all _ fun y => hB _ (by simpa using hf.2 y))
          let q (a : Rep d) (y : X) := inner ℝ a (g y)
          let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (classCov D f c))
          have hcov (a : Rep d) : (∫ y, q a y ^ 2 ∂D c) = inner ℝ a (L a) := by
            let w (i j : Fin d) (y : X) := g y i * g y j * a j * a i
            have hw (i j) : Integrable (w i j) (D c) :=
              hc (fun z => (z-m) i * (z-m) j * a j * a i) (by fun_prop)
            have hex (y) : q a y ^ 2 = ∑ i, ∑ j, w i j y := by
              simp only [q, PiLp.inner_apply, Real.inner_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              dsimp [w]
              ring
            simp_rw [hex]
            rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hw i j))]
            simp_rw [integral_finsetSum _ (fun j _ => hw _ j)]
            simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
              PiLp.inner_apply, Real.inner_apply, Matrix.mulVec, dotProduct,
              Finset.mul_sum, w, integral_mul_const]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact mul_comm _ _
          have hproj (a : Rep d) : (∫ y, |q a y| ∂D c) ≤
              Real.sqrt (specNorm (classCov D f c)) * ‖a‖ := by
            have hq : Integrable (fun y => |q a y|) (D c) :=
              hc (fun z => |inner ℝ a (z-m)|) (by fun_prop)
            have hq2 : Integrable (fun y => |q a y| ^ 2) (D c) :=
              hc (fun z => |inner ℝ a (z-m)| ^ 2) (by fun_prop)
            let b := ∫ y, |q a y| ∂D c
            have hvar : 0 ≤ ∫ y, (|q a y| ^ 2 - (2*b)*|q a y| + b^2) ∂D c :=
              integral_nonneg fun y => by change 0 ≤ |q a y| ^ 2 - (2*b)*|q a y| + b^2; nlinarith [sq_nonneg (|q a y|-b)]
            have hd : Integrable (fun y => |q a y|^2 - (2*b)*|q a y|) (D c) := hq2.sub (hq.const_mul _)
            rw [integral_add hd (integrable_const (b^2)),
              integral_sub hq2 (hq.const_mul _), integral_const_mul, integral_const] at hvar
            simp only [sq_abs, probReal_univ, one_smul, hcov] at hvar
            have hop := (real_inner_le_norm a (L a)).trans
              (mul_le_mul_of_nonneg_left (L.le_opNorm a) (norm_nonneg a))
            change inner ℝ a (L a) ≤ ‖a‖ * (specNorm (classCov D f c) * ‖a‖) at hop
            have hs := Real.sq_sqrt (norm_nonneg L)
            change Real.sqrt (specNorm (classCov D f c)) ^ 2 = specNorm (classCov D f c) at hs
            change b ≤ _
            refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
            rw [mul_pow, hs]
            change 0 ≤ inner ℝ a (L a) - 2*b*b + b^2 at hvar
            nlinarith only [hop,hvar]
          let ν := (D c).prod (Measure.pi fun j : Fin t => D (cn j))
          let μ := (D c).prod ν
          let K := Real.sqrt (specNorm (classCov D f c))
          let B := K * ∫ x, ‖f x‖ ∂D c
          let P (s : X × (Fin t → X) → X) (z : X × X × (Fin t → X)) := |q (f z.1) (s z.2)|
          have hm := hf.1
          have hpI (s : X × (Fin t → X) → X) (hs : MeasurePreserving s ν (D c)) :
              Integrable (P s) μ := by
            have hsm := hs.measurable
            apply Integrable.of_bound (C := R * (R + ‖m‖))
            · apply Measurable.aestronglyMeasurable
              dsimp [P,q,g]
              fun_prop
            · apply ae_of_all
              intro z
              simp only [P, Real.norm_eq_abs, abs_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hf.2 z.1) ((norm_sub_le (f (s z.2)) m).trans (add_le_add (hf.2 (s z.2)) (le_refl ‖m‖)))
                  (norm_nonneg (g (s z.2))) ((norm_nonneg _).trans (hf.2 z.1)))
          have hpB (s : X × (Fin t → X) → X) (hs : MeasurePreserving s ν (D c)) :
              (∫ z, P s z ∂μ) ≤ B := by
            rw [integral_prod _ (hpI s hs)]
            dsimp only [B]
            rw [← integral_const_mul]
            apply integral_mono (hpI s hs).integral_prod_left ((hc _ continuous_norm).const_mul K)
            intro x
            change (∫ y, |q (f x) (s y)| ∂ν) ≤ _
            have ha : Measurable (fun y => |q (f x) y|) := by dsimp [q,g]; fun_prop
            rw [← integral_map hs.measurable.aemeasurable ha.aestronglyMeasurable, hs.map_eq]
            exact hproj _
          let n (i : Fin t) (y : X × (Fin t → X)) := y.2 i
          have hpos : MeasurePreserving Prod.fst ν (D c) := measurePreserving_fst
          have hn : MeasurePreserving (n i) ν (D c) := by
            change MeasurePreserving (Function.eval i ∘ Prod.snd) ((D c).prod (Measure.pi fun j => D (cn j))) (D c)
            simpa only [hi] using
              ((measurePreserving_eval (fun j : Fin t => D (cn j)) i).comp
                (measurePreserving_snd (μ := D c) (ν := Measure.pi fun j => D (cn j))))
          let U (z : X × X × (Fin t → X)) := P Prod.fst z + P (n i) z
          have hui : Integrable U μ := (hpI _ hpos).add (hpI _ hn)
          have hb : (∫ z, U z ∂μ) ≤ B+B := by
            unfold U
            rw [integral_add (hpI _ hpos) (hpI _ hn)]
            exact add_le_add (hpB _ hpos) (hpB _ hn)
          have hscore (z) : |contrastScores f z i| ≤ U z := by
            have he : contrastScores f z i = q (f z.1) z.2.1 - q (f z.1) (z.2.2 i) := by
              simp [contrastScores,q,g,inner_sub_right]
            rw [he,sub_eq_add_neg]
            simpa [U,P,n] using abs_add_le (q (f z.1) z.2.1) (-q (f z.1) (z.2.2 i))
          have hs : Measurable (fun z : X × X × (Fin t → X) => |contrastScores f z i|) := by
            unfold contrastScores
            fun_prop
          have hI := hui.mono' hs.aestronglyMeasurable
            (ae_of_all μ (fun z => by simpa only [Real.norm_eq_abs, abs_abs] using hscore z))
          exact ⟨hI, (integral_mono hI hui hscore).trans (hb.trans_eq (two_mul B).symm)⟩
        have matchingSum {X : Type u} [MeasurableSpace X] {C : Type v} {d k : ℕ}
            (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)]
            (c : C) (cn : Fin k → C) (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) :
            (∫ z, ∑ i ∈ collisionIdx c cn, |contrastScores f z i| ∂classTupleMeasure D k c cn) ≤
              ((collisionIdx c cn).card : ℝ) *
                (2 * (Real.sqrt (specNorm (classCov D f c)) * ∫ x, ‖f x‖ ∂D c)) := by
          have H (i) (hi : i ∈ collisionIdx c cn) :=
            matchingScore D c cn i (Finset.mem_filter.mp hi).2 f R hf
          rw [integral_finsetSum _ fun i hi => (H i hi).1]
          exact (Finset.sum_le_sum fun i hi => (H i hi).2).trans_eq (by simp)
        have sumTupleProduct {C : Type v} (k : ℕ)
            (w : Fin k → C → ℝ) (a : Fin k → ℝ) (hw : ∀ i, HasSum (w i) (a i)) :
            HasSum (fun y : Fin k → C => ∏ i, w i (y i)) (∏ i, a i) := by
          induction k with
          | zero => simpa using (hasSum_fintype (fun _ : Fin 0 → C => (1 : ℝ)))
          | succ k ih =>
            have ht := ih (fun i => w i.succ) (fun i => a i.succ) (fun i => hw i.succ)
            let tail (y : Fin k → C) : ℝ := ∏ i, w i.succ (y i)
            change HasSum tail _ at ht
            have hs : Summable (fun z : C × (Fin k → C) => w 0 z.1 * tail z.2) := by
              apply summable_mul_of_summable_norm (f := w 0) (g := tail)
              · exact (hw 0).summable.norm
              · exact ht.summable.norm
            have hp := (hw 0).mul ht hs
            apply (Fin.consEquiv (fun _ : Fin (k+1) => C)).hasSum_iff.mp
            simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv, tail] using hp
        have oneMatchMass {C : Type v} (ρ : C → ℝ) (hr : HasSum ρ 1)
            (c : C) {k : ℕ} (i : Fin k) :
            HasSum (fun y : Fin k → C => if y i = c then tupleWeight ρ y else 0) (ρ c) := by
          let w (j : Fin k) (x : C) := if j = i then (if x = c then ρ c else 0) else ρ x
          let a (j : Fin k) := if j = i then ρ c else 1
          have hw (j) : HasSum (w j) (a j) := by
            by_cases h : j = i
            · simpa [w,a,h] using (hasSum_ite_eq c (ρ c))
            · simpa [w,a,h] using hr
          have H := sumTupleProduct k w a hw
          have ha : (∏ j, a j) = ρ c := by simp [a]
          rw [ha] at H
          apply H.congr_fun
          intro y
          symm
          by_cases h : y i = c
          · simp only [h, if_true]
            apply Finset.prod_congr rfl
            intro j _
            by_cases e : j = i <;> simp [w,e,h]
          · simp only [h, if_false]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w,h])
        have matchCountMass {C : Type v} (ρ : C → ℝ) (hr : HasSum ρ 1)
            (c : C) (k : ℕ) :
            HasSum (fun y : Fin k → C => ((collisionIdx c y).card : ℝ) * tupleWeight ρ y)
              ((k : ℝ) * ρ c) := by
          have H := hasSum_sum (s := (Finset.univ : Finset (Fin k)))
            (fun i _ => oneMatchMass ρ hr c i)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
          apply H.congr_fun
          intro y
          rw [← Finset.sum_filter]
          simp [collisionIdx]
        have conditionalMatchingDeviation {X : Type u} [MeasurableSpace X] {C : Type v}
            {d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hmodel : IsLatentClassModel D ρ)
            (c : C) (k : ℕ) (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) :
            (∑' y : Fin k → C, tupleWeight ρ y *
              ∫ z, ∑ i ∈ collisionIdx c y, |contrastScores f z i| ∂classTupleMeasure D k c y) ≤
              ((k : ℝ) * ρ c) *
                (2 * (Real.sqrt (specNorm (classCov D f c)) * ∫ x, ‖f x‖ ∂D c)) := by
          letI : ∀ b, IsProbabilityMeasure (D b) := hmodel.1
          let B := 2 * (Real.sqrt (specNorm (classCov D f c)) * ∫ x, ‖f x‖ ∂D c)
          let loss (y : Fin k → C) := ∫ z, ∑ i ∈ collisionIdx c y,
              |contrastScores f z i| ∂classTupleMeasure D k c y
          have hw (y : Fin k → C) : 0 ≤ tupleWeight ρ y :=
            Finset.prod_nonneg fun i _ => hmodel.2.1 (y i)
          have hm := (matchCountMass ρ hmodel.2.2 c k).mul_right B
          have hle (y : Fin k → C) : tupleWeight ρ y * loss y ≤
              ((collisionIdx c y).card * tupleWeight ρ y) * B := by
            calc
              _ ≤ tupleWeight ρ y * (((collisionIdx c y).card : ℝ) * B) :=
                mul_le_mul_of_nonneg_left (matchingSum D c y f R hf) (hw y)
              _ = _ := by ring
          have hnonneg (y : Fin k → C) : 0 ≤ tupleWeight ρ y * loss y :=
            mul_nonneg (hw y) (integral_nonneg fun z => Finset.sum_nonneg fun i _ => abs_nonneg _)
          exact ((Summable.of_nonneg_of_le hnonneg hle hm.summable).tsum_le_tsum hle
            hm.summable).trans_eq hm.tsum_eq
        have populationMatchingDeviation {X : Type u} [MeasurableSpace X] {C : Type v}
            {d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ)
            (k : ℕ) (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) :
            (∑' c, ρ c * ∑' y : Fin k → C, tupleWeight ρ y *
              ∫ z, ∑ i ∈ collisionIdx c y, |contrastScores f z i| ∂classTupleMeasure D k c y) ≤
              (2 * k) * collisionProb ρ * intraclassDeviation D ρ f := by
          let V (c : C) := Real.sqrt (specNorm (classCov D f c)) * ∫ x, ‖f x‖ ∂D c
          have hs (i : C) : ρ i ≤ 1 := by
            rw [← hm.2.2.tsum_eq]
            exact hm.2.2.summable.le_tsum i (fun j _ => hm.2.1 j)
          have hsum : Summable (fun i => ρ i ^ 2) :=
            Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
              simpa [pow_two] using mul_le_mul_of_nonneg_left (hs i) (hm.2.1 i)) hm.2.2.summable
          have hpos : 0 < collisionProb ρ := by
            obtain ⟨c,hc⟩ : ∃ c, ρ c ≠ 0 := by
              by_contra! hn
              have h := hm.2.2.tsum_eq
              simp [hn] at h
            exact (sq_pos_of_ne_zero hc).trans_le (hsum.le_tsum c (fun i _ => sq_nonneg _))
          letI (c : C) : IsProbabilityMeasure (D c) := hm.1 c
          have hb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : C) (g : X → E) (a : ℝ)
              (h : ∀ x, ‖g x‖ ≤ a) : ‖∫ x, g x ∂D c‖ ≤ a := by
            simpa using norm_integral_le_of_norm_le_const (ae_of_all (D c) h)
          have hentry (c : C) (i j : Fin d) : ‖classCov D f c i j‖ ≤ (|R| + |R|)^2 := by
            have hcoord (x : X) (k : Fin d) : ‖f x k - classMean D f c k‖ ≤ |R| + |R| := by
              apply (norm_sub_le _ _).trans
              exact add_le_add (((PiLp.norm_apply_le _ _).trans (hf.2 x)).trans (le_abs_self _))
                (((PiLp.norm_apply_le _ _).trans (hb c f R hf.2)).trans (le_abs_self _))
            apply hb
            intro x
            rw [norm_mul, pow_two]
            exact mul_le_mul (hcoord x i) (hcoord x j) (norm_nonneg _) (by positivity)
          let T : (Fin d → Fin d → ℝ) →ₗ[ℝ] (Rep d →L[ℝ] Rep d) :=
            (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
          let K := ‖LinearMap.toContinuousLinearMap T‖ * (|R| + |R|)^2
          have hk (c : C) : specNorm (classCov D f c) ≤ K := by
            apply ((LinearMap.toContinuousLinearMap T).le_opNorm (classCov D f c)).trans
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2
            intro i
            exact (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 (hentry c i)
          have hv (c : C) : 0 ≤ V c := mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
          have hvb (c : C) : V c ≤ Real.sqrt K * |R| := by
            apply mul_le_mul (Real.sqrt_le_sqrt (hk c)) _ (integral_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)
            apply (le_abs_self _).trans
            exact (hb c (fun x => ‖f x‖) R (fun x => by simpa using hf.2 x)).trans (le_abs_self _)
          have sv : Summable (fun c => ρ c ^ 2 * V c) :=
            Summable.of_nonneg_of_le (fun c => mul_nonneg (sq_nonneg _) (hv c))
              (fun c => mul_le_mul_of_nonneg_left (hvb c) (sq_nonneg _)) (hsum.mul_right _)
          let A (c : C) := ∑' y : Fin k → C, tupleWeight ρ y *
              ∫ z, ∑ i ∈ collisionIdx c y, |contrastScores f z i| ∂classTupleMeasure D k c y
          have hle (c : C) : ρ c * A c ≤ (2 * k) * (ρ c ^ 2 * V c) := by
            have h := mul_le_mul_of_nonneg_left (conditionalMatchingDeviation D ρ hm c k f R hf)
              (hm.2.1 c)
            exact h.trans_eq (by dsimp [V]; ring)
          have hn (c : C) : 0 ≤ ρ c * A c := by
            apply mul_nonneg (hm.2.1 c)
            apply tsum_nonneg
            intro y
            exact mul_nonneg (Finset.prod_nonneg fun i _ => hm.2.1 (y i))
              (integral_nonneg fun z => Finset.sum_nonneg fun i _ => abs_nonneg _)
          have H := (Summable.of_nonneg_of_le hn hle (sv.mul_left ((2:ℝ)*k))).tsum_le_tsum hle
            (sv.mul_left ((2:ℝ)*k))
          rw [tsum_mul_left] at H
          exact H.trans_eq (by unfold intraclassDeviation; dsimp [V]; field_simp [hpos.ne'] <;> ring)
        have complementMass {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c)
            (hr : HasSum ρ 1) (k : ℕ) (E : C → (Fin k → C) → Prop) :
            tupleProb ρ k (fun c y => ¬ E c y) + tupleProb ρ k E = 1 := by
          have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
            simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hr)
          let mass (c : C) (y : Fin k → C) := ρ c * tupleWeight ρ y
          have hm (c) : HasSum (mass c) (ρ c) := by simpa [mass] using ht.mul_left (ρ c)
          have hp (c y) : 0 ≤ mass c y := mul_nonneg (hn _) (Finset.prod_nonneg fun i _ => hn _)
          let A (c : C) (y : Fin k → C) := if E c y then mass c y else 0
          let B (c : C) (y : Fin k → C) := if ¬ E c y then mass c y else 0
          have hb (c y) : 0 ≤ B c y ∧ B c y ≤ mass c y := by by_cases h : E c y <;> simp [B,h,hp]
          have ha (c y) : 0 ≤ A c y ∧ A c y ≤ mass c y := by by_cases h : E c y <;> simp [A,h,hp]
          have sb (c) := Summable.of_nonneg_of_le (fun y => (hb c y).1) (fun y => (hb c y).2) (hm c).summable
          have sa (c) := Summable.of_nonneg_of_le (fun y => (ha c y).1) (fun y => (ha c y).2) (hm c).summable
          have H (c) : (∑' y, B c y) + (∑' y, A c y) = ρ c := by
            rw [← (sb c).tsum_add (sa c), ← (hm c).tsum_eq]
            exact tsum_congr fun y => by by_cases h : E c y <;> simp [B,A,h]
          have SB := Summable.of_nonneg_of_le (fun c => tsum_nonneg fun y => (hb c y).1)
            (fun c => ((sb c).tsum_le_tsum (fun y => (hb c y).2) (hm c).summable).trans_eq (hm c).tsum_eq) hr.summable
          have SA := Summable.of_nonneg_of_le (fun c => tsum_nonneg fun y => (ha c y).1)
            (fun c => ((sa c).tsum_le_tsum (fun y => (ha c y).2) (hm c).summable).trans_eq (hm c).tsum_eq) hr.summable
          have hB : tupleProb ρ k (fun c y => ¬ E c y) = ∑' c, ∑' y, B c y := by
            unfold tupleProb
            apply tsum_congr
            intro c
            apply tsum_congr
            intro y
            by_cases h : E c y <;> simp [h, B, mass]
          rw [hB]
          change (∑' c, ∑' y, B c y) + (∑' c, ∑' y, A c y) = 1
          rw [← SB.tsum_add SA]
          exact (tsum_congr H).trans hr.tsum_eq
        have logSupportingPlane {ι : Type} (s : Finset ι) (m v : ι → ℝ) :
            (∑ i ∈ s, Real.exp (-m i) * (m i - v i)) ≤
              (1 + ∑ i ∈ s, Real.exp (-m i)) *
                (Real.log (1 + ∑ i ∈ s, Real.exp (-v i)) -
                 Real.log (1 + ∑ i ∈ s, Real.exp (-m i))) := by
          let Z (u : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-u i)
          have hZ (u) : 0 < Z u := by dsimp [Z]; positivity
          let b := Real.log (Z v) - Real.log (Z m)
          have hscale : Real.exp (-b) * Z v = Z m := by
            dsimp [b]
            rw [neg_sub, Real.exp_sub, Real.exp_log (hZ m), Real.exp_log (hZ v)]
            exact div_mul_cancel₀ _ (hZ v).ne'
          have h (i) : Real.exp (-m i) * (m i - v i - b + 1) ≤
              Real.exp (-b) * Real.exp (-v i) := by
            refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          have H := Finset.sum_le_sum (s := s) fun i _ => h i
          have hd (i) : Real.exp (-m i) * (m i - v i - b + 1) =
              Real.exp (-m i) * (m i - v i) - Real.exp (-m i) * b + Real.exp (-m i) := by ring
          simp_rw [hd] at H
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum] at H
          change Real.exp (-b) * (1 + ∑ i ∈ s, Real.exp (-v i)) =
            1 + ∑ i ∈ s, Real.exp (-m i) at hscale
          change _ ≤ (1 + ∑ i ∈ s, Real.exp (-m i)) * b
          nlinarith only [H,hscale,Real.add_one_le_exp (-b)]
        have multiclassLipschitz {ι : Type} (s : Finset ι) (u v : ι → ℝ)
            (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, |u i - v i| ≤ r) (hinge : Bool) :
            |stdLoss hinge s u - stdLoss hinge s v| ≤ (1 + 1 / Real.log 2) * r := by
          have oneSide (a b : ι → ℝ) (hab : ∀ i ∈ s, a i - b i ≤ r) :
              stdLoss hinge s b - stdLoss hinge s a ≤ (1 + 1 / Real.log 2) * r := by
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            cases hinge
            · let Z (g : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-g i)
              have hZ : 0 < Z b := by dsimp [Z]; positivity
              have H := logSupportingPlane s b a
              have hs : -(∑ i ∈ s, Real.exp (-b i) * r) ≤ ∑ i ∈ s, Real.exp (-b i) * (b i - a i) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_le_sum fun i hi => by
                  rw [← mul_neg]
                  exact mul_le_mul_of_nonneg_left (by linarith only [hab i hi]) (Real.exp_pos _).le
              rw [← Finset.sum_mul] at hs
              have hlog : Real.log (Z b) - Real.log (Z a) ≤ r := by
                apply le_of_mul_le_mul_left (a := Z b) _ hZ
                change _ ≤ (1 + ∑ i ∈ s, Real.exp (-b i)) * r
                dsimp [Z]
                nlinarith only [hs.trans H, hr]
              change Real.log (Z b) / Real.log 2 - Real.log (Z a) / Real.log 2 ≤ _
              rw [← sub_div]
              refine (div_le_div_of_nonneg_right hlog hl2.le).trans ?_
              rw [add_mul, one_mul, one_div, div_eq_mul_inv, mul_comm r]
              linarith
            · change hingeLoss s b - hingeLoss s a ≤ _
              have hh : hingeLoss s b ≤ hingeLoss s a + r := by
                by_cases hs : s.Nonempty
                · simp only [hingeLoss,dif_pos hs]
                  apply max_le
                  · positivity
                  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs (fun j => -b j)
                    rw [he]
                    linarith only [hab i hi, Finset.le_sup' (fun j => -a j) hi,
                      le_max_right (0 : ℝ) (1 + s.sup' hs (fun j => -a j))]
                · simpa [hingeLoss,hs] using hr
              have : 0 ≤ 1 / Real.log 2 * r := by positivity
              rw [add_mul,one_mul]
              linarith
          exact abs_sub_le_iff.mpr ⟨oneSide v u (fun i hi => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h i hi))),
            oneSide u v (fun i hi => (le_abs_self _).trans (h i hi))⟩
        have enProductMass {C : Type v} (k : ℕ) (w : Fin k → C → ENNReal) :
            (∑' y : Fin k → C, ∏ i, w i (y i)) = ∏ i, ∑' c, w i c := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [← (Fin.consEquiv (fun _ : Fin (k+1) => C)).tsum_eq
              (fun y => ∏ i, w i (y i)), Fin.prod_univ_succ]
            simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
            rw [ENNReal.tsum_prod (f := fun (c : C) (z : Fin k → C) => w 0 c * ∏ i, w i.succ (z i))]
            simp_rw [ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_mul_right, ih]
        have tupleMixture {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
            (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ) (k : ℕ) :
            tupleMeasure D ρ k = Measure.sum (fun p : C × (Fin k → C) =>
              ENNReal.ofReal (ρ p.1) • ENNReal.ofReal (tupleWeight ρ p.2) •
                classTupleMeasure D k p.1 p.2) := by
          letI : ∀ c, IsProbabilityMeasure (D c) := hm.1
          have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hm.2.1 hm.2.2.summable, hm.2.2.tsum_eq]
            simp
          letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
            simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
          have hneg : Measure.pi (fun _ : Fin k => negMeasure D ρ) =
              Measure.sum (fun y : Fin k → C => ENNReal.ofReal (tupleWeight ρ y) •
                Measure.pi (fun i => D (y i))) := by
            apply Measure.pi_eq
            intro s hs
            rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
            simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, tupleWeight,
              ENNReal.ofReal_prod_of_nonneg (fun i _ => hm.2.1 _), ← Finset.prod_mul_distrib]
            rw [enProductMass k (fun i c => ENNReal.ofReal (ρ c) * D c (s i))]
            apply Finset.prod_congr rfl
            intro i _
            simp [negMeasure,Measure.sum_apply _ (hs i),Measure.smul_apply]
          unfold tupleMeasure simMeasure
          rw [hneg, Measure.prod_sum]
          simp_rw [Measure.prod_smul_left, Measure.prod_smul_right,
            Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable,
            Measure.map_smul, Measure.prodAssoc_prod]
          rfl
        have lossIntegrable {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
            {ι : Type} (s : Finset ι) (v : Y → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
            (hm : ∀ i ∈ s, Measurable fun z => v z i)
            (hb : ∀ z i, i ∈ s → |v z i| ≤ B) (hinge : Bool) :
            Integrable (fun z => stdLoss hinge s (v z)) μ := by
          have hmeas : Measurable (fun z => stdLoss hinge s (v z)) := by
            cases hinge
            · change Measurable (fun z => Real.log (1 + ∑ i ∈ s, Real.exp (-v z i)) / Real.log 2)
              exact (measurable_const.add (Finset.measurable_sum s fun i hi => (hm i hi).neg.exp)).log.div_const _
            · by_cases hs : s.Nonempty
              · simp only [stdLoss, if_true, hingeLoss, dif_pos hs]
                apply measurable_const.max
                apply measurable_const.add
                have e : (fun z => s.sup' hs (fun i => -v z i)) = s.sup' hs (fun i z => -v z i) :=
                  funext fun z => (Finset.sup'_apply hs (fun i z => -v z i) z).symm
                rw [e]
                exact
                  (Finset.measurable_sup' hs (f := fun i z => -(v z i)) fun i hi => (hm i hi).neg)
              · simpa only [stdLoss, if_true, hingeLoss, dif_neg hs] using (measurable_const (a := (0:ℝ)) : Measurable (fun _ : Y => (0:ℝ)))
          apply Integrable.of_bound hmeas.aestronglyMeasurable
            ((1 + 1 / Real.log 2)*B + |stdLoss hinge s (fun _ => 0)|)
          apply ae_of_all
          intro z
          rw [Real.norm_eq_abs]
          have h := multiclassLipschitz s (v z) (fun _ => 0) B hB (by simpa only [sub_zero] using hb z) hinge
          let a := stdLoss hinge s (v z)
          let b := stdLoss hinge s (fun _ => 0)
          calc
            |a| = |(a - b) + b| := by rw [sub_add_cancel]
            _ ≤ |a - b| + |b| := abs_add_le _ _
            _ ≤ _ := add_le_add_left h _
        have maskLoss {ι : Type} (s t : Finset ι) (h : s ⊆ t) (v : ι → ℝ) (hinge : Bool) :
            stdLoss hinge s v ≤ stdLoss hinge t v := by
          cases hinge
          · change Real.log _ / Real.log 2 ≤ Real.log _ / Real.log 2
            apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
            apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le))
            exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (Real.exp_pos _).le)) _
          · by_cases hs : s.Nonempty
            · have ht := hs.mono h
              simp only [stdLoss, if_true, hingeLoss, dif_pos hs, dif_pos ht]
              exact max_le_max_left _ (add_le_add_right (Finset.sup'_le _ _ fun i hi => Finset.le_sup' (fun j => -v j) (h hi)) _)
            · simp only [stdLoss, if_true, hingeLoss, dif_neg hs]
              split <;> simp
        have hprob {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
            (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ) (k : ℕ) :
            IsProbabilityMeasure (tupleMeasure D ρ k) := by
          letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
          have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hDρ.2.1 hDρ.2.2.summable, hDρ.2.2.tsum_eq]
            simp
          letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
            simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
          letI : IsProbabilityMeasure (simMeasure D ρ) := ⟨by
            simpa [simMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
          unfold tupleMeasure
          exact Measure.isProbabilityMeasure_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
        have riskMixture {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d k : ℕ}
            (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ) (f : X → Rep d)
            (R : ℝ) (hf : IsBoundedRep f R) (hinge : Bool) :
            unsupLoss hinge D ρ k f = ∑' p : C × (Fin k → C),
              ρ p.1 * (tupleWeight ρ p.2 * condUnsupLoss hinge D k f p.1 p.2 Finset.univ) := by
          letI : IsProbabilityMeasure (tupleMeasure D ρ k) := hprob D ρ hm k
          have hmeas := hf.1
          have hi := lossIntegrable (tupleMeasure D ρ k) Finset.univ (contrastScores f) (2*R^2) (by positivity)
            (fun i _ => by unfold contrastScores; fun_prop) (fun z i _ => by
              exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 z.1)
                ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
                ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))) hinge
          have hw (y : Fin k → C) : 0 ≤ tupleWeight ρ y := Finset.prod_nonneg fun i _ => hm.2.1 _
          have he := tupleMixture D ρ hm k
          rw [he] at hi
          unfold unsupLoss
          rw [he, integral_sum_measure hi]
          simp only [integral_smul_measure, ENNReal.toReal_ofReal (hm.2.1 _), ENNReal.toReal_ofReal (hw _), smul_eq_mul, condUnsupLoss]
        have conditionalUpper {X : Type u} [MeasurableSpace X] {C : Type v} {k d : ℕ}
            (D : C → Measure X) [∀ c, IsProbabilityMeasure (D c)] (c : C) (y : Fin k → C)
            (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) (hinge : Bool) :
            let s := Finset.univ.filter fun i => y i ≠ c
            let t := collisionIdx c y
            condUnsupLoss hinge D k f c y Finset.univ ≤ condUnsupLoss hinge D k f c y s +
              stdLoss hinge t (fun _ => 0) + (1 + 1/Real.log 2) *
                ∫ z, ∑ i ∈ t, |contrastScores f z i| ∂classTupleMeasure D k c y := by
          intro s t
          let μ := classTupleMeasure D k c y
          letI : IsProbabilityMeasure μ := by dsimp [μ,classTupleMeasure]; infer_instance
          have hmeas := hf.1
          have hb (z : X × X × (Fin k → X)) (i : Fin k) : |contrastScores f z i| ≤ 2*R^2 :=
            (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 z.1)
              ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
              ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))
          have hI (a : Finset (Fin k)) := lossIntegrable μ a (contrastScores f) (2*R^2) (by positivity)
            (fun i _ => by unfold contrastScores; fun_prop) (fun z i _ => hb z i) hinge
          let L (a : Finset (Fin k)) (z : X × X × (Fin k → X)) := stdLoss hinge a (contrastScores f z)
          let A (z : X × X × (Fin k → X)) := ∑ i ∈ t, |contrastScores f z i|
          let B := stdLoss hinge t (fun _ => 0)
          let K := 1+1/Real.log 2
          have hA : Integrable A μ := integrable_finsetSum t fun i _ =>
            Integrable.of_bound (C := 2*R^2) (by
              apply Measurable.aestronglyMeasurable
              unfold contrastScores
              fun_prop) (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_abs] using hb z i)
          have hB : Integrable (fun _ : X × X × (Fin k → X) => B) μ := integrable_const _
          have h := integral_mono (hI Finset.univ) (((hI s).add hB).add (hA.const_mul K))
            (fun z => collisionSplit c y (contrastScores f z) hinge)
          change (∫ z, L Finset.univ z ∂μ) ≤ ∫ z, (L s z + B) + K*A z ∂μ at h
          have hs : Integrable (fun z => L s z + B) μ := (hI s).add hB
          rw [integral_add hs (hA.const_mul K), integral_add (hI s) hB, integral_const,
            probReal_univ, one_smul, integral_const_mul] at h
          exact h
        have denominatorIdentities {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c) (hr : HasSum ρ 1)
            (k : ℕ) :
            tupleProb ρ k (fun c y => collisionIdx c y = ∅) = 1 - tauK ρ k ∧
            tupleProb ρ k (fun c y => (collisionIdx c y).card < k) = 1 - tauAll ρ k := by
          constructor
          · have H := complementMass ρ hn hr k (fun c y => (collisionIdx c y).Nonempty)
            have he : (fun c (y : Fin k → C) => ¬ (collisionIdx c y).Nonempty) =
                (fun c y => collisionIdx c y = ∅) := by
              funext c y
              exact propext Finset.not_nonempty_iff_eq_empty
            rw [he] at H
            exact eq_sub_of_add_eq H
          · have H := complementMass ρ hn hr k (fun c y => ∀ i, y i = c)
            have he (c : C) (y : Fin k → C) : (collisionIdx c y).card < k ↔ ¬ ∀ i, y i = c := by
              have hcard := (collisionIdx c y).card_lt_iff_ne_univ
              rw [Fintype.card_fin] at hcard
              rw [hcard]
              apply not_congr
              constructor
              · intro h i
                have hi : i ∈ collisionIdx c y := h.symm ▸ Finset.mem_univ i
                exact (Finset.mem_filter.mp hi).2
              · intro h
                ext i
                simp [collisionIdx,h]
            simpa only [he,tauAll] using eq_sub_of_add_eq H
        have eventMono {C : Type v} (ρ : C → ℝ) (hn : ∀ c, 0 ≤ ρ c) (hr : HasSum ρ 1)
            (k : ℕ) (E F : C → (Fin k → C) → Prop) (h : ∀ c y, E c y → F c y) :
            tupleProb ρ k E ≤ tupleProb ρ k F := by
          let W (c : C) (y : Fin k → C) := ρ c * tupleWeight ρ y
          have hw (c y) : 0 ≤ W c y := mul_nonneg (hn _) (Finset.prod_nonneg fun i _ => hn _)
          have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
            simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hr)
          have hs (c : C) : HasSum (W c) (ρ c) := by simpa [W] using ht.mul_left (ρ c)
          let A (P : C → (Fin k → C) → Prop) (c : C) (y : Fin k → C) := if P c y then W c y else 0
          have hab (P) (c y) : 0 ≤ A P c y ∧ A P c y ≤ W c y := by
            by_cases hp : P c y <;> simp [A,hp,hw]
          have H (P c) := Summable.of_nonneg_of_le (fun y => (hab P c y).1) (fun y => (hab P c y).2) (hs c).summable
          have H' (P) := Summable.of_nonneg_of_le (fun c => tsum_nonneg fun y => (hab P c y).1)
            (fun c => ((H P c).tsum_le_tsum (fun y => (hab P c y).2) (hs c).summable).trans_eq (hs c).tsum_eq) hr.summable
          apply (H' E).tsum_le_tsum _ (H' F)
          intro c
          apply (H E c).tsum_le_tsum _ (H F c)
          intro y
          by_cases he : E c y
          · simp [A,he,h c y he]
          · simpa only [A,if_neg he] using (hab F c y).1
        let baseline {C : Type v} (ρ : C → ℝ) (k : ℕ) (hinge : Bool) :=
          ∑' p : C × (Fin k → C), (ρ p.1 * tupleWeight ρ p.2) *
            stdLoss hinge (collisionIdx p.1 p.2) (fun _ => 0)
        intro X _ C _ k d D ρ hm f R hf hinge hk hτ
        letI (c : C) : IsProbabilityMeasure (D c) := hm.1 c
        let W (p : C × (Fin k → C)) := ρ p.1 * tupleWeight ρ p.2
        have hn (p) : 0 ≤ W p := mul_nonneg (hm.2.1 _) (Finset.prod_nonneg fun i _ => hm.2.1 _)
        have ht : HasSum (fun y : Fin k → C => tupleWeight ρ y) 1 := by
          simpa [tupleWeight] using sumTupleProduct k (fun _ => ρ) (fun _ => 1) (fun _ => hm.2.2)
        have sw : Summable W := hm.2.2.summable.mul_of_nonneg ht.summable hm.2.1
          (fun y => Finset.prod_nonneg fun i _ => hm.2.1 _)
        let s (p : C × (Fin k → C)) := Finset.univ.filter fun i => p.2 i ≠ p.1
        let t (p : C × (Fin k → C)) := collisionIdx p.1 p.2
        let Z (a : Finset (Fin k)) := stdLoss hinge a (fun _ => 0)
        let K := 1+1/Real.log 2
        have hK : 0 ≤ K := by dsimp [K]; positivity
        let U (p : C × (Fin k → C)) (a : Finset (Fin k)) := condUnsupLoss hinge D k f p.1 p.2 a
        let A (p : C × (Fin k → C)) := ∫ z, ∑ i ∈ t p, |contrastScores f z i| ∂classTupleMeasure D k p.1 p.2
        have nn (a : Finset (Fin k)) (v : Fin k → ℝ) : 0 ≤ stdLoss hinge a v := by
          cases hinge
          · apply div_nonneg (Real.log_nonneg _) (Real.log_nonneg (by norm_num))
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
          · change 0 ≤ hingeLoss _ _
            unfold hingeLoss
            split <;> simp
        have hZ (a : Finset (Fin k)) : Z a ≤ Z Finset.univ :=
          maskLoss _ _ (Finset.subset_univ a) _ _
        have hscore (z : X × X × (Fin k → X)) (i : Fin k) : |contrastScores f z i| ≤ 2*R^2 :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 _)
            ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
            ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))
        have hU (p a) : |U p a| ≤ K*(2*R^2)+Z Finset.univ := by
          let μ := classTupleMeasure D k p.1 p.2
          letI : IsProbabilityMeasure μ := by dsimp [μ,classTupleMeasure]; infer_instance
          rw [← Real.norm_eq_abs]
          apply le_trans (norm_integral_le_of_norm_le_const (μ := μ) (C := K*(2*R^2)+Z Finset.univ) ?_) (by simp)
          apply ae_of_all
          intro z
          rw [Real.norm_eq_abs,abs_of_nonneg (nn _ _)]
          apply (sub_le_iff_le_add.mp (abs_le.mp (multiclassLipschitz a (contrastScores f z)
            (fun _ => 0) (2*R^2) (by positivity) (fun i _ => by simpa using hscore z i) hinge)).2).trans
          exact add_le_add le_rfl (hZ a)
        have hA (p) : |A p| ≤ k*(2*R^2) := by
          let μ := classTupleMeasure D k p.1 p.2
          letI : IsProbabilityMeasure μ := by dsimp [μ,classTupleMeasure]; infer_instance
          rw [← Real.norm_eq_abs]
          apply le_trans (norm_integral_le_of_norm_le_const (μ := μ) (C := k*(2*R^2)) ?_) (by simp)
          apply ae_of_all
          intro z
          rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
          calc
            _ ≤ ∑ i ∈ t p, 2*R^2 := Finset.sum_le_sum fun i _ => hscore z i
            _ = ((t p).card:ℝ)*(2*R^2) := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using (t p).card_le_univ : (t p).card ≤ k)) (by positivity)
        have dom (g : C × (Fin k → C) → ℝ) (B : ℝ) (hg : ∀ p, |g p| ≤ B) :
            Summable (fun p => W p * g p) := by
          apply Summable.of_norm_bounded (sw.mul_right B)
          intro p
          simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn p)] using mul_le_mul_of_nonneg_left (hg p) (hn p)
        have sU (a : C × (Fin k → C) → Finset (Fin k)) := dom _ _ fun p => hU p (a p)
        have sZ := dom _ _ fun p => (abs_of_nonneg (nn (t p) (fun _ => 0))).le.trans (hZ (t p))
        have sA := dom _ _ hA
        have idA : (∑' p, W p * A p) = ∑' c, ρ c * ∑' y, tupleWeight ρ y * A (c,y) := by
          rw [sA.tsum_prod]
          apply tsum_congr
          intro c
          rw [← tsum_mul_left]
          exact tsum_congr fun y => mul_assoc _ _ _
        have hA' := populationMatchingDeviation D ρ hm k f R hf
        change (∑' c, ρ c * ∑' y, tupleWeight ρ y * A (c,y)) ≤ _ at hA'
        rw [← idA] at hA'
        have hτ' : tauAll ρ k < 1 := by
          apply lt_of_le_of_lt _ hτ
          apply eventMono ρ hm.2.1 hm.2.2 k
          intro c y hy
          let i : Fin k := ⟨0,by omega⟩
          exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hy i⟩⟩
        have idN : (1-tauAll ρ k)*unsupLossNeq hinge D ρ k f = ∑' p, W p * U p (s p) := by
          unfold unsupLossNeq
          rw [(denominatorIdentities ρ hm.2.1 hm.2.2 k).2,mul_div_cancel₀ _ (sub_pos.mpr hτ').ne',(sU s).tsum_prod]
          apply tsum_congr
          intro c
          apply tsum_congr
          intro y
          by_cases e : (collisionIdx c y).card < k
          · simp only [e,if_true]; rfl
          · have hu : collisionIdx c y = Finset.univ := by
              by_contra h
              exact e (by simpa using (collisionIdx c y).card_lt_iff_ne_univ.mpr h)
            have he : s (c,y) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro i hi
              have h : i ∈ collisionIdx c y := hu ▸ Finset.mem_univ i
              exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h).2
            have hz : U (c,y) ∅ = 0 := by cases hinge <;> simp [U,condUnsupLoss,stdLoss,hingeLoss,logisticLoss,Real.logb]
            simp only [e,if_false,he,hz,mul_zero]
        have mix : unsupLoss hinge D ρ k f = ∑' p, W p * U p Finset.univ :=
          (riskMixture D ρ hm f R hf hinge).trans (tsum_congr fun p => (mul_assoc _ _ _).symm)
        have gle (p) : W p * U p Finset.univ ≤ (W p * U p (s p) + W p * Z (t p)) + K*(W p*A p) := by
          have h := mul_le_mul_of_nonneg_left (conditionalUpper D p.1 p.2 f R hf hinge) (hn p)
          change W p * U p Finset.univ ≤ W p*(U p (s p) + Z (t p) + K*A p) at h
          linarith only [h]
        rw [mix,idN]
        calc
          _ ≤ _ := (sU (fun _ => Finset.univ)).tsum_le_tsum gle (((sU s).add sZ).add (sA.mul_left K))
          _ = (∑' p, W p*U p (s p)) + baseline ρ k hinge + K*(∑' p, W p*A p) := by
            rw [((sU s).add sZ).tsum_add (sA.mul_left K),(sU s).tsum_add sZ,tsum_mul_left]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hA' hK
            dsimp only [K] at h ⊢
            linarith only [h])
  hfinite : ∀ {Z ι : Type u} [MeasurableSpace Z] [Nonempty Z] [Fintype ι] [Nonempty ι]
      (μ : Measure Z) [IsProbabilityMeasure μ] (a : ι → Z → ℝ) (ha : ∀ i, Measurable (a i))
      (B : ℝ) (hB : 0 < B) (hb : ∀ i z, |a i z| ≤ B) (m : ℕ) (hm : 0 < m)
      (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1),
      let gap (S : Fin m → Z) := Finset.univ.sup' Finset.univ_nonempty (fun i =>
        m*(∫ z, a i z ∂μ) - ∑ j, a i (S j))
      let rad (S : Fin m → Z) := (fun (Ω : Type) [Fintype Ω] (H : Ω → ℝ) => (∑ ω, H ω) / Fintype.card Ω) (Fin m → Bool) (fun s =>
        Finset.univ.sup' Finset.univ_nonempty (fun i => (fun {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) => ∑ i, if s i then v i else -v i) (fun j => a i (S j)) s))
      Measure.pi (fun _ : Fin m => μ) {S | 12*B*Real.sqrt (m*Real.log (1/δ)) < gap S - 2*rad S} ≤ ENNReal.ofReal δ := by
    classical
    as_aux_lemma =>
      try? => first_par
      | exact (by
        let Q {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) :=
          ∑ i, (if s i then v i else -v i)
        let avg (Ω : Type) [Fintype Ω] (H : Ω → ℝ) := (∑ ω, H ω) / Fintype.card Ω
        have hsplit {n : ℕ} (v : Fin (n+1) → ℝ) (P : ℝ → ℝ) :
            ∑ s, P (Q v s) = ∑ t : Fin n → Bool,
              (P (v 0 + Q (fun i => v i.succ) t) + P (-v 0 + Q (fun i => v i.succ) t)) := by
          rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun s => P (Q v s)),
            Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl
          intro t _
          rw [Fintype.sum_bool]
          simp [Fin.consEquiv, Q, Fin.sum_univ_succ]
        have avg_mono {Ω : Type} [Fintype Ω] {H H' : Ω → ℝ} (h : ∀ ω, H ω ≤ H' ω) :
            avg Ω H ≤ avg Ω H' :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)
        have hswap {Z : Type u} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
            {n : ℕ} (s : Fin n → Bool) :
            let ν := Measure.pi (fun _ : Fin n => μ)
            MeasurePreserving (fun p : (Fin n → Z) × (Fin n → Z) =>
              ((fun i => if s i then p.2 i else p.1 i), (fun i => if s i then p.1 i else p.2 i)))
              (ν.prod ν) (ν.prod ν) := by
          let e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
          have he := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n)
            (fun _ => μ) (fun _ => μ)
          let flip (i : Fin n) (p : Z × Z) := if s i then p.swap else p
          have hf (i : Fin n) : MeasurePreserving (flip i) (μ.prod μ) (μ.prod μ) := by
            cases h : s i
            · rw [show flip i = id by funext p; simp [flip,h]]
              exact MeasurePreserving.id _
            · simpa [flip,h] using (Measure.measurePreserving_swap (μ := μ) (ν := μ))
          have h := he.comp ((measurePreserving_pi _ _ hf).comp (he.symm _))
          convert h using 1
          funext p
          apply Prod.ext <;> funext i <;> cases hsi : s i <;> simp [Function.comp_def, flip, hsi,
            MeasurableEquiv.arrowProdEquivProdArrow]
        have hmaxI {ι Y : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace Y] (ν' : Measure Y) (a : ι → Y → ℝ)
            (ha : ∀ i, Integrable (a i) ν') (hma : ∀ i, Measurable (a i)) :
            Integrable (fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => a i y)) ν' := by
          refine (integrable_finsetSum Finset.univ (fun i _ => (ha i).norm)).mono'
            (by
            have hm := Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hma i)
            simpa only [← Finset.sup'_apply] using hm.aestronglyMeasurable) ?_
          apply ae_of_all
          intro y
          obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => a i y)
          rw [hi]
          exact Finset.single_le_sum (fun j _ => norm_nonneg (a j y)) (Finset.mem_univ i)
        have hghost {ι Z : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace Z]
            (μ : Measure Z) [IsProbabilityMeasure μ] (ℓ : ι → Z → ℝ)
            (hℓ : ∀ i, Measurable (ℓ i)) (B : ℝ) (hb : ∀ i z, |ℓ i z| ≤ B)
            (m : ℕ) (hm : 0 < m) :
            let ν := Measure.pi fun _ : Fin m => μ
            let E := fun (S : Fin m → Z) i => ∑ j, ℓ i (S j)
            let G := fun S => Finset.univ.sup' Finset.univ_nonempty (fun i => m * (∫ z, ℓ i z ∂μ) - E S i)
            let H := fun p : (Fin m → Z) × (Fin m → Z) =>
              Finset.univ.sup' Finset.univ_nonempty (fun i => E p.2 i - E p.1 i)
            ∫ S, G S ∂ν ≤ ∫ p, H p ∂(ν.prod ν) := by
          dsimp only
          let ν := Measure.pi fun _ : Fin m => μ
          let E := fun (S : Fin m → Z) i => ∑ j, ℓ i (S j)
          let pop := fun i => (m : ℝ) * ∫ z, ℓ i z ∂μ
          let G := fun S => Finset.univ.sup' Finset.univ_nonempty (fun i => pop i - E S i)
          let H := fun p : (Fin m → Z) × (Fin m → Z) =>
            Finset.univ.sup' Finset.univ_nonempty (fun i => E p.2 i - E p.1 i)
          have hmE (i) : Measurable (fun S => E S i) := Finset.measurable_sum _ (fun j _ => (hℓ i).comp (measurable_pi_apply j))
          have li (i) : Integrable (ℓ i) μ := Integrable.of_bound (hℓ i).aestronglyMeasurable B
            (ae_of_all _ fun z => by simpa using hb i z)
          have hevi (i) (j : Fin m) : Integrable (fun S : Fin m → Z => ℓ i (S j)) ν :=
            integrable_comp_eval (li i)
          have hiE (i) : Integrable (fun S => E S i) ν := integrable_finsetSum _ fun j _ => hevi i j
          have hex (i) : ∫ S, E S i ∂ν = pop i := by
            unfold E
            rw [integral_finsetSum _ (fun j _ => hevi i j)]
            have he (j : Fin m) : (∫ S : Fin m → Z, ℓ i (S j) ∂ν) = ∫ z, ℓ i z ∂μ :=
              integral_comp_eval (hℓ i).aestronglyMeasurable
            simp [he,pop]
          have hiH : Integrable H (ν.prod ν) := hmaxI _ _ (fun i =>
            (measurePreserving_snd.integrable_comp_of_integrable (hiE i)).sub (measurePreserving_fst.integrable_comp_of_integrable (hiE i)))
            (fun i => ((hmE i).comp measurable_snd).sub ((hmE i).comp measurable_fst))
          have hiG : Integrable G ν := hmaxI _ _ (fun i => (integrable_const _).sub (hiE i))
            (fun i => measurable_const.sub (hmE i))
          change ∫ S, G S ∂ν ≤ ∫ p, H p ∂(ν.prod ν)
          rw [integral_prod H hiH]
          apply integral_mono hiG hiH.integral_prod_left
          intro S
          apply Finset.sup'_le
          intro i _
          rw [← hex]
          have heq : (∫ t, E t i - E S i ∂ν) = (∫ t, E t i ∂ν) - E S i := by
            rw [integral_sub (hiE i) (integrable_const _), integral_const]
            simp [ν]
          rw [← heq]
          exact integral_mono ((hiE i).sub (integrable_const _))
            (hmaxI ν (fun i t => E t i - E S i) (fun i => (hiE i).sub (integrable_const _)) (fun i => (hmE i).sub measurable_const))
            (fun t => Finset.le_sup' (fun k => E t k - E S k) (Finset.mem_univ i))
        have hsupdiff {ι : Type u} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) {c : ℝ}
            (h : ∀ i, |x i - y i| ≤ c) :
            |Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.sup' Finset.univ_nonempty y| ≤ c := by
          obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
          obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
          have h1 := Finset.le_sup' y (Finset.mem_univ i)
          have h2 := Finset.le_sup' x (Finset.mem_univ j)
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (h j)).1, (abs_le.mp (h i)).2]
        have hboundedRad {Z ι : Type u} [Fintype ι] [Nonempty ι] (ℓ : ι → Z → ℝ)
            (B : ℝ) (hℓ : ∀ i z, |ℓ i z| ≤ B) {m : ℕ} (S : Fin m → Z) (k : Fin m) (z : Z) :
            let r := fun (T : Fin m → Z) => avg (Fin m → Bool) (fun s => Finset.univ.sup'
              Finset.univ_nonempty (fun i => ∑ j, (if s j then (1:ℝ) else -1) * ℓ i (T j)))
            |r (Function.update S k z) - r S| ≤ 2*B := by
          let val (T : Fin m → Z) (s : Fin m → Bool) i :=
            ∑ j, (if s j then (1:ℝ) else -1) * ℓ i (T j)
          have h (s : Fin m → Bool) : |Finset.univ.sup' Finset.univ_nonempty (val (Function.update S k z) s) -
              Finset.univ.sup' Finset.univ_nonempty (val S s)| ≤ 2*B := by
            apply hsupdiff
            intro i
            unfold val
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
            · rw [Function.update_self, ← mul_sub, abs_mul]
              have h' := (abs_sub (ℓ i z) (ℓ i (S k))).trans (add_le_add (hℓ i z) (hℓ i (S k)))
              cases s k <;> simp <;> linarith
            · intro j _ hj
              rw [Function.update_of_ne hj, sub_self]
            · simp
          dsimp only [avg]
          rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → Bool))), ← Finset.sum_sub_distrib]
          apply (div_le_iff₀ (by positivity)).2
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          simpa [mul_comm, val] using Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s)
        have hsym {ι Z : Type u} [Fintype ι] [Nonempty ι] [MeasurableSpace Z]
            (μ : Measure Z) [IsProbabilityMeasure μ] (ℓ : ι → Z → ℝ)
            (hℓ : ∀ i, Measurable (ℓ i)) (B : ℝ) (hb : ∀ i z, |ℓ i z| ≤ B)
            (m : ℕ) (hm : 0 < m) :
            let ν := Measure.pi fun _ : Fin m => μ
            let gap := fun S : Fin m → Z => Finset.univ.sup' Finset.univ_nonempty
              (fun i => m * (∫ z, ℓ i z ∂μ) - ∑ j, ℓ i (S j))
            let rad := fun S : Fin m → Z => avg (Fin m → Bool) (fun s =>
                Finset.univ.sup' Finset.univ_nonempty (fun i => Q (fun j => ℓ i (S j)) s))
            ∫ S, gap S ∂ν ≤ 2 * ∫ S, rad S ∂ν := by
          let ν := Measure.pi fun _ : Fin m => μ
          let η := ν.prod ν
          let sign (b : Bool) := if b then (1:ℝ) else -1
          let U (s : Fin m → Bool) (S : Fin m → Z) i := ∑ j, sign (s j)*ℓ i (S j)
          let P s (S : Fin m → Z) := Finset.univ.sup' Finset.univ_nonempty (U s S)
          let D s (p : (Fin m → Z) × (Fin m → Z)) := Finset.univ.sup' Finset.univ_nonempty
            (fun i => U s p.1 i - U s p.2 i)
          let H (p : (Fin m → Z) × (Fin m → Z)) := Finset.univ.sup' Finset.univ_nonempty
            (fun i => (∑ j, ℓ i (p.2 j)) - ∑ j, ℓ i (p.1 j))
          have hi (i) : Integrable (ℓ i) μ := Integrable.of_bound (hℓ i).aestronglyMeasurable B
            (ae_of_all _ fun z => by simpa using hb i z)
          have hiU s i : Integrable (fun S => U s S i) ν := integrable_finsetSum _ fun j _ =>
            (integrable_comp_eval (i := j) (hi i)).const_mul _
          have hmU s i : Measurable (fun S => U s S i) :=
            Finset.measurable_sum _ fun j _ => ((hℓ i).comp (measurable_pi_apply j)).const_mul _
          have hiP s : Integrable (P s) ν := hmaxI _ _ (hiU s) (hmU s)
          have hmH : Measurable H := by
            let E (S : Fin m → Z) i := ∑ j, ℓ i (S j)
            have he i : Measurable (fun S => E S i) := Finset.measurable_sum _ fun j _ => (hℓ i).comp (measurable_pi_apply j)
            have h := Finset.measurable_sup' Finset.univ_nonempty (fun i _ => ((he i).comp measurable_snd).sub ((he i).comp measurable_fst))
            convert h using 1
            ext p
            simp [H,Finset.sup'_apply,E]
          have hiD s : Integrable (D s) η := hmaxI _ _
            (fun i => (measurePreserving_fst.integrable_comp_of_integrable (hiU s i)).sub
              (measurePreserving_snd.integrable_comp_of_integrable (hiU s i)))
            (fun i => ((hmU s i).comp measurable_fst).sub ((hmU s i).comp measurable_snd))
          have hs s : (∫ p, D s p ∂η) = ∫ p, H p ∂η := by
            let swap := fun p : (Fin m → Z) × (Fin m → Z) =>
              ((fun j => if s j then p.2 j else p.1 j), fun j => if s j then p.1 j else p.2 j)
            have hp : MeasurePreserving swap η η := hswap μ s
            have he : D s = H ∘ swap := by
              funext p
              apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
              funext i
              dsimp only [H,D,swap,U,Function.comp_def]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro j _
              cases s j <;> simp [sign] <;> ring
            rw [he]
            calc
              _ = ∫ p, H p ∂Measure.map swap η := (integral_map hp.measurable.aemeasurable hmH.aestronglyMeasurable).symm
              _ = _ := by rw [hp.map_eq]
          let RAD S := avg (Fin m → Bool) (fun s => P s S)
          have hiR : Integrable RAD ν := (integrable_finsetSum _ (fun s _ => hiP s)).div_const _
          have hpoint (p) : avg (Fin m → Bool) (fun s => D s p) ≤ RAD p.1 + RAD p.2 := by
            let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
              { toFun := fun s j => !(s j)
                invFun := fun s j => !(s j)
                left_inv := fun s => by funext j; simp
                right_inv := fun s => by funext j; simp }
            have hf (s) (i) : U (e s) p.2 i = - U s p.2 i := by
              unfold U
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro j _
              change sign (!(s j)) * _ = -(sign (s j) * _)
              cases s j <;> simp [sign]
            have hp (s) : D s p ≤ P s p.1 + P (e s) p.2 := by
              apply Finset.sup'_le
              intro i _
              rw [sub_eq_add_neg, ← hf]
              exact add_le_add (Finset.le_sup' (U s p.1) (Finset.mem_univ i)) (Finset.le_sup' (U (e s) p.2) (Finset.mem_univ i))
            apply (avg_mono hp).trans_eq
            simp only [RAD,avg,Finset.sum_add_distrib, add_div]
            rw [e.sum_comp (fun s => P s p.2)]
          apply (hghost μ ℓ hℓ B hb m hm).trans
          have hI : (∫ p, H p ∂η) = ∫ p, avg (Fin m → Bool) (fun s => D s p) ∂η := by
            dsimp only [avg]
            rw [integral_div, integral_finsetSum _ (fun s _ => hiD s)]
            simp [hs]
          change (∫ p, H p ∂η) ≤ _
          rw [hI]
          have hh := integral_mono ((integrable_finsetSum _ (fun s _ => hiD s)).div_const _)
            ((measurePreserving_fst.integrable_comp_of_integrable hiR).add (measurePreserving_snd.integrable_comp_of_integrable hiR)) hpoint
          apply hh.trans_eq
          change (∫ p, RAD p.1 + RAD p.2 ∂(ν.prod ν)) = _
          have hfi : Integrable (fun p : (Fin m → Z) × (Fin m → Z) => RAD p.1) (ν.prod ν) :=
            measurePreserving_fst.integrable_comp_of_integrable hiR
          have hsi : Integrable (fun p : (Fin m → Z) × (Fin m → Z) => RAD p.2) (ν.prod ν) :=
            measurePreserving_snd.integrable_comp_of_integrable hiR
          rw [integral_add hfi hsi]
          rw [integral_fun_fst RAD, integral_fun_snd RAD, probReal_univ, one_smul, ← two_mul]
          congr 1
          apply integral_congr_ae
          apply ae_of_all
          intro S
          apply congrArg (avg (Fin m → Bool))
          funext s
          apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
          funext i
          apply Finset.sum_congr rfl
          intro j _
          cases s j <;> simp [sign]
        have hmgf {Z : Type u} [MeasurableSpace Z] [Nonempty Z] (μ : Measure Z) [IsProbabilityMeasure μ]
            (c t B : ℝ) (hc : 0 ≤ c) (m : ℕ) (G : (Fin m → Z) → ℝ)
            (hm : Measurable G) (hb : ∀ S, |G S| ≤ B)
            (hd : ∀ S k z, |G S - G (Function.update S k z)| ≤ c) :
            let ν := Measure.pi fun _ : Fin m => μ
            (∫ S, Real.exp (t*G S) ∂ν) ≤ Real.exp (t * (∫ S, G S ∂ν) + m*c^2*t^2/2) := by
          induction m with
          | zero =>
            let s : Fin 0 → Z := fun i => Fin.elim0 i
            have he (f : (Fin 0 → Z) → ℝ) :
                (∫ x, f x ∂Measure.pi (fun _ : Fin 0 => μ)) = f s := by
              calc
                _ = ∫ _x, f s ∂Measure.pi (fun _ : Fin 0 => μ) :=
                  integral_congr_ae (ae_of_all _ fun x => congrArg f (Subsingleton.elim x s))
                _ = _ := by simp
            dsimp only
            rw [he,he]
            simp
          | succ n ih =>
            let ν := Measure.pi fun _ : Fin n => μ
            let ν' := Measure.pi fun _ : Fin (n+1) => μ
            let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Z) 0).symm
            have hpres : MeasurePreserving e (μ.prod ν) ν' :=
              (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm _
            let U (x : Z) (s : Fin n → Z) := G (Fin.cons x s)
            have he (x s) : G (e (x,s)) = U x s := by
              change G ((0 : Fin (n+1)).insertNth x s) = _
              rw [Fin.insertNth_zero']
            have hme : Measurable (fun p : Z × (Fin n → Z) => U p.1 p.2) := by
              simpa only [Function.comp_def, he] using hm.comp e.measurable
            have hmU x : Measurable (U x) := hme.comp (measurable_const.prodMk measurable_id)
            have hi : Integrable G ν' := Integrable.of_bound hm.aestronglyMeasurable B
              (ae_of_all _ fun S => by simpa using hb S)
            have hiU : Integrable (fun p : Z × (Fin n → Z) => U p.1 p.2) (μ.prod ν) := by
              simpa only [Function.comp_def,he] using hpres.integrable_comp_of_integrable hi
            have hiUx x : Integrable (U x) ν := Integrable.of_bound (hmU x).aestronglyMeasurable B
              (ae_of_all _ fun s => by simpa [U] using hb (Fin.cons x s))
            let A x := ∫ s, U x s ∂ν
            have hA : StronglyMeasurable A := hme.stronglyMeasurable.integral_prod_right'
            have hsplit (f : (Fin (n+1) → Z) → ℝ) (hf : Integrable f ν') :
                (∫ S, f S ∂ν') = ∫ x, ∫ s, f (e (x,s)) ∂ν ∂μ := by
              rw [← hpres.integral_comp' f]
              exact integral_prod _ (hpres.integrable_comp_of_integrable hf)
            have hmean : (∫ x, A x ∂μ) = ∫ S, G S ∂ν' := by
              rw [hsplit G hi]
              simp only [he,A]
            let x₀ := Classical.arbitrary Z
            have hosc x : |A x - A x₀| ≤ c := by
              dsimp only [A]
              rw [← integral_sub (hiUx _) (hiUx _)]
              apply (abs_integral_le_integral_abs).trans
              calc
                _ ≤ ∫ _s : Fin n → Z, c ∂ν := by
                  apply integral_mono ((hiUx x).sub (hiUx x₀)).abs (integrable_const _)
                  intro s
                  simpa [U, Fin.update_cons_zero] using hd (Fin.cons x s) 0 x₀
                _ = _ := by simp [ν]
            have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hA.measurable.aemeasurable
              (a := A x₀-c) (b := A x₀+c) (ae_of_all μ (fun x => by
                have h := abs_le.mp (hosc x)
                constructor <;> linarith [h.1,h.2]))
            let α := ∫ x, A x ∂μ
            have hh := hsub.mgf_le t
            change (∫ x, Real.exp (t*(A x-α)) ∂μ) ≤ _ at hh
            push_cast at hh
            have hp : ‖A x₀ + c - (A x₀ - c)‖ / 2 = c := by
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
              ring
            rw [hp] at hh
            have hexp : Integrable (fun S => Real.exp (t * G S)) ν' :=
              ProbabilityTheory.integrable_exp_mul_of_mem_Icc hm.aemeasurable
                (ae_of_all _ fun S => abs_le.mp (hb S))
            change (∫ S, Real.exp (t*G S) ∂ν') ≤ _
            rw [hsplit _ hexp]
            simp only [he]
            let C := n*c^2*t^2/2
            have hfactor x : Real.exp (t*A x + C) = Real.exp (t*α+C) * Real.exp (t*(A x-α)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc
              _ ≤ ∫ x, Real.exp (t*A x + C) ∂μ := by
                apply integral_mono
                · exact (hpres.integrable_comp_of_integrable hexp).integral_prod_left |>.congr
                    (ae_of_all _ (fun x => by simp [Function.comp_def,he]))
                · simp_rw [hfactor]
                  exact (hsub.integrable_exp_mul t).const_mul _
                · intro x
                  exact ih (U x) (hmU x) (fun s => hb _) (fun s k z => by
                    simpa [U,Fin.cons_update] using hd (Fin.cons x s) k.succ z)
              _ = Real.exp (t*α+C) * ∫ x, Real.exp (t*(A x-α)) ∂μ := by simp_rw [hfactor]; rw [integral_const_mul]
              _ ≤ Real.exp (t*α+C) * Real.exp (c^2*t^2/2) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
              _ = _ := by rw [← Real.exp_add, ← hmean]; congr 1; dsimp [C,α]; push_cast; ring
        have htail {Z : Type u} [MeasurableSpace Z] [Nonempty Z] (μ : Measure Z) [IsProbabilityMeasure μ]
            (m : ℕ) (hm : 0 < m) (G : (Fin m → Z) → ℝ)
            (hG : Measurable G) (B c : ℝ) (hc : 0 < c) (hb : ∀ S, |G S| ≤ B)
            (hd : ∀ S k z, |G S - G (Function.update S k z)| ≤ c)
            (hmean : (∫ S, G S ∂Measure.pi (fun _ : Fin m => μ)) ≤ 0)
            (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
            Measure.pi (fun _ : Fin m => μ) {S | 2*c*Real.sqrt (m*Real.log (1/δ)) < G S} ≤ ENNReal.ofReal δ := by
          let ν := Measure.pi (fun _ : Fin m => μ)
          let r := Real.sqrt (m * Real.log (1/δ))
          let t := r / (m*c)
          have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
          have hl : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
          have hr : r^2 = m * Real.log (1/δ) := Real.sq_sqrt (mul_nonneg hm'.le hl)
          have ht : 0 ≤ t := by dsimp only [t,r]; positivity
          have hi : Integrable (fun S => Real.exp (t*G S)) ν :=
            ProbabilityTheory.integrable_exp_mul_of_mem_Icc hG.aemeasurable (ae_of_all _ fun S => abs_le.mp (hb S))
          have hp := ProbabilityTheory.measure_ge_le_exp_mul_mgf (2*c*r) ht hi
          have hg := hmgf μ c t B hc.le m G hG hb hd
          have h0 : t * (∫ S, G S ∂ν) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hmean
          have he : -t * (2*c*r) + m*c^2*t^2/2 = -(3/2)*Real.log (1/δ) := by
            calc
              _ = -(3/2) * (r^2 / m) := by dsimp only [t]; field_simp [hm'.ne',hc.ne']; ring
              _ = _ := by rw [hr]; field_simp
          have hreal : ν.real {S | 2*c*r ≤ G S} ≤ δ := by
            apply hp.trans
            change Real.exp _ * (∫ S, Real.exp (t*G S) ∂ν) ≤ _
            apply (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans
            rw [← Real.exp_add, ← Real.exp_log hδ]
            apply Real.exp_le_exp.mpr
            change _ + (t*(∫ S, G S ∂ν) + _) ≤ _
            rw [one_div,Real.log_inv] at he hl
            linarith
          change ν {S | 2*c*r < G S} ≤ _
          apply (measure_mono (μ := ν) (s := {S | 2*c*r < G S}) (t := {S | 2*c*r ≤ G S}) (fun S (h : 2*c*r < G S) => h.le)).trans
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hreal
        intro Z ι _ _ _ _ μ _ a ha B hB hb m hm δ hδ hδ'
        let E (S : Fin m → Z) i := ∑ j, a i (S j)
        let pop i := (m:ℝ)*(∫ z, a i z ∂μ)
        let gap (S : Fin m → Z) := Finset.univ.sup' Finset.univ_nonempty (fun i => pop i - E S i)
        let U (s : Fin m → Bool) (S : Fin m → Z) i := Q (fun j => a i (S j)) s
        let P s S := Finset.univ.sup' Finset.univ_nonempty (U s S)
        let rad (S : Fin m → Z) := avg _ (fun s => P s S)
        let G (S : Fin m → Z) := gap S - 2*rad S
        let ν := Measure.pi (fun _ : Fin m => μ)
        have hi (i) : Integrable (a i) μ := Integrable.of_bound (ha i).aestronglyMeasurable B
          (ae_of_all _ fun z => by simpa using hb i z)
        have he (i) : Measurable (fun S => E S i) := Finset.measurable_sum _ fun j _ => (ha i).comp (measurable_pi_apply j)
        have hp (s : Fin m → Bool) i : Measurable (fun S => U s S i) := by
          apply Finset.measurable_sum
          intro j _
          have hv : Measurable (fun S : Fin m → Z => a i (S j)) := (ha i).comp (measurable_pi_apply j)
          cases h : s j
          · simp only [h,Bool.false_eq_true,ite_false]
            exact measurable_neg.comp hv
          · simpa only [h,ite_true] using hv
        have maxM {Y : Type u} [MeasurableSpace Y] (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i)) :
            Measurable (fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => f i y)) := by
          have h := Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i)
          simpa only [← Finset.sup'_apply] using h
        have hgM : Measurable gap := maxM _ (fun i => measurable_const.sub (he i))
        have hpM (s) : Measurable (P s) := maxM _ (hp s)
        have hrM : Measurable rad := (Finset.measurable_sum _ (fun s _ => hpM s)).div_const _
        have hsum (v : Fin m → ℝ) (h : ∀ j, |v j| ≤ B) : |∑ j, v j| ≤ m*B :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))
        have hpop i : |pop i| ≤ m*B := by
          dsimp only [pop]
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply abs_integral_le_integral_abs.trans
          simpa using integral_mono (hi i).abs (integrable_const B) (hb i)
        have hsupB (v : ι → ℝ) (C : ℝ) (h : ∀ i, |v i| ≤ C) :
            |Finset.univ.sup' Finset.univ_nonempty v| ≤ C := by
          obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
          simpa only [he] using h i
        have hgB (S) : |gap S| ≤ 2*(m*B) := by
          apply hsupB
          intro i
          exact (abs_sub _ _).trans ((add_le_add (hpop i) (hsum _ (fun j => hb i (S j)))).trans_eq (by ring))
        have hpB s S : |P s S| ≤ m*B := by
          apply hsupB
          intro i
          apply hsum
          intro j
          cases h : s j <;> simpa [h] using hb i (S j)
        have hrB S : |rad S| ≤ m*B := by
          dsimp only [rad,avg]
          rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → Bool)))]
          apply (div_le_iff₀ (by positivity)).2
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpB s S)
        have hgb S : |G S| ≤ 4*(m*B) := by
          apply (abs_sub _ _).trans
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
          linarith [hgB S,hrB S]
        have hmean : ∫ S, G S ∂ν ≤ 0 := by
          have h := hsym μ a ha B hb m hm
          have hiG := Integrable.of_bound (μ := ν) hgM.aestronglyMeasurable _ (ae_of_all _ (fun S => by simpa using hgB S))
          have hiR := Integrable.of_bound (μ := ν) hrM.aestronglyMeasurable _ (ae_of_all _ (fun S => by simpa using hrB S))
          change ∫ S, gap S ∂ν ≤ 2*∫ S, rad S ∂ν at h
          dsimp only [G]
          rw [integral_sub hiG (hiR.const_mul _), integral_const_mul]
          linarith
        have hd S k z : |G S - G (Function.update S k z)| ≤ 6*B := by
          let T := Function.update S k z
          have hg : |gap S - gap T| ≤ 2*B := by
            apply hsupdiff
            intro i
            rw [show pop i - E S i - (pop i - E T i) = E T i - E S i by ring]
            dsimp only [E,T]
            rw [← Finset.sum_sub_distrib,Finset.sum_eq_single k]
            · rw [Function.update_self]
              linarith [abs_sub (a i z) (a i (S k)), hb i z, hb i (S k)]
            · intro j _ hj; rw [Function.update_of_ne hj,sub_self]
            · simp
          have hr := hboundedRad a B hb S k z
          have he (S' : Fin m → Z) : rad S' = avg (Fin m → Bool) (fun s => Finset.univ.sup'
              Finset.univ_nonempty (fun i => ∑ j, (if s j then (1:ℝ) else -1)*a i (S' j))) := by
            apply congrArg (avg _)
            funext s
            apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
            funext i
            apply Finset.sum_congr rfl
            intro j _
            cases s j <;> simp
          dsimp only at hr
          rw [← he, ← he] at hr
          change |rad T - rad S| ≤ 2*B at hr
          change |(gap S-2*rad S) - (gap T-2*rad T)| ≤ _
          rw [abs_le] at hg hr ⊢
          constructor <;> linarith [hg.1,hg.2,hr.1,hr.2]
        have h := htail μ m hm G (hgM.sub (hrM.const_mul _)) _ (6*B) (by positivity) hgb hd hmean δ hδ hδ'
        simpa only [show 2*(6*B)=12*B by ring] using h)
  hrad : ∀ {X : Type u} [MeasurableSpace X] {d M k : ℕ} (F : Set (X → Rep d))
      {R : ℝ} (hR : 0 ≤ R) (hF : ∀ f ∈ F, IsBoundedRep f R) (hinge : Bool)
      (S : Fin M → X × X × (Fin k → X)) {ι : Type u} [Fintype ι] [Nonempty ι]
      (f : ι → F),
      (fun (Ω : Type) [Fintype Ω] (H : Ω → ℝ) => (∑ ω, H ω) / Fintype.card Ω) (Fin M → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i =>
        ∑ j, if s j then stdLoss hinge Finset.univ (contrastScores (f i).1 (S j))
             else -stdLoss hinge Finset.univ (contrastScores (f i).1 (S j)))) ≤
        (32*(1 + 1 / Real.log 2)*R)*rademacherAvg F S := by
    classical
    as_aux_lemma =>
      try? => first_par
      | exact (by
        let Q {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) :=
          ∑ i, (if s i then v i else -v i)
        let avg (Ω : Type) [Fintype Ω] (H : Ω → ℝ) := (∑ ω, H ω) / Fintype.card Ω
        have logSupportingPlane {ι : Type} (s : Finset ι) (m v : ι → ℝ) :
            (∑ i ∈ s, Real.exp (-m i) * (m i - v i)) ≤
              (1 + ∑ i ∈ s, Real.exp (-m i)) *
                (Real.log (1 + ∑ i ∈ s, Real.exp (-v i)) -
                 Real.log (1 + ∑ i ∈ s, Real.exp (-m i))) := by
          let Z (u : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-u i)
          have hZ (u) : 0 < Z u := by dsimp [Z]; positivity
          let b := Real.log (Z v) - Real.log (Z m)
          have hscale : Real.exp (-b) * Z v = Z m := by
            dsimp [b]
            rw [neg_sub, Real.exp_sub, Real.exp_log (hZ m), Real.exp_log (hZ v)]
            exact div_mul_cancel₀ _ (hZ v).ne'
          have h (i) : Real.exp (-m i) * (m i - v i - b + 1) ≤
              Real.exp (-b) * Real.exp (-v i) := by
            refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          have H := Finset.sum_le_sum (s := s) fun i _ => h i
          have hd (i) : Real.exp (-m i) * (m i - v i - b + 1) =
              Real.exp (-m i) * (m i - v i) - Real.exp (-m i) * b + Real.exp (-m i) := by ring
          simp_rw [hd] at H
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum] at H
          change Real.exp (-b) * (1 + ∑ i ∈ s, Real.exp (-v i)) =
            1 + ∑ i ∈ s, Real.exp (-m i) at hscale
          change _ ≤ (1 + ∑ i ∈ s, Real.exp (-m i)) * b
          nlinarith only [H,hscale,Real.add_one_le_exp (-b)]
        have multiclassLipschitz {ι : Type} (s : Finset ι) (u v : ι → ℝ)
            (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, |u i - v i| ≤ r) (hinge : Bool) :
            |stdLoss hinge s u - stdLoss hinge s v| ≤ (1 + 1 / Real.log 2) * r := by
          have oneSide (a b : ι → ℝ) (hab : ∀ i ∈ s, a i - b i ≤ r) :
              stdLoss hinge s b - stdLoss hinge s a ≤ (1 + 1 / Real.log 2) * r := by
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            cases hinge
            · let Z (g : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-g i)
              have hZ : 0 < Z b := by dsimp [Z]; positivity
              have H := logSupportingPlane s b a
              have hs : -(∑ i ∈ s, Real.exp (-b i) * r) ≤ ∑ i ∈ s, Real.exp (-b i) * (b i - a i) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_le_sum fun i hi => by
                  rw [← mul_neg]
                  exact mul_le_mul_of_nonneg_left (by linarith only [hab i hi]) (Real.exp_pos _).le
              rw [← Finset.sum_mul] at hs
              have hlog : Real.log (Z b) - Real.log (Z a) ≤ r := by
                apply le_of_mul_le_mul_left (a := Z b) _ hZ
                change _ ≤ (1 + ∑ i ∈ s, Real.exp (-b i)) * r
                dsimp [Z]
                nlinarith only [hs.trans H, hr]
              change Real.log (Z b) / Real.log 2 - Real.log (Z a) / Real.log 2 ≤ _
              rw [← sub_div]
              refine (div_le_div_of_nonneg_right hlog hl2.le).trans ?_
              rw [add_mul, one_mul, one_div, div_eq_mul_inv, mul_comm r]
              linarith
            · change hingeLoss s b - hingeLoss s a ≤ _
              have hh : hingeLoss s b ≤ hingeLoss s a + r := by
                by_cases hs : s.Nonempty
                · simp only [hingeLoss,dif_pos hs]
                  apply max_le
                  · positivity
                  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs (fun j => -b j)
                    rw [he]
                    linarith only [hab i hi, Finset.le_sup' (fun j => -a j) hi,
                      le_max_right (0 : ℝ) (1 + s.sup' hs (fun j => -a j))]
                · simpa [hingeLoss,hs] using hr
              have : 0 ≤ 1 / Real.log 2 * r := by positivity
              rw [add_mul,one_mul]
              linarith
          exact abs_sub_le_iff.mpr ⟨oneSide v u (fun i hi => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h i hi))),
            oneSide u v (fun i hi => (le_abs_self _).trans (h i hi))⟩
        have hdiff {d : ℕ} (x y z x' y' z' : Rep d) (R : ℝ)
            (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) (hx : ‖x'‖ ≤ R) :
            |inner ℝ x (y-z) - inner ℝ x' (y'-z')| ≤
              ‖x-x'‖*(R+R) + R*(‖y-y'‖+‖z-z'‖) := by
          have he : inner ℝ x (y-z) - inner ℝ x' (y'-z') =
              inner ℝ (x-x') (y-z) + inner ℝ x' ((y-y')-(z-z')) := by
            simp only [inner_sub_left, inner_sub_right]
            ring
          rw [he]
          apply (abs_add_le _ _).trans
          apply add_le_add
          · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add hy hz)) (norm_nonneg _))
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul hx (norm_sub_le _ _) (norm_nonneg _) ((norm_nonneg _).trans hx))
      
        let flat {X : Type u} {d k : ℕ} (z : X × X × (Fin k → X)) (f : X → Rep d)
            (t : Fin ((k+2)*d)) :=
          let p : Fin (k+2) × Fin d := finProdFinEquiv.symm t
          (f (tuplePoints z p.1)) p.2
        have htuple {X : Type u} [MeasurableSpace X] {d k : ℕ} {R : ℝ} (hR : 0 ≤ R)
            (hinge : Bool) (z : X × X × (Fin k → X)) (f g : X → Rep d)
            (hf : IsBoundedRep f R) (hg : IsBoundedRep g R) :
            |stdLoss hinge Finset.univ (contrastScores f z) - stdLoss hinge Finset.univ (contrastScores g z)| ≤
              ((1 + 1 / Real.log 2) * (4*R)) * Real.sqrt (∑ t, (flat z f t - flat z g t)^2) := by
          let A := Real.sqrt (∑ t, (flat z f t - flat z g t)^2)
          have hpart (p : Fin (k+2)) : ‖f (tuplePoints z p) - g (tuplePoints z p)‖ ≤ A := by
            dsimp [A]
            rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              EuclideanSpace.real_norm_sq_eq]
            rw [← finProdFinEquiv.sum_comp (fun t => (flat z f t - flat z g t)^2),
              Fintype.sum_prod_type]
            simpa only [flat, Equiv.symm_apply_apply, PiLp.sub_apply] using Finset.single_le_sum (f := fun p : Fin (k+2) =>
              ∑ t, ((f (tuplePoints z p)) t - (g (tuplePoints z p)) t)^2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
          have h1 : ‖f z.1 - g z.1‖ ≤ A := hpart 0
          have h2 : ‖f z.2.1 - g z.2.1‖ ≤ A := hpart (Fin.succ 0)
          have h3 (i : Fin k) : ‖f (z.2.2 i) - g (z.2.2 i)‖ ≤ A := hpart i.succ.succ
          have hA : 0 ≤ A := Real.sqrt_nonneg _
          have hs (i : Fin k) : |contrastScores f z i - contrastScores g z i| ≤ (4*R)*A := by
            have h := hdiff (f z.1) (f z.2.1) (f (z.2.2 i)) (g z.1) (g z.2.1) (g (z.2.2 i))
              R (hf.2 _) (hf.2 _) (hg.2 _)
            dsimp only [contrastScores]
            linarith only [h, mul_le_mul_of_nonneg_right h1 hR, mul_le_mul_of_nonneg_right h2 hR,
              mul_le_mul_of_nonneg_right (h3 i) hR]
          exact (multiclassLipschitz Finset.univ _ _ _ (by positivity) (fun i _ => hs i) hinge).trans_eq
            (mul_assoc _ _ _).symm
        have hmoment {Ω : Type} [Fintype Ω] (t : Ω → ℝ) (r : ℝ) (hr : 0 ≤ r)
            (h₂ : ∑ ω, (t ω)^2 = (Fintype.card Ω : ℝ) * r^2)
            (h₄ : ∑ ω, (t ω)^4 ≤ 3 * (Fintype.card Ω : ℝ) * r^4) :
            (Fintype.card Ω : ℝ) * r ≤ 8 * ∑ ω, |t ω| := by
          rcases hr.eq_or_lt with h | h
          · rw [← h, mul_zero]
            positivity
          have hp (ω : Ω) : 4 * r^2 * (t ω)^2 ≤
              8 * r^3 * |t ω| + (t ω)^4 := by
            let x := |t ω|
            have hx : 0 ≤ x := abs_nonneg _
            have he : (t ω)^2 = x^2 := (sq_abs _).symm
            rw [show (t ω)^4 = ((t ω)^2)^2 by ring, he]
            change 4 * r^2 * x^2 ≤ 8 * r^3 * x + (x^2)^2
            by_cases hb : x ≤ 2*r
            · nlinarith [mul_nonneg (show 0 ≤ r^2*x by positivity) (sub_nonneg.mpr hb),
                sq_nonneg (x^2)]
            · have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2*r) (le_of_not_ge hb)
              nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsq),
                mul_nonneg (pow_nonneg hr 3) hx]
          have H := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hp ω)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₂] at H
          apply le_of_mul_le_mul_right (a := r^3) _ (by positivity)
          nlinarith
        have hsplit {n : ℕ} (v : Fin (n+1) → ℝ) (P : ℝ → ℝ) :
            ∑ s, P (Q v s) = ∑ t : Fin n → Bool,
              (P (v 0 + Q (fun i => v i.succ) t) + P (-v 0 + Q (fun i => v i.succ) t)) := by
          rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun s => P (Q v s)),
            Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl
          intro t _
          rw [Fintype.sum_bool]
          simp [Fin.consEquiv, Q, Fin.sum_univ_succ]
        have hmoments (n : ℕ) (v : Fin n → ℝ) :
            (∑ s, (Q v s)^2) = (2:ℝ)^n * ∑ i, (v i)^2 ∧
            (∑ s, (Q v s)^4) ≤ 3 * (2:ℝ)^n * (∑ i, (v i)^2)^2 := by
          induction n with
          | zero => simp [Q]
          | succ n ih =>
            let w (i : Fin n) := v i.succ
            obtain ⟨h2,h4⟩ := ih w
            let a := v 0
            have e2 (x : ℝ) : (a+x)^2 + (-a+x)^2 = 2*a^2 + 2*x^2 := by ring
            have e4 (x : ℝ) : (a+x)^4 + (-a+x)^4 = 2*a^4 + 12*a^2*x^2 + 2*x^4 := by ring
            rw [hsplit v (fun x => x^2), hsplit v (fun x => x^4), Fin.sum_univ_succ]
            change (∑ t, ((a+Q w t)^2 + (-a+Q w t)^2)) = _ ∧
              (∑ t, ((a+Q w t)^4 + (-a+Q w t)^4)) ≤ _
            simp only [e2, e4, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat, ← Finset.mul_sum, h2]
            change _ = 2^(n+1) * (a^2 + ∑ i, (w i)^2) ∧
              _ ≤ 3 * 2^(n+1) * (a^2 + ∑ i, (w i)^2)^2
            rw [pow_succ (2:ℝ) n]
            constructor
            · ring
            · nlinarith only [h4, mul_nonneg (show 0 ≤ (2:ℝ)^n by positivity) (show 0 ≤ a^4 by positivity)]
        have hkh {n : ℕ} (v : Fin n → ℝ) :
            (2:ℝ)^n * Real.sqrt (∑ i, (v i)^2) ≤ 8 * ∑ s, |Q v s| := by
          obtain ⟨h2,h4⟩ := hmoments n v
          have hV : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h := hmoment (Q v) (Real.sqrt (∑ i, (v i)^2)) (Real.sqrt_nonneg _) (by simpa [Real.sq_sqrt hV] using h2)
            (by rw [show (Real.sqrt (∑ i, (v i)^2))^4 = (∑ i, (v i)^2)^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hV]]; simpa using h4)
          simpa using h
        have hreplace {ι : Type u} {Ω : Type} [Fintype ι] [Nonempty ι] [Fintype Ω]
            (b g : ι → ℝ) (q : Ω → ι → ℝ)
            (hmean : ∀ i, ∑ ω, q ω i = 0)
            (hdom : ∀ i j, (Fintype.card Ω : ℝ) * |g i - g j| ≤
              ∑ ω, |q ω i - q ω j|)
            (hsymm : ∀ i j a, ∑ ω, |a + (q ω i - q ω j)| =
              ∑ ω, |a - (q ω i - q ω j)|) :
            (Fintype.card Ω : ℝ) *
              (Finset.univ.sup' Finset.univ_nonempty (fun i => b i + g i) +
               Finset.univ.sup' Finset.univ_nonempty (fun i => b i - g i)) ≤
              2 * ∑ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => b i + q ω i) := by
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b i + g i)
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b i - g i)
          rw [hi, hj]
          let a := b i - b j
          let t := fun ω => q ω i - q ω j
          have hs : 2 * ∑ ω, |t ω| ≤ 2 * ∑ ω, |a + t ω| := by
            have h := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun ω _ =>
              calc 2 * |t ω| = |(a + t ω) - (a - t ω)| := by
                     rw [show (a + t ω) - (a - t ω) = 2 * t ω by ring, abs_mul]; norm_num
                   _ ≤ |a + t ω| + |a - t ω| := abs_sub _ _)
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hsymm i j a] at h
            linarith
          let m := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => b i + q ω i)
          have hpair (ω : Ω) : (b i + q ω i) + (b j + q ω j) + |a + t ω| ≤ 2 * m ω := by
            have pi : b i + q ω i ≤ m ω := Finset.le_sup' (fun i => b i + q ω i) (Finset.mem_univ i)
            have pj : b j + q ω j ≤ m ω := Finset.le_sup' (fun i => b i + q ω i) (Finset.mem_univ j)
            dsimp [a,t]
            rcases le_total 0 (b i - b j + (q ω i - q ω j)) with hp | hn
            · rw [abs_of_nonneg hp]; linarith
            · rw [abs_of_nonpos hn]; linarith
          have h := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hpair ω)
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hmean, add_zero, ← Finset.mul_sum] at h
          have hdiff' := mul_le_mul_of_nonneg_left (le_abs_self (g i - g j))
            (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
          have hd := hdom i j
          change _ ≤ ∑ ω, |t ω| at hd
          linarith
        have hone {ι : Type u} [Fintype ι] [Nonempty ι] {n : ℕ}
            (b g : ι → ℝ) (v : ι → Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
            (hlip : ∀ i j, |g i - g j| ≤ L * Real.sqrt (∑ t, (v i t - v j t)^2)) :
            (2:ℝ)^n *
              (Finset.univ.sup' Finset.univ_nonempty (fun i => b i + g i) +
               Finset.univ.sup' Finset.univ_nonempty (fun i => b i - g i)) ≤
              2 * ∑ s, Finset.univ.sup' Finset.univ_nonempty (fun i => b i + (8*L)*Q (v i) s) := by
          let q := fun (s : Fin n → Bool) (i : ι) => (8*L)*Q (v i) s
          let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun s t => !(s t)
              invFun := fun s t => !(s t)
              left_inv := fun s => by funext t; simp
              right_inv := fun s => by funext t; simp }
          have hflip (s) (i) : q (e s) i = -q s i := by
            simp only [q,Q, ← mul_neg, ← Finset.sum_neg_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            change (if !(s t) then _ else _) = _
            cases s t <;> simp
          have hmean (i) : ∑ s, q s i = 0 := by
            have h := e.sum_comp (fun s => q s i)
            simp only [hflip, Finset.sum_neg_distrib] at h
            linarith
          have hsymm (i j : ι) (a : ℝ) : ∑ s, |a + (q s i - q s j)| = ∑ s, |a - (q s i - q s j)| := by
            rw [← e.sum_comp (fun s => |a + (q s i - q s j)|)]
            apply Finset.sum_congr rfl
            intro s _
            rw [hflip,hflip]
            congr 1
            ring
          have hdom (i j : ι) : (Fintype.card (Fin n → Bool) : ℝ) * |g i - g j| ≤ ∑ s, |q s i - q s j| := by
            let w := fun t => v i t - v j t
            have he (s) : q s i - q s j = (8*L)*Q w s := by
              simp only [q,Q, ← mul_sub, ← Finset.sum_sub_distrib]
              congr 1
              apply Finset.sum_congr rfl
              intro t _
              dsimp [w]
              cases s t <;> simp
              ring
            simp only [he,abs_mul,abs_of_nonneg (show 0 ≤ 8*L by positivity), ← Finset.mul_sum]
            have h := mul_le_mul_of_nonneg_left (hkh w) hL
            have hg := mul_le_mul_of_nonneg_left (hlip i j) (show 0 ≤ (2:ℝ)^n by positivity)
            simp [Fintype.card_fun]
            dsimp [w] at h
            linarith
          simpa [q, Fintype.card_fun] using hreplace b g q hmean hdom hsymm
        have avg_mono {Ω : Type} [Fintype Ω] {H H' : Ω → ℝ} (h : ∀ ω, H ω ≤ H' ω) :
            avg Ω H ≤ avg Ω H' :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)
        have avg_split {Ω : Type} [Fintype Ω] {n : ℕ} (H : (Fin (n+1) → Ω) → ℝ) :
            avg _ H = avg Ω (fun b => avg (Fin n → Ω) (fun s => H (Fin.cons b s))) := by
          dsimp only [avg]
          rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp H, Fintype.sum_prod_type,
            ← Finset.sum_div, div_div]
          simp [Fintype.card_fun, pow_succ, Fin.consEquiv]
        have avg_swap {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (H : Ω → Γ → ℝ) :
            avg Ω (fun s => avg Γ (H s)) = avg Γ (fun t => avg Ω (fun s => H s t)) := by
          simp only [avg, ← Finset.sum_div, div_div]
          rw [Finset.sum_comm, mul_comm]
        have iterate {ι : Type u} [Fintype ι] [Nonempty ι] {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
            (m : ℕ) (g : Fin m → Ω → ι → ℝ) (q : Fin m → Γ → ι → ℝ)
            (step : ∀ j (a : ι → ℝ),
              avg Ω (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + g j s i)) ≤
              avg Γ (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + q j s i)))
            (b : ι → ℝ) :
            avg (Fin m → Ω) (fun s => Finset.univ.sup' Finset.univ_nonempty
              (fun i => b i + ∑ j, g j (s j) i)) ≤
            avg (Fin m → Γ) (fun s => Finset.univ.sup' Finset.univ_nonempty
              (fun i => b i + ∑ j, q j (s j) i)) := by
          induction m generalizing b with
          | zero => simp [avg]
          | succ n ih =>
            rw [avg_split, avg_split (Ω := Γ)]
            simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            let G := fun (x : Ω) (t : Fin n → Γ) =>
              Finset.univ.sup' Finset.univ_nonempty (fun i => (b i + g 0 x i) + ∑ j, q j.succ (t j) i)
            calc
              _ ≤ avg Ω (fun x => avg _ (G x)) := by
                apply avg_mono
                intro x
                simpa only [G, add_assoc] using
                  ih (fun j => g j.succ) (fun j => q j.succ) (fun j => step j.succ) (fun i => b i + g 0 x i)
              _ = _ := avg_swap G
              _ ≤ avg (Fin n → Γ) (fun t => avg Γ (fun x => Finset.univ.sup' Finset.univ_nonempty
                     (fun i => b i + (q 0 x i + ∑ j, q j.succ (t j) i)))) := by
                apply avg_mono
                intro t
                simpa only [G, add_assoc, add_left_comm, add_comm] using
                  step 0 (fun i => b i + ∑ j, q j.succ (t j) i)
              _ = _ := avg_swap _
        have hvector {ι : Type u} [Fintype ι] [Nonempty ι] (m n : ℕ)
            (g : Fin m → ι → ℝ) (v : Fin m → ι → Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
            (hlip : ∀ j i k, |g j i - g j k| ≤ L * Real.sqrt (∑ t, (v j i t - v j k t)^2)) :
            avg (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
              (fun i => ∑ j, if s j then g j i else -g j i)) ≤
            avg (Fin m → Fin n → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
              (fun i => ∑ j, (8*L)*Q (v j i) (s j))) := by
          let G (j : Fin m) (s : Bool) (i : ι) := if s then g j i else -g j i
          let V (j : Fin m) (s : Fin n → Bool) (i : ι) := (8*L)*Q (v j i) s
          have st (j : Fin m) (a : ι → ℝ) :
              avg Bool (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + G j s i)) ≤
              avg _ (fun s => Finset.univ.sup' Finset.univ_nonempty (fun i => a i + V j s i)) := by
            simp only [avg, Fintype.sum_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat, G, if_true, Bool.false_eq_true, if_false, ← sub_eq_add_neg]
            apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
            simpa [V, mul_comm] using hone a (g j) (v j) L hL (hlip j)
          simpa only [G,V,zero_add] using iterate m G V st (fun _ => 0)
        intro X _ d M k F R hR hF hinge S ι _ _ f
        let g := fun j i => stdLoss hinge Finset.univ (contrastScores (f i).1 (S j))
        let v := fun j i => flat (S j) (f i).1
        have hc := hvector M ((k+2)*d) g v ((1 + 1 / Real.log 2)*(4*R)) (by positivity) (fun j i k =>
          htuple hR hinge (S j) _ _ (hF _ (f i).2) (hF _ (f k).2))
        apply hc.trans
        let e : (Fin M → Fin ((k+2)*d) → Bool) ≃ (Fin M → Fin (k+2) → Fin d → Bool) :=
          { toFun := fun s j p t => s j (finProdFinEquiv (p,t))
            invFun := fun s j i => s j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
            left_inv := fun s => by funext j i; exact congrArg (s j) (finProdFinEquiv.apply_symm_apply i)
            right_inv := fun s => by funext j p t; simp only [Equiv.symm_apply_apply] }
        let W (s : Fin M → Fin (k+2) → Fin d → Bool) (h : F) :=
          ∑ j, ∑ p, ∑ t, (if s j p t then (1:ℝ) else -1) * h.1 (tuplePoints (S j) p) t
        have hb (s) : BddAbove (Set.range (W s)) := by
          refine ⟨∑ _j : Fin M, ∑ _p : Fin (k+2), ∑ _t : Fin d, R, ?_⟩
          rintro _ ⟨h,rfl⟩
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro p _
          apply Finset.sum_le_sum
          intro t _
          have hp := (PiLp.norm_apply_le (h.1 (tuplePoints (S j) p)) t).trans ((hF _ h.2).2 _)
          rw [Real.norm_eq_abs] at hp
          cases s j p t <;> simp <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2]
        have hw (s) (i : ι) : (∑ j, (8*((1 + 1 / Real.log 2)*(4*R)))*Q (v j i) (s j)) = (32*(1 + 1 / Real.log 2)*R)*W (e s) (f i) := by
          rw [← Finset.mul_sum, show 8*((1 + 1 / Real.log 2)*(4*R)) = (32*(1 + 1 / Real.log 2)*R) by ring]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          unfold Q
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro t _
          change (if s j (finProdFinEquiv (p,t)) then flat (S j) (f i).1 (finProdFinEquiv (p,t)) else _) = _
          simp only [flat, Equiv.symm_apply_apply]
          change (if s j (finProdFinEquiv (p,t)) then _ else _) =
            (if s j (finProdFinEquiv (p,t)) then (1:ℝ) else -1) * _
          cases s j (finProdFinEquiv (p,t)) <;> simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul, v, flat, Equiv.symm_apply_apply, reduceCtorEq]
        have hsup (s) : Finset.univ.sup' Finset.univ_nonempty
            (fun i => ∑ j, (8*((1 + 1 / Real.log 2)*(4*R)))*Q (v j i) (s j)) ≤ (32*(1 + 1 / Real.log 2)*R)*(⨆ h : F, W (e s) h) := by
          apply Finset.sup'_le
          intro i _
          rw [hw]
          exact mul_le_mul_of_nonneg_left (le_ciSup (hb _) (f i)) (by positivity)
        apply (avg_mono hsup).trans_eq
        unfold avg rademacherAvg
        rw [← Finset.mul_sum, e.sum_comp (fun s => ⨆ h : F, W s h)]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        change _ = (32*(1 + 1 / Real.log 2)*R)*((1 / (2:ℝ)^(M*(k+2)*d)) * ∑ s, ⨆ h : F, W s h)
        rw [show (k+2)*d*M = M*(k+2)*d by ring]
        ring)
  hpairRad : ∀ {ι : Type u} [Fintype ι] [Nonempty ι] {m : ℕ} (a : ι → Fin m → ℝ),
      (fun (Ω : Type) [Fintype Ω] (H : Ω → ℝ) => (∑ ω, H ω) / Fintype.card Ω) (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun p : ι × ι => (fun {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) => ∑ i, if s i then v i else -v i) (fun j => a p.1 j - a p.2 j) s)) =
      2 * (fun (Ω : Type) [Fintype Ω] (H : Ω → ℝ) => (∑ ω, H ω) / Fintype.card Ω) (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => (fun {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) => ∑ i, if s i then v i else -v i) (a i) s)) := by
    classical
    as_aux_lemma =>
      let Q {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) :=
        ∑ i, (if s i then v i else -v i)
      let avg (Ω : Type) [Fintype Ω] (H : Ω → ℝ) := (∑ ω, H ω) / Fintype.card Ω
      intro ι _ _ m a
      change avg (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun p : ι × ι => Q (fun j => a p.1 j - a p.2 j) s)) =
      2 * avg (Fin m → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
        (fun i => Q (a i) s))
      let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun s j => !(s j)
          invFun := fun s j => !(s j)
          left_inv := fun s => by funext j; simp
          right_inv := fun s => by funext j; simp }
      let B s := Finset.univ.sup' Finset.univ_nonempty (fun i => Q (a i) s)
      have he (s) (i k) : Q (fun j => a i j - a k j) s = Q (a i) s + Q (a k) (e s) := by
        unfold Q
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change (if s j then _ else _) = _ + (if !(s j) then _ else _)
        cases s j <;> simp <;> ring
      have h (s) : Finset.univ.sup' Finset.univ_nonempty
            (fun p : ι × ι => Q (fun j => a p.1 j - a p.2 j) s) = B s + B (e s) := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun p _ => ?_
          rw [he]
          exact add_le_add (Finset.le_sup' (fun i => Q (a i) s) (Finset.mem_univ p.1)) (Finset.le_sup' (fun i => Q (a i) (e s)) (Finset.mem_univ p.2))
        · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Q (a i) s)
          obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Q (a i) (e s))
          change (Finset.univ.sup' _ _) + (Finset.univ.sup' _ _) ≤ _
          rw [hi,hk,← he]
          exact Finset.le_sup' (fun p : ι × ι => Q (fun j => a p.1 j - a p.2 j) s) (Finset.mem_univ (i,k))
      simp only [avg,h,Finset.sum_add_distrib,e.sum_comp B]
      change _ = 2 * ((∑ s, B s) / _)
      ring
  empirical : ∀ {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C] {d : ℕ}
      (D : C → Measure X) (ρ : C → ℝ) (hm : IsLatentClassModel D ρ) (k : ℕ) (hk : 1 ≤ k)
      (hinge : Bool) (R : ℝ) (hR : 0 < R) (F : Set (X → Rep d))
      (hF : ∀ f ∈ F, IsBoundedRep f R) (hsep : IsPointwiseSeparable F)
      (M : ℕ) (hM : 1 ≤ M) (fhat : (Fin M → X × X × (Fin k → X)) → X → Rep d)
      (hopt : ∀ S, fhat S ∈ F ∧ ∀ f ∈ F, empUnsupLoss hinge k (fhat S) S ≤ empUnsupLoss hinge k f S)
      (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2),
      sampleMeasure D ρ k M {S | ¬ ∀ f ∈ F, unsupLoss hinge D ρ k (fhat S) ≤
        unsupLoss hinge D ρ k f + genError 512 R k M (rademacherAvg F S) δ} ≤ ENNReal.ofReal δ := by
    classical
    as_aux_lemma =>
      try? => first_par
      | exact (by
        let Q {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) :=
          ∑ i, (if s i then v i else -v i)
        let avg (Ω : Type) [Fintype Ω] (H : Ω → ℝ) := (∑ ω, H ω) / Fintype.card Ω
        have logSupportingPlane {ι : Type} (s : Finset ι) (m v : ι → ℝ) :
            (∑ i ∈ s, Real.exp (-m i) * (m i - v i)) ≤
              (1 + ∑ i ∈ s, Real.exp (-m i)) *
                (Real.log (1 + ∑ i ∈ s, Real.exp (-v i)) -
                 Real.log (1 + ∑ i ∈ s, Real.exp (-m i))) := by
          let Z (u : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-u i)
          have hZ (u) : 0 < Z u := by dsimp [Z]; positivity
          let b := Real.log (Z v) - Real.log (Z m)
          have hscale : Real.exp (-b) * Z v = Z m := by
            dsimp [b]
            rw [neg_sub, Real.exp_sub, Real.exp_log (hZ m), Real.exp_log (hZ v)]
            exact div_mul_cancel₀ _ (hZ v).ne'
          have h (i) : Real.exp (-m i) * (m i - v i - b + 1) ≤
              Real.exp (-b) * Real.exp (-v i) := by
            refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          have H := Finset.sum_le_sum (s := s) fun i _ => h i
          have hd (i) : Real.exp (-m i) * (m i - v i - b + 1) =
              Real.exp (-m i) * (m i - v i) - Real.exp (-m i) * b + Real.exp (-m i) := by ring
          simp_rw [hd] at H
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum] at H
          change Real.exp (-b) * (1 + ∑ i ∈ s, Real.exp (-v i)) =
            1 + ∑ i ∈ s, Real.exp (-m i) at hscale
          change _ ≤ (1 + ∑ i ∈ s, Real.exp (-m i)) * b
          nlinarith only [H,hscale,Real.add_one_le_exp (-b)]
        have multiclassLipschitz {ι : Type} (s : Finset ι) (u v : ι → ℝ)
            (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, |u i - v i| ≤ r) (hinge : Bool) :
            |stdLoss hinge s u - stdLoss hinge s v| ≤ (1 + 1 / Real.log 2) * r := by
          have oneSide (a b : ι → ℝ) (hab : ∀ i ∈ s, a i - b i ≤ r) :
              stdLoss hinge s b - stdLoss hinge s a ≤ (1 + 1 / Real.log 2) * r := by
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            cases hinge
            · let Z (g : ι → ℝ) := 1 + ∑ i ∈ s, Real.exp (-g i)
              have hZ : 0 < Z b := by dsimp [Z]; positivity
              have H := logSupportingPlane s b a
              have hs : -(∑ i ∈ s, Real.exp (-b i) * r) ≤ ∑ i ∈ s, Real.exp (-b i) * (b i - a i) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_le_sum fun i hi => by
                  rw [← mul_neg]
                  exact mul_le_mul_of_nonneg_left (by linarith only [hab i hi]) (Real.exp_pos _).le
              rw [← Finset.sum_mul] at hs
              have hlog : Real.log (Z b) - Real.log (Z a) ≤ r := by
                apply le_of_mul_le_mul_left (a := Z b) _ hZ
                change _ ≤ (1 + ∑ i ∈ s, Real.exp (-b i)) * r
                dsimp [Z]
                nlinarith only [hs.trans H, hr]
              change Real.log (Z b) / Real.log 2 - Real.log (Z a) / Real.log 2 ≤ _
              rw [← sub_div]
              refine (div_le_div_of_nonneg_right hlog hl2.le).trans ?_
              rw [add_mul, one_mul, one_div, div_eq_mul_inv, mul_comm r]
              linarith
            · change hingeLoss s b - hingeLoss s a ≤ _
              have hh : hingeLoss s b ≤ hingeLoss s a + r := by
                by_cases hs : s.Nonempty
                · simp only [hingeLoss,dif_pos hs]
                  apply max_le
                  · positivity
                  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs (fun j => -b j)
                    rw [he]
                    linarith only [hab i hi, Finset.le_sup' (fun j => -a j) hi,
                      le_max_right (0 : ℝ) (1 + s.sup' hs (fun j => -a j))]
                · simpa [hingeLoss,hs] using hr
              have : 0 ≤ 1 / Real.log 2 * r := by positivity
              rw [add_mul,one_mul]
              linarith
          exact abs_sub_le_iff.mpr ⟨oneSide v u (fun i hi => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h i hi))),
            oneSide u v (fun i hi => (le_abs_self _).trans (h i hi))⟩
        have hprob {X : Type u} [MeasurableSpace X] {C : Type v} [Countable C]
            (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ) (k : ℕ) :
            IsProbabilityMeasure (tupleMeasure D ρ k) := by
          letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
          have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hDρ.2.1 hDρ.2.2.summable, hDρ.2.2.tsum_eq]
            simp
          letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
            simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
          letI : IsProbabilityMeasure (simMeasure D ρ) := ⟨by
            simpa [simMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
          unfold tupleMeasure
          exact Measure.isProbabilityMeasure_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
        intro X _ C _ d D ρ hm k hk hinge R hR F hF hsep M hM fhat hopt δ hδ hδ'
        let Z := X × X × (Fin k → X)
        let μ := tupleMeasure D ρ k
        letI : IsProbabilityMeasure μ := hprob D ρ hm k
        let ℓ (f : X → Rep d) (z : Z) := stdLoss hinge Finset.univ (contrastScores f z)
        let φ := fun v : Fin k → ℝ => stdLoss hinge Finset.univ v
        let b := φ (fun _ => 0)
        have hlog : 1 + 1 / Real.log 2 ≤ 3 := by
          have h : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2 (show 1 ≤ 2 * Real.log 2 by linarith)
          linarith
        have hφ : Continuous φ := by
          apply (show LipschitzWith 3 φ from ?_).continuous
          apply LipschitzWith.of_dist_le_mul
          intro v w
          rw [Real.dist_eq]
          exact (multiclassLipschitz Finset.univ v w (dist v w) dist_nonneg
            (fun i _ => by simpa only [Real.dist_eq] using dist_le_pi_dist v w i) hinge).trans
            (mul_le_mul_of_nonneg_right hlog dist_nonneg)
        have hcenter (f) (hf : f ∈ F) (z : Z) : |ℓ f z - b| ≤ 6*R^2 := by
          apply (multiclassLipschitz Finset.univ (contrastScores f z) (fun _ => 0) (2*R^2)
            (by positivity) ?_ hinge).trans
          · exact (mul_le_mul_of_nonneg_right hlog (by positivity)).trans_eq (by ring)
          · intro i _
            rw [sub_zero]
            exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((hF f hf).2 _)
              ((norm_sub_le _ _).trans (add_le_add ((hF f hf).2 _) ((hF f hf).2 _))) (norm_nonneg _) hR.le).trans_eq (by ring))
        have hmeas (f) (hf : f ∈ F) : Measurable (ℓ f) := by
          apply hφ.measurable.comp
          apply measurable_pi_lambda
          intro i
          have hh := (hF f hf).1
          dsimp [contrastScores,Z]
          fun_prop
        let V (f : X → Rep d) (S : Fin M → Z) := unsupLoss hinge D ρ k f - empUnsupLoss hinge k f S
        have hV {f} {v : ℕ → X → Rep d} (hv : ∀ n, v n ∈ F)
            (hlim : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) (S : Fin M → Z) :
            Tendsto (fun n => V (v n) S) atTop (𝓝 (V f S)) := by
          have hpoint (z : Z) : Tendsto (fun n => ℓ (v n) z) atTop (𝓝 (ℓ f z)) := by
            apply hφ.continuousAt.tendsto.comp
            exact tendsto_pi_nhds.mpr fun i => (hlim z.1).inner ((hlim z.2.1).sub (hlim (z.2.2 i)))
          have hi : Tendsto (fun n => ∫ z, ℓ (v n) z ∂μ) atTop (𝓝 (∫ z, ℓ f z ∂μ)) := by
            apply tendsto_integral_of_dominated_convergence (fun _ => |b| + 6*R^2)
              (fun n => (hmeas _ (hv n)).aestronglyMeasurable) (integrable_const _) _ (ae_of_all _ hpoint)
            intro n
            apply ae_of_all
            intro z
            rw [Real.norm_eq_abs, abs_le]
            have h := abs_le.mp (hcenter _ (hv n) z)
            constructor <;> linarith [h.1,h.2,(abs_le.mp (le_refl |b|)).1,le_abs_self b]
          exact hi.sub (tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => hpoint (S j)))
        let T (S : Fin M → Z) := genError 512 R k M (rademacherAvg F S) δ
        obtain ⟨F₀,hsub,hcount,hdense⟩ := hsep
        by_cases hne : F₀.Nonempty
        · obtain ⟨f₀,hrange⟩ := hcount.exists_eq_range hne
          let A (n : ℕ) : Set (Fin M → Z) := {S | ∃ i ≤ n, ∃ j ≤ n, T S < V (f₀ i) S - V (f₀ j) S}
          have hmono : Monotone A := by
            intro a b hab S
            rintro ⟨i,hi,j,hj,h⟩
            exact ⟨i,hi.trans hab,j,hj.trans hab,h⟩
          apply (measure_mono (t := ⋃ n, A n) ?_).trans
          · rw [hmono.measure_iUnion]
            apply iSup_le
            intro n
            let I := ULift.{u} (Fin (n+1))
            let f (i : I) : F := ⟨f₀ i.down, hsub (hrange ▸ Set.mem_range_self _)⟩
            let a (i : I × I) (z : Z) := ℓ (f i.1).1 z - ℓ (f i.2).1 z
            let B := 12*R^2
            have hb : ∀ i z, |a i z| ≤ B := by
              intro i z
              have h1 := abs_le.mp (hcenter _ (f i.1).2 z)
              have h2 := abs_le.mp (hcenter _ (f i.2).2 z)
              dsimp [a,B]
              rw [abs_le]
              constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
            have hi (i : I) : Integrable (ℓ (f i).1) μ := by
              apply Integrable.of_bound (hmeas _ (f i).2).aestronglyMeasurable (|b|+6*R^2)
              apply ae_of_all
              intro z
              rw [Real.norm_eq_abs, abs_le]
              have h := abs_le.mp (hcenter _ (f i).2 z)
              constructor <;> linarith [h.1,h.2,(abs_le.mp (le_refl |b|)).1,le_abs_self b]
            letI : Nonempty Z := nonempty_of_isProbabilityMeasure μ
            have h := hfinite μ a (fun i => (hmeas _ (f i.1).2).sub (hmeas _ (f i.2).2))
              B (by dsimp [B]; positivity) hb M (by omega) δ hδ (by linarith)
            apply (measure_mono ?_).trans h
            intro S hS
            obtain ⟨i,hi',j,hj',hbad⟩ := hS
            let p : I × I := (⟨⟨i,by omega⟩⟩,⟨⟨j,by omega⟩⟩)
            let G := Finset.univ.sup' Finset.univ_nonempty (fun p : I × I =>
              M*(∫ z, a p z ∂μ) - ∑ k, a p (S k))
            let rad := avg (Fin M → Bool) (fun s => Finset.univ.sup' Finset.univ_nonempty
              (fun p : I × I => Q (fun k => a p (S k)) s))
            change 12*B*Real.sqrt (M*Real.log (1/δ)) < G - 2*rad
            have hrad0 : 0 ≤ rad := by
              unfold rad avg
              apply div_nonneg _ (by positivity)
              apply Finset.sum_nonneg
              intro s _
              let i : I := ⟨0⟩
              exact (le_of_eq (by simp [Q,a] : (0:ℝ) = Q (fun k => a (i,i) (S k)) s)).trans
                (Finset.le_sup' (fun p : I × I => Q (fun k => a p (S k)) s) (Finset.mem_univ (i,i)))
            have hr : rad ≤ 192 * R * rademacherAvg F S := by
              have he := hpairRad (fun (i : I) (k : Fin M) => ℓ (f i).1 (S k))
              change rad = _ at he
              rw [he]
              have h := hrad F hR.le hF hinge S f
              change avg _ (fun s => Finset.univ.sup' Finset.univ_nonempty
                (fun i => Q (fun k => ℓ (f i).1 (S k)) s)) ≤ _ at h
              have hz := hrad0
              rw [he] at hz
              have hp : 0 ≤ R * rademacherAvg F S := by
                by_contra! hn
                have hneg := mul_neg_of_pos_of_neg (show 0 < 32*(1+1/Real.log 2) by positivity) hn
                linarith only [h,hneg,hz]
              have hl := mul_le_mul_of_nonneg_right hlog hp
              linarith only [h,hl]
            have hg : (M:ℝ)*(V (f₀ i) S - V (f₀ j) S) ≤ G := by
              apply le_trans _ (Finset.le_sup' (fun p : I × I => M*(∫ z, a p z ∂μ) - ∑ k, a p (S k)) (Finset.mem_univ p))
              unfold a
              rw [integral_sub (hi p.1) (hi p.2),Finset.sum_sub_distrib]
              have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
              apply le_of_eq
              dsimp only [V,unsupLoss,empUnsupLoss,μ,ℓ,f,p]
              field_simp [hm']
              <;> ring
            have hm' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
            have hs : Real.sqrt (M*Real.log (1/δ)) = M * Real.sqrt (Real.log (1/δ) / M) := by
              rw [Real.sqrt_mul hm'.le, Real.sqrt_div (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith)))]
              field_simp [(Real.sqrt_pos.mpr hm').ne']
              linear_combination Real.sqrt (Real.log (1/δ)) * Real.sq_sqrt hm'.le
            have hbad' := mul_lt_mul_of_pos_left hbad hm'
            change (M:ℝ)*genError 512 R k M (rademacherAvg F S) δ < _ at hbad'
            have hRrad : 0 ≤ R * rademacherAvg F S := by linarith only [hrad0,hr]
            have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
            have hsk : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk'
            have hradk := mul_le_mul_of_nonneg_right hsk hRrad
            have hex : (M:ℝ)*genError 512 R k M (rademacherAvg F S) δ =
                512*Real.sqrt k*(R*rademacherAvg F S) + 512*(R^2+Real.log k)*Real.sqrt (M*Real.log (1/δ)) := by
              rw [hs]
              unfold genError
              field_simp
              <;> ring
            rw [hex] at hbad'
            dsimp only [B]
            linarith only [hbad',hg,hr,hradk,hRrad,
              mul_nonneg (Real.log_nonneg hk') (Real.sqrt_nonneg ((M:ℝ)*Real.log (1/δ))),
              mul_nonneg (sq_nonneg R) (Real.sqrt_nonneg ((M:ℝ)*Real.log (1/δ)))]
          · intro S hS
            by_contra hnot
            have hbound (f g) (hf : f ∈ F) (hg : g ∈ F) : V f S - V g S ≤ T S := by
              obtain ⟨u,hu,hfu⟩ := hdense f hf
              obtain ⟨w,hw,hgw⟩ := hdense g hg
              apply le_of_tendsto ((hV (fun n => hsub (hu n)) hfu S).sub (hV (fun n => hsub (hw n)) hgw S))
              apply Filter.Eventually.of_forall
              intro n
              obtain ⟨i,hi⟩ := hrange ▸ hu n
              obtain ⟨j,hj⟩ := hrange ▸ hw n
              apply le_of_not_gt
              intro h
              exact hnot (Set.mem_iUnion.mpr ⟨max i j, i, le_max_left _ _, j, le_max_right _ _, hi ▸ hj ▸ h⟩)
            apply hS
            intro f hf
            have h := hbound _ _ (hopt S).1 hf
            dsimp [V] at h
            change unsupLoss hinge D ρ k (fhat S) ≤ unsupLoss hinge D ρ k f + T S
            linarith [(hopt S).2 f hf]
        · have hempty : (Set.univ : Set (Fin M → Z)) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro S _
            obtain ⟨v,hv,_⟩ := hdense _ (hopt S).1
            exact hne ⟨_,hv 0⟩
          exact le_trans (measure_mono (Set.subset_univ _)) (by rw [hempty, measure_empty]; exact bot_le))

end ContrastiveUnsupervised
