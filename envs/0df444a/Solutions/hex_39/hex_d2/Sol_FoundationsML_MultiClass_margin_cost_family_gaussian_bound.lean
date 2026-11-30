-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_cost_family_gaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:22.729137+00:00
-- url     : https://prove2.me/submissions/d28cf773-5e1b-45d7-8e8f-f9fe905fc97c

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Theorems.hex_90.hex_3a.Thm_FoundationsML_MultiClass_rademacher_bound_measurable_suprema
import Theorems.hex_4d.hex_30.Thm_FoundationsML_SVM_talagrands_lemma_v2
import Theorems.hex_32.hex_c1.Thm_FoundationsML_MultiClass_empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class

open MeasureTheory ProbabilityTheory Finset

namespace KPT1Aux

lemma sSup_image_range {S ι : Type} (h : (S → ℝ) → ℝ) (g : ι → S → ℝ) :
    sSup (h '' Set.range g) = ⨆ j, h (g j) := by
  rw [← Set.range_comp]; rfl

lemma abs_iSup_le {ι : Type} [Nonempty ι] (v : ι → ℝ) (C : ℝ) (hv : ∀ j, |v j| ≤ C) :
    |⨆ j, v j| ≤ C := by
  have hb : BddAbove (Set.range v) := ⟨C, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hv j)⟩
  rw [abs_le]; constructor
  · have j := Classical.arbitrary ι
    exact (neg_le.1 ((neg_le_abs (v j)).trans (hv j))).trans (le_ciSup hb j) |>.trans' le_rfl
  · exact ciSup_le fun j => (le_abs_self _).trans (hv j)

lemma iSup_range_eq {S ι : Type} (h : (S → ℝ) → ℝ) (F : ι → S → ℝ) :
    (⨆ f : Set.range F, h f) = ⨆ j, h (F j) := by
  rw [iSup, iSup, ← Set.image_eq_range, ← Set.range_comp]; rfl

end KPT1Aux

open KPT1Aux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℕ → ℝ → ℝ) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hlip : ∀ k x y, |φ k x - φ k y| ≤ L k * |x - y|)
    (hind : ∀ k x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ k x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Gn : ℝ := ∫ X, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) +
          Real.sqrt (2 * Real.pi) * L k * Gn + Real.sqrt (Real.log (k + 1) / n))) +
          (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
  classical
  intro Gn
  obtain ⟨B₀, hB₀⟩ := hFb
  set B := max B₀ 0 with hBdef
  have hB : ∀ j x, |F j x| ≤ B := fun j x => (hB₀ j x).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => P with hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- truncated margin costs
  let ψ : ℕ → ℝ → ℝ := fun k x => min (φ k x) 1
  have hφ0 : ∀ k x, 0 ≤ φ k x := fun k x =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hind k x)
  have hψ01 : ∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1 := fun k x =>
    ⟨le_min (hφ0 k x) zero_le_one, min_le_right _ _⟩
  have hψlip : ∀ k x y, |ψ k x - ψ k y| ≤ L k * |x - y| := by
    intro k x y
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    exact max_le (hlip k x y) (mul_nonneg (hL k) (abs_nonneg _))
  have hψm : ∀ k, Measurable (ψ k) := by
    intro k
    have : LipschitzWith (L k).toNNReal (φ k) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (hL k)]; exact hlip k x y
    exact this.continuous.measurable.min measurable_const
  have hindψ : ∀ k x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ ψ k x := by
    intro k x
    refine le_min (hind k x) ?_
    by_cases hx : x ∈ Set.Iic (0 : ℝ) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have hsgnB : ∀ (σ : Fin n → Bool) (v : Fin n → ℝ) (C : ℝ), (∀ i, |v i| ≤ C) →
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * v i| ≤ C := by
    intro σ v C hv
    rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]
    calc 1 / (n : ℝ) * |∑ i, (if σ i then (1 : ℝ) else -1) * v i|
        ≤ 1 / (n : ℝ) * ∑ _i : Fin n, C := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => ?_)) (by positivity)
          rw [abs_mul]; split_ifs <;> simp [hv i]
      _ = C := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  -- Gaussian average with absolute values
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1 with hγ
  let Aγ : (Fin n → ℝ) → ℝ := fun g => (1 / (n : ℝ)) * ∑ i, |g i| * B
  have hAγint : Integrable Aγ γ := by
    refine Integrable.const_mul (integrable_finsetSum _ fun i _ => ?_) _
    refine Integrable.mul_const ?_ _
    exact ((memLp_id_gaussianReal 1).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable le_rfl |>.abs
  let J : (Fin n → S) → (Fin n → ℝ) → ℝ := fun X g =>
    ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * F j (X i)|
  have hLin : ∀ (X : Fin n → S) (g : Fin n → ℝ) (j : ι), |(1 / (n : ℝ)) * ∑ i, g i * F j (X i)| ≤ Aγ g := by
    intro X g j
    simp only [Aγ, abs_mul, abs_of_pos (one_div_pos.2 hn')]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => ?_)) (by positivity)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB j (X i)) (abs_nonneg _)
  have hJ0 : ∀ X g, 0 ≤ J X g := fun X g => Real.iSup_nonneg fun j => abs_nonneg _
  have hJle : ∀ X g, J X g ≤ Aγ g := fun X g => ciSup_le fun j => hLin X g j
  have hJm : Measurable (Function.uncurry J) := by
    refine Measurable.iSup fun j => (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).abs
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((hFm j).comp ((measurable_pi_apply i).comp measurable_fst))
  have hJint : ∀ X, Integrable (J X) γ := fun X =>
    hAγint.mono' (hJm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hJ0 X g)]; exact hJle X g)
  let Gabs : (Fin n → S) → ℝ := fun X => ∫ g, J X g ∂γ
  have hGabs_m : Measurable Gabs :=
    (hJm.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  have hGabs_nonneg : ∀ X, 0 ≤ Gabs X := fun X => integral_nonneg (hJ0 X)
  have hGabs_le : ∀ X, |Gabs X| ≤ ∫ g, Aγ g ∂γ := fun X => by
    rw [abs_of_nonneg (hGabs_nonneg X)]; exact integral_mono (hJint X) hAγint (hJle X)
  have hGabs_int : Integrable Gabs μ :=
    Integrable.of_bound hGabs_m.aestronglyMeasurable _ (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hGabs_le X)
  have hGn : Gn = ∫ X, Gabs X ∂μ := rfl
  have hGn0 : 0 ≤ Gn := integral_nonneg hGabs_nonneg
  -- per-scale objects
  let G : ℕ → Set (S → ℝ) := fun k => Set.range fun j : ι => fun x => ψ k (F j x)
  let δ : ℕ → ℝ := fun k => Real.exp (-2 * (t + Real.sqrt (Real.log (k + 1))) ^ 2)
  have hloga : ∀ k : ℕ, 0 ≤ Real.log ((k : ℝ) + 1) :=
    fun k => Real.log_nonneg (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hδ0 : ∀ k, 0 < δ k := fun k => Real.exp_pos _
  have hδ1 : ∀ k, δ k < 1 := by
    intro k
    have : 0 < t + Real.sqrt (Real.log (k + 1)) := by positivity
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  have hsq : ∀ k : ℕ, Real.sqrt (Real.log (1 / δ k) / (2 * n)) =
      t / Real.sqrt n + Real.sqrt (Real.log (k + 1) / n) := by
    intro k
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    rw [one_div, Real.log_inv, Real.log_exp, Real.sqrt_div' _ hn'.le]
    rw [show -(-2 * (t + Real.sqrt (Real.log (k + 1))) ^ 2) / (2 * n) =
        ((t + Real.sqrt (Real.log (k + 1))) / Real.sqrt n) ^ 2 by
      rw [div_pow, Real.sq_sqrt hn'.le]; field_simp]
    rw [Real.sqrt_sq (by positivity)]; ring
  -- measurability of the Good events, and the probability bound
  let Good : ℕ → Set (Fin n → S) := fun k =>
    {X | ∀ g ∈ G k, (∫ z, g z ∂P) ≤ (1 / (n : ℝ)) * ∑ i, g (X i) +
        2 * FoundationsML.MultiClass.RademacherComplexity P (G k) n +
        Real.sqrt (Real.log (1 / δ k) / (2 * n))}
  have hGm : ∀ k, ∀ g ∈ G k, Measurable g := by
    rintro k _ ⟨j, rfl⟩; exact (hψm k).comp (hFm j)
  have hGb : ∀ k, ∀ g ∈ G k, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro k _ ⟨j, rfl⟩ z; exact hψ01 k _
  have hGood_meas : ∀ k, MeasurableSet (Good k) := by
    intro k
    have : Good k = ⋂ j : ι, {X : Fin n → S | (∫ z, ψ k (F j z) ∂P) ≤
        (1 / (n : ℝ)) * ∑ i, ψ k (F j (X i)) +
        2 * FoundationsML.MultiClass.RademacherComplexity P (G k) n +
        Real.sqrt (Real.log (1 / δ k) / (2 * n))} := by
      ext X; simp only [Good, G, Set.forall_mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
    refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).add_const _).add_const _
    exact (hψm k).comp ((hFm j).comp (measurable_pi_apply i))
  have hGood_prob : ∀ k, 1 - δ k ≤ (μ (Good k)).toReal := by
    intro k
    refine FoundationsML.MultiClass.rademacher_bound_measurable_suprema P (G k) (hGb k) (hGm k) n hn
      ?_ ?_ ?_ (δ k) (hδ0 k) (hδ1 k)
    · simp only [G, sSup_image_range]
      refine Measurable.iSup fun j => measurable_const.sub (measurable_const.mul
        (Finset.measurable_sum _ fun i _ => ?_))
      exact (hψm k).comp ((hFm j).comp (measurable_pi_apply i))
    · simp only [G, sSup_image_range]
      refine Measurable.iSup fun j => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact ((hψm k).comp ((hFm j).comp ((measurable_pi_apply i).comp measurable_snd))).sub
        ((hψm k).comp ((hFm j).comp ((measurable_pi_apply i).comp measurable_fst)))
    · intro σ
      simp only [G, sSup_image_range]
      refine Measurable.iSup fun j => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact measurable_const.mul ((hψm k).comp ((hFm j).comp (measurable_pi_apply i)))
  have hcompl : ∀ k, μ (Good k)ᶜ ≤ ENNReal.ofReal (δ k) := by
    intro k
    rw [prob_compl_eq_one_sub (hGood_meas k), tsub_le_iff_right]
    have hfin : μ (Good k) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add (hδ0 k).le ENNReal.toReal_nonneg]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hGood_prob k])
  -- Rademacher complexity of the composed class
  have hRC : ∀ k, FoundationsML.MultiClass.RademacherComplexity P (G k) n ≤ L k * (Real.sqrt (Real.pi / 2) * Gn) := by
    intro k
    have hpt : ∀ X : Fin n → S, FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X ≤
        L k * (Real.sqrt (Real.pi / 2) * Gabs X) := by
      intro X
      have hT := FoundationsML.SVM.talagrands_lemma_v2 (Set.range F) ⟨-B, B, by
          rintro _ ⟨j, rfl⟩ x; exact abs_le.1 (hB j x)⟩ X (fun _ => ψ k) (L k) (hL k)
        (fun _ => hψlip k)
      have e1 : FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X =
          (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
            sSup ((fun h : S → ℝ => (1 / (n : ℝ)) * ∑ i : Fin n,
              (if σ i then (1 : ℝ) else -1) * ψ k (h (X i))) '' Set.range F) := by
        simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      have e2 : FoundationsML.SVM.EmpiricalRademacherComplexity (Set.range F) X ≤
          Real.sqrt (Real.pi / 2) * Gabs X := by
        have hK := FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class
          n hn X (Set.range F) ⟨_, ⟨Classical.arbitrary ι, rfl⟩⟩
          ⟨B, by rintro _ ⟨j, rfl⟩ i; exact hB j (X i)⟩
        have e : (fun g : Fin n → ℝ => ⨆ f : Set.range F, (1 / (n : ℝ)) * ∑ i, g i * (f : S → ℝ) (X i)) =
            fun g => ⨆ j, (1 / (n : ℝ)) * ∑ i, g i * F j (X i) :=
          funext fun g => iSup_range_eq (fun f : S → ℝ => (1 / (n : ℝ)) * ∑ i, g i * f (X i)) F
        rw [e] at hK
        refine (le_of_eq ?_).trans (hK.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)))
        · simp only [FoundationsML.SVM.EmpiricalRademacherComplexity,
            FoundationsML.MultiClass.EmpiricalRademacherComplexity]
        · by_cases hi : Integrable (fun g : Fin n → ℝ => ⨆ j, (1 / (n : ℝ)) * ∑ i, g i * F j (X i)) γ
          · exact integral_mono hi (hJint X) fun g =>
              ciSup_mono ⟨Aγ g, by rintro _ ⟨j, rfl⟩; exact hLin X g j⟩ fun j => le_abs_self _
          · rw [integral_undef hi]; exact hGabs_nonneg X
      rw [e1]; exact hT.trans (mul_le_mul_of_nonneg_left e2 (hL k))
    have hEm : Measurable fun X : Fin n → S =>
        FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X := by
      simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
      refine Measurable.iSup fun j => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact measurable_const.mul ((hψm k).comp ((hFm j).comp (measurable_pi_apply i)))
    have hEb : ∀ X : Fin n → S,
        |FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X| ≤ 1 := by
      intro X
      simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 1 / (2 : ℝ) ^ n * |∑ σ : Fin n → Bool, ⨆ j, 1 / (n : ℝ) * ∑ i : Fin n,
            (if σ i then (1 : ℝ) else -1) * ψ k (F j (X i))|
          ≤ 1 / (2 : ℝ) ^ n * ∑ _σ : Fin n → Bool, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun σ _ => abs_iSup_le _ 1 fun j => hsgnB σ _ 1 fun i => ?_))
              (by positivity)
            rw [abs_of_nonneg (hψ01 k _).1]; exact (hψ01 k _).2
        _ = 1 := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; field_simp
    have hEint : Integrable (fun X : Fin n → S =>
        FoundationsML.MultiClass.EmpiricalRademacherComplexity (G k) X) μ :=
      Integrable.of_bound hEm.aestronglyMeasurable 1 (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs]; exact hEb X)
    simp only [FoundationsML.MultiClass.RademacherComplexity]
    rw [hGn, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono hEint ((hGabs_int.const_mul _).const_mul _) hpt
  -- inclusion of the bad event in the union of complements
  have hsub : {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) +
          Real.sqrt (2 * Real.pi) * L k * Gn + Real.sqrt (Real.log (k + 1) / n))) +
          (t + 2) / Real.sqrt n} ⊆ ⋃ k, (Good k)ᶜ := by
    rintro X ⟨j, hj⟩
    have hbdd : BddBelow (Set.range fun k : ℕ => (1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) +
        Real.sqrt (2 * Real.pi) * L k * Gn + Real.sqrt (Real.log (k + 1) / n)) := by
      refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
      have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) :=
        mul_nonneg (by positivity) (sum_nonneg fun i _ => hφ0 k _)
      have h2 : 0 ≤ Real.sqrt (2 * Real.pi) * L k * Gn :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hL k)) hGn0
      have h3 := Real.sqrt_nonneg (Real.log (k + 1) / n)
      linarith
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (f := fun k : ℕ => (1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) +
        Real.sqrt (2 * Real.pi) * L k * Gn + Real.sqrt (Real.log (k + 1) / n))
      (show _ < (P {x | F j x ≤ 0}).toReal - (t + 2) / Real.sqrt n by linarith)
    refine Set.mem_iUnion.2 ⟨k, fun hG => ?_⟩
    have hg := hG (fun x => ψ k (F j x)) ⟨j, rfl⟩
    -- P{f ≤ 0} ≤ ∫ ψ(f)
    have hint : Integrable (fun z => ψ k (F j z)) P :=
      Integrable.of_bound ((hψm k).comp (hFm j)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 k _).1]; exact (hψ01 k _).2)
    have hPle : (P {x | F j x ≤ 0}).toReal ≤ ∫ z, ψ k (F j z) ∂P := by
      have hms : MeasurableSet {x | F j x ≤ 0} := measurableSet_le (hFm j) measurable_const
      have : (P {x | F j x ≤ 0}).toReal = ∫ z, Set.indicator (Set.Iic (0 : ℝ)) 1 (F j z) ∂P := by
        have e : (fun z => Set.indicator (Set.Iic (0 : ℝ)) (1 : ℝ → ℝ) (F j z)) =
            Set.indicator {x | F j x ≤ 0} (1 : S → ℝ) := by
          funext z; by_cases hz : F j z ≤ 0 <;> simp [Set.indicator, hz]
        rw [e, integral_indicator_one hms, measureReal_def]
      rw [this]
      refine integral_mono_of_nonneg (ae_of_all _ fun z => Set.indicator_nonneg
        (fun _ _ => zero_le_one) _) hint (ae_of_all _ fun z => hindψ k _)
    have hPn : (1 / (n : ℝ)) * ∑ i, ψ k (F j (X i)) ≤ (1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _) (by positivity)
    have hs2 : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hR2 : 2 * FoundationsML.MultiClass.RademacherComplexity P (G k) n ≤
        Real.sqrt (2 * Real.pi) * L k * Gn := by
      have := hRC k; rw [hs2]; nlinarith
    have h2n : 0 ≤ 2 / Real.sqrt n := by positivity
    have htn : (t + 2) / Real.sqrt n = t / Real.sqrt n + 2 / Real.sqrt n := by ring
    rw [hsq k] at hg
    linarith
  -- summation
  have hsum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have hδle : ∀ k : ℕ, δ k ≤ Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have ha := hloga k
    have hsa := Real.sq_sqrt ha
    have hst := Real.sqrt_nonneg (Real.log (k + 1))
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    calc δ k ≤ Real.exp (-2 * t ^ 2 + -2 * Real.log (k + 1)) :=
          Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht.le hst])
      _ = Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
          rw [Real.exp_add, show -2 * Real.log ((k : ℝ) + 1) = -(Real.log (k + 1) + Real.log (k + 1))
            by ring, Real.exp_neg, Real.exp_add, Real.exp_log hk1]; ring
  calc μ {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) +
          Real.sqrt (2 * Real.pi) * L k * Gn + Real.sqrt (Real.log (k + 1) / n))) +
          (t + 2) / Real.sqrt n}
      ≤ μ (⋃ k, (Good k)ᶜ) := measure_mono hsub
    _ ≤ ∑' k, μ (Good k)ᶜ := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-2 * t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
        ENNReal.tsum_le_tsum fun k => (hcompl k).trans (ENNReal.ofReal_le_ofReal (hδle k))
    _ = ENNReal.ofReal (Real.exp (-2 * t ^ 2) * (Real.pi ^ 2 / 6)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left _).summable,
          (hsum.mul_left _).tsum_eq]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp := Real.pi_lt_d2
        have hp0 := Real.pi_pos
        have he := Real.exp_pos (-2 * t ^ 2)
        have h2 : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left h2 he.le]
