-- Prove2me | solution 1 for XuMannorRobust.Standard.Supplement.theorem2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:31:31.91339+00:00
-- url     : https://prove2.me/submissions/b457f615-d624-4445-8215-963b640ec714

import Mathlib
import Definitions.hex_80.hex_a5.Def_XuMannorRobust_Standard_IsRobust
import Definitions.hex_a9.hex_d9.Def_XuMannorRobust_Quantile_LossQuantile

open MeasureTheory XuMannorRobust.Quantile

open XuMannorRobust
open XuMannorRobust.Standard

/-- Theorem 2, both parts on the same event. The published corrected truncated
mean and zero-level convention are reused without alteration. -/
theorem solution {Z H : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (l : H → Z → ℝ) (M : ℝ)
    (hl_bound : ∀ h z, 0 ≤ l h z ∧ l h z ≤ M)
    (hl_meas : ∀ h, Measurable (l h))
    {n : ℕ} (hn : 0 < n) (A : (Fin n → Z) → H)
    (K : ℕ) (ε : (Fin n → Z) → ℝ) (hA : IsRobust l A K ε)
    (δ : ℝ) (hδ : 0 < δ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlevels : 0 ≤ β - Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)) ∧
      β - Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)) ≤
        β + Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)) ∧
      β + Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)) ≤ 1) :
    (Measure.pi fun _ : Fin n => μ) {s : Fin n → Z | ¬
      ((lossQuantile l (A s)
          (β - Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)))
          (empiricalMeasure s) - ε s ≤ lossQuantile l (A s) β μ ∧
        lossQuantile l (A s) β μ ≤ lossQuantile l (A s)
          (β + Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)))
          (empiricalMeasure s) + ε s) ∧
       (lossTruncatedMean l (A s)
          (β - Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)))
          (empiricalMeasure s) - ε s ≤ lossTruncatedMean l (A s) β μ ∧
        lossTruncatedMean l (A s) β μ ≤ lossTruncatedMean l (A s)
          (β + Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)))
          (empiricalMeasure s) + ε s))} ≤ ENNReal.ofReal δ := by
            have hint : ∀ (ν : Measure Z), IsProbabilityMeasure ν → ∀ φ : Z → ℝ, Measurable φ →
                ∀ B : ℝ, (∀ z, |φ z| ≤ B) → Integrable φ ν := by
              intro ν hν φ hφ B hB
              exact Integrable.of_bound hφ.aestronglyMeasurable B (Filter.Eventually.of_forall (fun z => by
                simpa [Real.norm_eq_abs] using hB z))
            have hintmax : ∀ (ν : Measure Z), IsProbabilityMeasure ν → ∀ (L : Z → ℝ), Measurable L →
                (∀ z, 0 ≤ L z ∧ L z ≤ M) → ∀ c : ℝ, Integrable (fun z => max (c - L z) 0) ν := by
              intro ν hν L hL hLb c
              refine hint ν hν _ (by fun_prop) (|c|) (fun z => ?_)
              rw [abs_le]; constructor
              · have := le_max_right (c - L z) 0; linarith [abs_nonneg c]
              · apply max_le (by linarith [le_abs_self c, (hLb z).1]) (abs_nonneg c)
            have F2 : ∀ (ν : Measure Z), IsProbabilityMeasure ν → ∀ (L : Z → ℝ), Measurable L →
                (∀ z, 0 ≤ L z ∧ L z ≤ M) → ∀ b : ℝ,
                ν.real (L ⁻¹' Set.Iio (quantileValue (ν.map L) b)) ≤ b →
                b ≤ ν.real (L ⁻¹' Set.Iic (quantileValue (ν.map L) b)) →
                truncatedMean (ν.map L) b = b * quantileValue (ν.map L) b -
                  ∫ z, max (quantileValue (ν.map L) b - L z) 0 ∂ν := by
              intro ν hν L hL hLb b hIio hIic
              set Q := quantileValue (ν.map L) b with hQ
              have hA : MeasurableSet (L ⁻¹' Set.Iio Q) := hL measurableSet_Iio
              have hLint : Integrable L ν := hint ν hν L hL M (fun z => by
                rw [abs_le]; constructor <;> linarith [(hLb z).1, (hLb z).2])
              have key : ∫ z, max (Q - L z) 0 ∂ν = Q * ν.real (L ⁻¹' Set.Iio Q) -
                  ∫ z in L ⁻¹' Set.Iio Q, L z ∂ν := by
                have : (fun z => max (Q - L z) 0) = (L ⁻¹' Set.Iio Q).indicator (fun z => Q - L z) := by
                  ext z
                  by_cases h : L z < Q
                  · simp [Set.indicator, h]; linarith
                  · simp [Set.indicator, h]; linarith [not_lt.mp h]
                rw [this, integral_indicator hA, integral_sub (integrable_const Q) hLint.integrableOn,
                  setIntegral_const]
                simp [smul_eq_mul, mul_comm]
              have hsetint : ∫ x in Set.Iio Q, x ∂(ν.map L) = ∫ z in L ⁻¹' Set.Iio Q, L z ∂ν :=
                setIntegral_map measurableSet_Iio measurable_id.aestronglyMeasurable hL.aemeasurable
              unfold truncatedMean
              rw [← hQ, Measure.map_apply hL (measurableSet_singleton Q), Measure.map_apply hL measurableSet_Iio,
                hsetint, ← measureReal_def, key]
              split_ifs with h0
              · have h1 : ν.real (L ⁻¹' Set.Iic Q) ≤ ν.real (L ⁻¹' Set.Iio Q) + ν.real (L ⁻¹' {Q}) := by
                  rw [← Set.Iio_union_right, Set.preimage_union]; exact measureReal_union_le _ _
                have h2 : ν.real (L ⁻¹' {Q}) = 0 := by rw [measureReal_def, h0]; simp
                have h3 : ν.real (L ⁻¹' Set.Iio Q) = b := by linarith
                rw [h3]; ring
              · ring
            have F3 : ∀ (ν : Measure Z), IsProbabilityMeasure ν → ∀ (L : Z → ℝ), Measurable L →
                (∀ z, 0 ≤ L z ∧ L z ≤ M) → ∀ b : ℝ,
                ν.real (L ⁻¹' Set.Iio (quantileValue (ν.map L) b)) ≤ b →
                b ≤ ν.real (L ⁻¹' Set.Iic (quantileValue (ν.map L) b)) →
                ∀ c : ℝ, b * c - ∫ z, max (c - L z) 0 ∂ν ≤ truncatedMean (ν.map L) b := by
              intro ν hν L hL hLb b hIio hIic c
              rw [F2 ν hν L hL hLb b hIio hIic]
              set Q := quantileValue (ν.map L) b with hQ
              have hsub : ∫ z, max (Q - L z) 0 ∂ν - ∫ z, max (c - L z) 0 ∂ν =
                  ∫ z, (max (Q - L z) 0 - max (c - L z) 0) ∂ν :=
                (integral_sub (hintmax ν hν L hL hLb Q) (hintmax ν hν L hL hLb c)).symm
              rcases le_total c Q with hcQ | hQc
              · have hA : MeasurableSet (L ⁻¹' Set.Iio Q) := hL measurableSet_Iio
                have hle : ∫ z, (max (Q - L z) 0 - max (c - L z) 0) ∂ν ≤
                    ∫ z, (Q - c) * (L ⁻¹' Set.Iio Q).indicator 1 z ∂ν := by
                  apply integral_mono ((hintmax ν hν L hL hLb Q).sub (hintmax ν hν L hL hLb c))
                    (((integrable_const (1:ℝ)).indicator hA).const_mul _)
                  intro z
                  simp only [Pi.sub_apply]
                  by_cases h : L z < Q
                  · simp only [Set.indicator, Set.mem_preimage, Set.mem_Iio, h, if_true, Pi.one_apply, mul_one]
                    rw [max_eq_left (by linarith : 0 ≤ Q - L z)]
                    linarith [le_max_left (c - L z) 0]
                  · simp only [Set.indicator, Set.mem_preimage, Set.mem_Iio, h, if_false, mul_zero]
                    push_neg at h
                    rw [max_eq_right (by linarith : Q - L z ≤ 0), max_eq_right (by linarith : c - L z ≤ 0)]
                    simp
                rw [integral_const_mul, integral_indicator_one hA] at hle
                have := mul_le_mul_of_nonneg_left hIio (sub_nonneg.2 hcQ)
                linarith
              · have hA : MeasurableSet (L ⁻¹' Set.Iic Q) := hL measurableSet_Iic
                have hle : ∫ z, (max (Q - L z) 0 - max (c - L z) 0) ∂ν ≤
                    ∫ z, (Q - c) * (L ⁻¹' Set.Iic Q).indicator 1 z ∂ν := by
                  apply integral_mono ((hintmax ν hν L hL hLb Q).sub (hintmax ν hν L hL hLb c))
                    (((integrable_const (1:ℝ)).indicator hA).const_mul _)
                  intro z
                  simp only [Pi.sub_apply]
                  by_cases h : L z ≤ Q
                  · simp only [Set.indicator, Set.mem_preimage, Set.mem_Iic, h, if_true, Pi.one_apply, mul_one]
                    rw [max_eq_left (by linarith : 0 ≤ Q - L z), max_eq_left (by linarith : 0 ≤ c - L z)]
                    linarith
                  · simp only [Set.indicator, Set.mem_preimage, Set.mem_Iic, h, if_false, mul_zero]
                    push_neg at h
                    rw [max_eq_right (by linarith : Q - L z ≤ 0)]
                    linarith [le_max_right (c - L z) 0]
                rw [integral_const_mul, integral_indicator_one hA] at hle
                have := mul_le_mul_of_nonpos_left hIic (sub_nonpos.2 hQc)
                linarith
            have F1 : ∀ (ν : Measure Z), IsProbabilityMeasure ν → ∀ (L : Z → ℝ), Measurable L →
                (∀ z, 0 ≤ L z ∧ L z ≤ M) → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
                0 ≤ quantileValue (ν.map L) b ∧ quantileValue (ν.map L) b ≤ M ∧
                ν.real (L ⁻¹' Set.Iio (quantileValue (ν.map L) b)) ≤ b ∧
                b ≤ ν.real (L ⁻¹' Set.Iic (quantileValue (ν.map L) b)) ∧
                (b = 0 → quantileValue (ν.map L) b = 0) ∧
                (0 < b → ∀ c, b ≤ ν.real (L ⁻¹' Set.Iic c) → quantileValue (ν.map L) b ≤ c) := by
              intro ν hν L hL hLb b hb0 hb1
              obtain ⟨z0⟩ : Nonempty Z := by
                by_contra h
                rw [not_nonempty_iff] at h
                have h1 : ν Set.univ = 1 := measure_univ
                rw [Set.univ_eq_empty_iff.mpr h] at h1; simp at h1
              have hM : 0 ≤ M := (hLb z0).1.trans (hLb z0).2
              have hset : {c : ℝ | b ≤ ((ν.map L) (Set.Iic c)).toReal} = {c | b ≤ ν.real (L ⁻¹' Set.Iic c)} := by
                ext c; simp [Measure.map_apply hL measurableSet_Iic, measureReal_def]
              have hQdef : quantileValue (ν.map L) b = sInf {c | b ≤ ν.real (L ⁻¹' Set.Iic c)} := by
                unfold quantileValue; rw [hset]
              set S := {c | b ≤ ν.real (L ⁻¹' Set.Iic c)} with hS
              set Q := quantileValue (ν.map L) b with hQ
              have hneg : ∀ c, c < 0 → L ⁻¹' Set.Iio c = ∅ ∧ L ⁻¹' Set.Iic c = ∅ := by
                intro c hc
                constructor <;> (ext z; simp; linarith [(hLb z).1])
              have hMS : M ∈ S := by
                have : L ⁻¹' Set.Iic M = Set.univ := by ext z; simp [(hLb z).2]
                simp only [hS, Set.mem_setOf_eq, this]; simp [hb1]
              have hup : ∀ c d, c ∈ S → c ≤ d → d ∈ S := by
                intro c d hc hcd
                exact le_trans hc (measureReal_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr hcd)))
              rcases hb0.eq_or_lt with hb | hb
              · subst hb
                have hSu : S = Set.univ := by ext c; simp [hS]
                have hQ0 : Q = 0 := by
                  rw [hQdef, hSu]; apply Real.sInf_of_not_bddBelow
                  rintro ⟨m, hm⟩
                  have := hm (Set.mem_univ (m - 1)); linarith
                refine ⟨hQ0.ge, hQ0 ▸ hM, ?_, measureReal_nonneg, fun _ => hQ0, fun h => absurd h (lt_irrefl _)⟩
                have h0 : L ⁻¹' Set.Iio 0 = ∅ := by ext z; simp [(hLb z).1]
                rw [hQ0, h0]; simp
              · have hbdd : BddBelow S := ⟨0, fun c hc => by
                  by_contra h; push_neg at h
                  have h1 := (hneg c h).2
                  simp only [hS, Set.mem_setOf_eq, h1] at hc; simp at hc; linarith⟩
                have hne : S.Nonempty := ⟨M, hMS⟩
                have hQ0 : 0 ≤ Q := by
                  rw [hQdef]; apply le_csInf hne
                  intro c hc; by_contra h; push_neg at h
                  have h1 := (hneg c h).2
                  simp only [hS, Set.mem_setOf_eq, h1] at hc; simp at hc; linarith
                have hQM : Q ≤ M := by rw [hQdef]; exact csInf_le hbdd hMS
                have hle : ∀ c, b ≤ ν.real (L ⁻¹' Set.Iic c) → Q ≤ c := fun c hc => by
                  rw [hQdef]; exact csInf_le hbdd hc
                have hgt : ∀ y, Q < y → y ∈ S := by
                  intro y hy
                  rw [hQdef] at hy
                  obtain ⟨c, hc, hcy⟩ := exists_lt_of_csInf_lt hne hy
                  exact hup c y hc hcy.le
                haveI : IsProbabilityMeasure (ν.map L) := Measure.isProbabilityMeasure_map hL.aemeasurable
                have hcdf : ∀ x, ProbabilityTheory.cdf (ν.map L) x = ν.real (L ⁻¹' Set.Iic x) := by
                  intro x; rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hL measurableSet_Iic]
                have hQS : b ≤ ν.real (L ⁻¹' Set.Iic Q) := by
                  rw [← hcdf]
                  have hc := ((ProbabilityTheory.cdf (ν.map L)).right_continuous Q).mono Set.Ioi_subset_Ici_self
                  apply ge_of_tendsto hc.tendsto
                  apply eventually_nhdsWithin_of_forall
                  intro y hy; rw [hcdf]; exact hgt y hy
                have hIio : ν.real (L ⁻¹' Set.Iio Q) ≤ b := by
                  have hU : L ⁻¹' Set.Iio Q = ⋃ k : ℕ, L ⁻¹' Set.Iic (Q - 1 / ((k:ℝ) + 1)) := by
                    ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
                    constructor
                    · intro h
                      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
                      exact ⟨k, by linarith⟩
                    · rintro ⟨k, hk⟩
                      have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
                      linarith
                  have hmono : Monotone (fun k : ℕ => L ⁻¹' Set.Iic (Q - 1 / ((k:ℝ) + 1))) := by
                    intro i j hij
                    apply Set.preimage_mono; apply Set.Iic_subset_Iic.mpr
                    have : (1:ℝ) / ((j:ℝ) + 1) ≤ 1 / ((i:ℝ) + 1) := by
                      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hij 1
                    linarith
                  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
                  rw [← hU] at ht
                  have hle' : ν (L ⁻¹' Set.Iio Q) ≤ ENNReal.ofReal b := by
                    apply le_of_tendsto' ht
                    intro k
                    simp only [Function.comp]
                    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb0]
                    by_contra h; push_neg at h
                    have := hle _ h.le
                    have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
                    linarith
                  exact ENNReal.toReal_le_of_le_ofReal hb0 hle'
                exact ⟨hQ0, hQM, hIio, hQS, fun h => absurd h hb.ne', fun _ => hle⟩
            have hempP : ∀ s : Fin n → Z, IsProbabilityMeasure (empiricalMeasure s) := by
              intro s; constructor
              simp [empiricalMeasure]
              exact ENNReal.inv_mul_cancel (by simp; omega) (by simp)
            have hemp : ∀ (s : Fin n → Z) (φ : Z → ℝ), Measurable φ → ∀ B : ℝ, (∀ z, |φ z| ≤ B) →
                ∫ z, φ z ∂(empiricalMeasure s) = (1 / (n:ℝ)) * ∑ j, φ (s j) := by
              intro s φ hφ B hB
              unfold empiricalMeasure
              rw [integral_smul_measure, integral_finset_sum_measure]
              · simp [integral_dirac' _ _ hφ.stronglyMeasurable]
              · intro j _
                exact Integrable.of_bound hφ.aestronglyMeasurable B (Filter.Eventually.of_forall (fun z => by
                  simpa [Real.norm_eq_abs] using hB z))
            by_cases hδ1 : 1 ≤ δ
            · calc _ ≤ 1 := prob_le_one
                _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
            push_neg at hδ1
            obtain ⟨C, hCm, hCdisj, hCU, hCrob⟩ := hA
            have hex : ∀ z, ∃ i, z ∈ C i := fun z => by
              have : z ∈ ⋃ i, C i := hCU ▸ Set.mem_univ z
              simpa using this
            choose cell hcell using hex
            have hcell_iff : ∀ z i, z ∈ C i ↔ cell z = i := fun z i => ⟨fun h => by
                by_contra hne; exact Set.disjoint_left.mp (hCdisj hne) (hcell z) h, fun h => h ▸ hcell z⟩
            have hpre : ∀ i, cell ⁻¹' {i} = C i := fun i => by ext z; simp [hcell_iff]
            have hcellm : Measurable cell := measurable_to_countable' (fun i => by rw [hpre]; exact hCm i)
            have hrob : ∀ s j z, cell (s j) = cell z → |l (A s) (s j) - l (A s) z| ≤ ε s :=
              fun s j z h => hCrob s j z (cell z) (h ▸ hcell (s j)) (hcell z)
            have hacm : ∀ a : Fin K → ℝ, Measurable (fun z => a (cell z)) :=
              fun a => (measurable_of_countable a).comp hcellm
            have hint_cell : ∀ a : Fin K → ℝ, ∫ z, a (cell z) ∂μ = ∑ i, a i * μ.real (C i) := by
              intro a
              have h1 : ∀ z, a (cell z) = ∑ i, a i * (C i).indicator 1 z := by
                intro z
                rw [Finset.sum_eq_single (cell z)]
                · simp [hcell z]
                · intro i _ hi
                  have : z ∉ C i := fun h => hi ((hcell_iff z i).mp h).symm
                  simp [this]
                · simp
              simp_rw [h1]
              rw [integral_finset_sum]
              · apply Finset.sum_congr rfl; intro i _
                rw [integral_const_mul, integral_indicator_one (hCm i)]
              · intro i _
                exact ((integrable_const (1:ℝ)).indicator (hCm i)).const_mul (a i)
            have hsum_cell : ∀ (s : Fin n → Z) (a : Fin K → ℝ), ∑ j, a (cell (s j)) =
                ∑ i, a i * ((Finset.univ.filter (fun j => cell (s j) = i)).card : ℝ) := by
              intro s a
              rw [← Finset.sum_fiberwise Finset.univ (fun j => cell (s j)) (fun j => a (cell (s j)))]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])]
              simp [mul_comm]
            set r := Real.sqrt ((2 * (K : ℝ) * Real.log 2 + 2 * Real.log (1 / δ)) / (n : ℝ)) with hr
            have hr0 : 0 ≤ r := Real.sqrt_nonneg _
            have hnpos : (0:ℝ) < n := by exact_mod_cast hn
            have hfwd : ∀ s : Fin n → Z, (∀ S : Finset (Fin K), ∑ j, ((if cell (s j) ∈ S then (1:ℝ) else 0) -
                ∫ z, (if cell z ∈ S then (1:ℝ) else 0) ∂μ) < n * r) →
                ∀ (f g : Z → ℝ) (t : ℝ), Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ t) →
                (∀ j z, cell (s j) = cell z → f (s j) ≤ g z) →
                (1 / (n:ℝ)) * ∑ j, f (s j) ≤ ∫ z, g z ∂μ + r * t := by
              intro s hG f g t hgm hgb hfg
              have ht : 0 ≤ t := (hgb (s ⟨0, hn⟩)).1.trans (hgb _).2
              set a : Fin K → ℝ := fun i => ⨅ z : C i, g z with ha
              have hbdd : ∀ i, BddBelow (Set.range (fun z : C i => g z)) :=
                fun i => ⟨0, by rintro _ ⟨w, rfl⟩; exact (hgb w).1⟩
              have ha0 : ∀ i, 0 ≤ a i ∧ a i ≤ t := by
                intro i
                rcases isEmpty_or_nonempty (C i) with h | h
                · simp only [ha, Real.iInf_of_isEmpty]; exact ⟨le_rfl, ht⟩
                · haveI := h
                  obtain ⟨w⟩ := h
                  exact ⟨le_ciInf (fun z => (hgb z).1), (ciInf_le (hbdd i) w).trans (hgb w).2⟩
              have hfa : ∀ j, f (s j) ≤ a (cell (s j)) := by
                intro j
                haveI : Nonempty (C (cell (s j))) := ⟨⟨s j, hcell _⟩⟩
                exact le_ciInf (fun z => hfg j z ((hcell_iff z _).mp z.2).symm)
              have hag : ∀ z, a (cell z) ≤ g z := fun z => ciInf_le (hbdd (cell z)) ⟨z, hcell z⟩
              have hint_g : Integrable g μ := hint μ inferInstance g hgm t
                (fun z => by rw [abs_of_nonneg (hgb z).1]; exact (hgb z).2)
              have hint_a : Integrable (fun z => a (cell z)) μ := hint μ inferInstance _ (hacm a) t
                (fun z => by rw [abs_of_nonneg (ha0 _).1]; exact (ha0 _).2)
              have h1 : ∫ z, a (cell z) ∂μ ≤ ∫ z, g z ∂μ := integral_mono hint_a hint_g hag
              rw [hint_cell] at h1
              have h2 : ∑ j, f (s j) ≤ ∑ j, a (cell (s j)) := Finset.sum_le_sum (fun j _ => hfa j)
              rw [hsum_cell] at h2
              set N : Fin K → ℝ := fun i => ((Finset.univ.filter (fun j => cell (s j) = i)).card : ℝ) with hN
              set d : Fin K → ℝ := fun i => N i - n * μ.real (C i) with hd
              set S := Finset.univ.filter (fun i => 0 < d i) with hS
              set ind : Fin K → ℝ := fun i => if i ∈ S then (1:ℝ) else 0 with hind
              have e1 : ∑ j, (if cell (s j) ∈ S then (1:ℝ) else 0) = ∑ i, ind i * N i := hsum_cell s ind
              have e2 : ∫ z, (if cell z ∈ S then (1:ℝ) else 0) ∂μ = ∑ i, ind i * μ.real (C i) := hint_cell ind
              have hGS := hG S
              rw [Finset.sum_sub_distrib, e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, e2,
                nsmul_eq_mul] at hGS
              have e3 : ∑ i, ind i * d i = ∑ i, ind i * N i - n * ∑ i, ind i * μ.real (C i) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
                simp only [hd]; ring
              have e4 : ∑ i, a i * d i ≤ ∑ i, t * (ind i * d i) := by
                apply Finset.sum_le_sum; intro i _
                by_cases hi : 0 < d i
                · have : i ∈ S := by simp [hS, hi]
                  simp only [hind, this, if_true, one_mul]
                  exact mul_le_mul_of_nonneg_right (ha0 i).2 hi.le
                · have : i ∉ S := by simp [hS, hi]
                  simp only [hind, this, if_false, zero_mul, mul_zero]
                  exact mul_nonpos_of_nonneg_of_nonpos (ha0 i).1 (not_lt.mp hi)
              rw [← Finset.mul_sum] at e4
              have e5 : ∑ i, a i * d i = ∑ i, a i * N i - n * ∑ i, a i * μ.real (C i) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
                simp only [hd]; ring
              have e6 : t * ∑ i, ind i * d i ≤ t * (n * r) := mul_le_mul_of_nonneg_left (by linarith) ht
              have hfin : ∑ j, f (s j) ≤ n * (∫ z, g z ∂μ + r * t) := by
                have := mul_le_mul_of_nonneg_left h1 hnpos.le
                nlinarith
              rw [one_div, inv_mul_le_iff₀ hnpos]; exact hfin
            have hgood : ∀ s : Fin n → Z, (∀ S : Finset (Fin K), ∑ j, ((if cell (s j) ∈ S then (1:ℝ) else 0) -
                ∫ z, (if cell z ∈ S then (1:ℝ) else 0) ∂μ) < n * r) →
                ((lossQuantile l (A s) (β - r) (empiricalMeasure s) - ε s ≤ lossQuantile l (A s) β μ ∧
                  lossQuantile l (A s) β μ ≤ lossQuantile l (A s) (β + r) (empiricalMeasure s) + ε s) ∧
                 (lossTruncatedMean l (A s) (β - r) (empiricalMeasure s) - ε s ≤ lossTruncatedMean l (A s) β μ ∧
                  lossTruncatedMean l (A s) β μ ≤ lossTruncatedMean l (A s) (β + r) (empiricalMeasure s) + ε s)) := by
              intro s hG
              have hfw := hfwd s hG
              unfold lossQuantile lossTruncatedMean
              set L := l (A s) with hLdef
              have hLm : Measurable L := hl_meas _
              have hLb : ∀ z, 0 ≤ L z ∧ L z ≤ M := hl_bound _
              haveI := hempP s
              have hε0 : 0 ≤ ε s := (abs_nonneg _).trans (hrob s ⟨0, hn⟩ (s ⟨0, hn⟩) rfl)
              have hrobL : ∀ j z, cell (s j) = cell z → L (s j) ≤ L z + ε s ∧ L z ≤ L (s j) + ε s :=
                fun j z h => by
                  have := abs_le.mp (hrob s j z h); constructor <;> linarith [this.1, this.2]
              obtain ⟨qm0, qmM, qmIio, qmIic, -, qmle⟩ := F1 μ inferInstance L hLm hLb β hβ0.le hβ1.le
              obtain ⟨qe0, qeM, qeIio, qeIic, qez, qele⟩ :=
                F1 (empiricalMeasure s) inferInstance L hLm hLb (β - r) hlevels.1 (by linarith [hlevels.2.2])
              obtain ⟨qp0, qpM, qpIio, qpIic, -, qple⟩ :=
                F1 (empiricalMeasure s) inferInstance L hLm hLb (β + r) (by linarith) hlevels.2.2
              have e3 := F2 (empiricalMeasure s) inferInstance L hLm hLb (β - r) qeIio qeIic
              have e4 := F2 μ inferInstance L hLm hLb β qmIio qmIic
              have f3 := F3 μ inferInstance L hLm hLb β qmIio qmIic
              have f4 := F3 (empiricalMeasure s) inferInstance L hLm hLb (β + r) qpIio qpIic
              set qm := quantileValue (μ.map L) β
              set qe := quantileValue ((empiricalMeasure s).map L) (β - r)
              set qp := quantileValue ((empiricalMeasure s).map L) (β + r)
              have hempR : ∀ B, MeasurableSet B →
                  (empiricalMeasure s).real B = (1/(n:ℝ)) * ∑ j, B.indicator 1 (s j) := by
                intro B hB
                rw [← integral_indicator_one hB]
                exact hemp s _ (measurable_one.indicator hB) 1 (fun z => by by_cases h : z ∈ B <;> simp [h])
              have hEint : ∀ c, ∫ z, max (c - L z) 0 ∂(empiricalMeasure s) =
                  (1/(n:ℝ)) * ∑ j, max (c - L (s j)) 0 := by
                intro c
                refine hemp s _ (by fun_prop) (|c|) (fun z => ?_)
                rw [abs_le]; constructor
                · have := le_max_right (c - L z) 0; linarith [abs_nonneg c]
                · apply max_le (by linarith [le_abs_self c, (hLb z).1]) (abs_nonneg c)
              have havg : ∀ (c : ℝ) (φ : Z → ℝ), (1/(n:ℝ)) * ∑ j, (c - φ (s j)) =
                  c - (1/(n:ℝ)) * ∑ j, φ (s j) := by
                intro c φ
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp
              have hu1 : (empiricalMeasure s).real Set.univ = 1 := by simp
              have hu2 : μ.real Set.univ = 1 := by simp
              have hc1 : ∀ c, (L ⁻¹' Set.Ioi c) = (L ⁻¹' Set.Iic c)ᶜ := fun c => by ext z; simp
              have P1 : qe - ε s ≤ qm := by
                rcases hlevels.1.eq_or_lt with h0 | hpos
                · rw [qez h0.symm]; linarith
                · have hfo := hfw ((L ⁻¹' Set.Ioi (qm + ε s)).indicator 1) ((L ⁻¹' Set.Ioi qm).indicator 1) 1
                    (measurable_one.indicator (hLm measurableSet_Ioi))
                    (fun z => by by_cases h : z ∈ L ⁻¹' Set.Ioi qm <;> simp [h])
                    (fun j z hjz => by
                      by_cases h : s j ∈ L ⁻¹' Set.Ioi (qm + ε s)
                      · have : z ∈ L ⁻¹' Set.Ioi qm := by
                          simp only [Set.mem_preimage, Set.mem_Ioi] at h ⊢; linarith [(hrobL j z hjz).1]
                        simp [h, this]
                      · by_cases h' : z ∈ L ⁻¹' Set.Ioi qm <;> simp [h, h'])
                  rw [integral_indicator_one (hLm measurableSet_Ioi), ← hempR _ (hLm measurableSet_Ioi),
                    hc1, hc1, measureReal_compl (hLm measurableSet_Iic),
                    measureReal_compl (hLm measurableSet_Iic)] at hfo
                  rw [hu1, hu2] at hfo
                  exact by linarith [qele hpos (qm + ε s) (by linarith)]
              have P2 : qm ≤ qp + ε s := by
                have hfo := hfw ((L ⁻¹' Set.Iic qp).indicator 1) ((L ⁻¹' Set.Iic (qp + ε s)).indicator 1) 1
                    (measurable_one.indicator (hLm measurableSet_Iic))
                    (fun z => by by_cases h : z ∈ L ⁻¹' Set.Iic (qp + ε s) <;> simp [h])
                    (fun j z hjz => by
                      by_cases h : s j ∈ L ⁻¹' Set.Iic qp
                      · have : z ∈ L ⁻¹' Set.Iic (qp + ε s) := by
                          simp only [Set.mem_preimage, Set.mem_Iic] at h ⊢; linarith [(hrobL j z hjz).2]
                        simp [h, this]
                      · by_cases h' : z ∈ L ⁻¹' Set.Iic (qp + ε s) <;> simp [h, h'])
                rw [integral_indicator_one (hLm measurableSet_Iic), ← hempR _ (hLm measurableSet_Iic)] at hfo
                exact qmle hβ0 (qp + ε s) (by linarith)
              have P3 : truncatedMean ((empiricalMeasure s).map L) (β - r) - ε s ≤ truncatedMean (μ.map L) β := by
                have hfo := hfw (fun z => qe - max (qe - L z) 0) (fun z => qe - max (qe - ε s - L z) 0) qe
                  (by fun_prop)
                  (fun z => ⟨by linarith [max_le (by linarith [(hLb z).1] : qe - ε s - L z ≤ qe) qe0],
                    by linarith [le_max_right (qe - ε s - L z) 0]⟩)
                  (fun j z hjz => by
                    have := max_le_max (by linarith [(hrobL j z hjz).1] : qe - ε s - L z ≤ qe - L (s j))
                      (le_refl (0:ℝ))
                    linarith)
                rw [havg qe (fun z => max (qe - L z) 0), ← hEint,
                  integral_sub (integrable_const _) (hintmax μ inferInstance L hLm hLb _)] at hfo
                simp only [integral_const, smul_eq_mul, hu2, one_mul] at hfo
                have := f3 (qe - ε s)
                have := mul_le_of_le_one_left hε0 hβ1.le
                linarith
              have P4 : truncatedMean (μ.map L) β ≤ truncatedMean ((empiricalMeasure s).map L) (β + r) + ε s := by
                have hfo := hfw (fun z => max (qm - ε s - L z) 0) (fun z => max (qm - L z) 0) qm
                  (by fun_prop)
                  (fun z => ⟨le_max_right _ _, max_le (by linarith [(hLb z).1]) qm0⟩)
                  (fun j z hjz => max_le_max (by linarith [(hrobL j z hjz).2]) (le_refl (0:ℝ)))
                rw [← hEint] at hfo
                have := f4 (qm - ε s)
                have := mul_le_of_le_one_left hε0 hlevels.2.2
                linarith
              exact ⟨⟨P1, P2⟩, ⟨P3, P4⟩⟩
            have hx : 0 ≤ (2 * (K:ℝ) * Real.log 2 + 2 * Real.log (1/δ)) / n := by
              apply div_nonneg _ hnpos.le
              have h1 := Real.log_nonneg (show (1:ℝ) ≤ 1/δ by rw [le_div_iff₀ hδ]; linarith)
              have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
              have h3 : (0:ℝ) ≤ K := Nat.cast_nonneg K
              have := mul_nonneg h3 h2
              linarith
            have hnr : (n:ℝ) * r^2 = 2 * K * Real.log 2 + 2 * Real.log (1/δ) := by
              rw [hr, Real.sq_sqrt hx]; field_simp
            have hfinal : (2:ℝ)^K * Real.exp (-(n * r^2)/2) = δ := by
              rw [hnr, one_div, Real.log_inv]
              have : -(2 * (K:ℝ) * Real.log 2 + 2 * -Real.log δ)/2 = -(K * Real.log 2) + Real.log δ := by ring
              rw [this, Real.exp_add, Real.exp_log hδ, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
              field_simp
            have hE : ∀ S : Finset (Fin K), (Measure.pi fun _ : Fin n => μ)
                {s | (n:ℝ) * r ≤ ∑ j, ((if cell (s j) ∈ S then (1:ℝ) else 0) -
                  ∫ z, (if cell z ∈ S then (1:ℝ) else 0) ∂μ)} ≤ ENNReal.ofReal (Real.exp (-(n * r^2)/2)) := by
              intro S
              set Y : Z → ℝ := fun z => if cell z ∈ S then (1:ℝ) else 0 with hY
              have hYm : Measurable Y := hacm (fun i => if i ∈ S then (1:ℝ) else 0)
              set m := ∫ z, Y z ∂μ with hm
              have hind : ProbabilityTheory.iIndepFun (fun j (s : Fin n → Z) => Y (s j) - m)
                  (Measure.pi fun _ => μ) :=
                ProbabilityTheory.iIndepFun_pi (X := fun _ z => Y z - m) (fun _ => (hYm.sub_const m).aemeasurable)
              have hsg : ∀ j ∈ (Finset.univ : Finset (Fin n)), ProbabilityTheory.HasSubgaussianMGF
                  (fun s : Fin n → Z => Y (s j) - m) ((‖(1:ℝ) - 0‖₊ / 2) ^ 2) (Measure.pi fun _ => μ) := by
                intro j _
                have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ => μ)
                  (X := fun s => Y (s j)) (a := 0) (b := 1) (hYm.comp (measurable_pi_apply j)).aemeasurable
                  (Filter.Eventually.of_forall (fun s => by
                    simp only [Set.mem_Icc, hY]; split_ifs <;> norm_num))
                have hmj : ∫ s, Y (s j) ∂(Measure.pi fun _ => μ) = m := by
                  have := integral_map (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval j)
                    (measurable_pi_apply j).aemeasurable (f := Y)
                    (by rw [(measurePreserving_eval (fun _ : Fin n => μ) j).map_eq]; exact hYm.aestronglyMeasurable)
                  rw [(measurePreserving_eval (fun _ : Fin n => μ) j).map_eq] at this
                  rw [hm, this]
                rw [hmj] at h; exact h
              have hH := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsg
                (ε := n * r) (by positivity)
              have hc : NNReal.toReal (∑ j ∈ (Finset.univ : Finset (Fin n)), (‖(1:ℝ) - 0‖₊ / 2) ^ 2) = n / 4 := by
                simp; ring
              rw [hc] at hH
              have hexp : Real.exp (-(n*r)^2 / (2 * (n / 4))) ≤ Real.exp (-(n * r^2)/2) := by
                apply Real.exp_le_exp.mpr
                have : -(n*r)^2 / (2 * ((n:ℝ) / 4)) = -2 * (n * r^2) := by field_simp; ring
                rw [this]
                nlinarith [mul_nonneg hnpos.le (sq_nonneg r)]
              rw [← ofReal_measureReal]
              apply ENNReal.ofReal_le_ofReal
              exact hH.trans hexp
            have hsub : {s : Fin n → Z | ¬
                ((lossQuantile l (A s) (β - r) (empiricalMeasure s) - ε s ≤ lossQuantile l (A s) β μ ∧
                  lossQuantile l (A s) β μ ≤ lossQuantile l (A s) (β + r) (empiricalMeasure s) + ε s) ∧
                 (lossTruncatedMean l (A s) (β - r) (empiricalMeasure s) - ε s ≤ lossTruncatedMean l (A s) β μ ∧
                  lossTruncatedMean l (A s) β μ ≤ lossTruncatedMean l (A s) (β + r) (empiricalMeasure s) + ε s))} ⊆
                ⋃ S ∈ (Finset.univ : Finset (Finset (Fin K))), {s | (n:ℝ) * r ≤ ∑ j,
                  ((if cell (s j) ∈ S then (1:ℝ) else 0) - ∫ z, (if cell z ∈ S then (1:ℝ) else 0) ∂μ)} := by
              intro s hs
              by_contra hne
              apply hs
              apply hgood s
              intro S
              by_contra h
              push_neg at h
              exact hne (Set.mem_iUnion₂.2 ⟨S, Finset.mem_univ S, h⟩)
            calc _ ≤ _ := measure_mono hsub
              _ ≤ _ := measure_biUnion_finset_le _ _
              _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin K))), ENNReal.ofReal (Real.exp (-(n * r^2)/2)) :=
                  Finset.sum_le_sum (fun S _ => hE S)
              _ = ENNReal.ofReal δ := by
                  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
                  congr 1
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
                  push_cast
                  exact hfinal
