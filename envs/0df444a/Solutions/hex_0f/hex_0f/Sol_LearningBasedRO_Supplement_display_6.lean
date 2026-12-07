-- Prove2me | solution 1 for LearningBasedRO.Supplement.display_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:07:29.185699+00:00
-- url     : https://prove2.me/submissions/62af6cad-44e9-45db-8fed-2c91047dfc81

import Mathlib
import Definitions.hex_84.hex_77.Def_LearningBasedRO_Model
import Definitions.hex_85.hex_bd.Def_LearningBasedRO_Supplement_uniformOrderStatLaw

open MeasureTheory ProbabilityTheory

open LearningBasedRO
open LearningBasedRO.Supplement

/-- **(6).** Conditional on `D₁ = d₁`, the coverage of the learned set is
`P(ξ ∈ U) = P(t(ξ) ≤ t(ξ²₍ᵢ*₎)) = F(t(ξ²₍ᵢ*₎))`, with `F` the distribution function of `t(ξ)`,
`ξ ~ P`, and it is distributed as `U₍ᵢ*₎`, the `i*`-th ranked variable among `n₂` uniform variables
on `[0,1]`, equivalently as `Beta(i*, n₂ - i* + 1)`.
Hong–Huang–Lam, arXiv:1704.04342v2, (6) and the sentence after it, p.10.

**Formalization Note** "Conditional on `D₁`" is the section at a fixed realization `d₁`: the law is
over `D₂ ~ P^{n₂}` (`Measure.pi`). The hypotheses are those of Theorem 1 at `d₁` (`t d₁`
measurable, `t(ξ)` atomless, i.e. "continuous"), with the sample-size condition that makes `i*`
a valid rank. Conclusions: the coverage `d₂ ↦ P(U(d₁, d₂))` (as a real number) is measurable, it
equals `F(t(ξ²₍ᵢ*₎))` pointwise (`F = cdf (P ∘ (t d₁)⁻¹)`), its law is that of `U₍ᵢ*₎`, and the
law of `U₍ᵢ*₎` is Mathlib's `betaMeasure i* (n₂ - i* + 1)`. Order statistics keep ties. -/
theorem solution {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (n₁ n₂ : ℕ) (ϵ δ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn₂ : Real.log δ / Real.log (1 - ϵ) ≤ (n₂ : ℝ)) (t : (Fin n₁ → E) → E → ℝ)
    (d₁ : Fin n₁ → E) (ht : Measurable (t d₁)) (hcont : NullSingletonClass (P.map (t d₁))) :
    Measurable (fun d₂ : Fin n₂ → E => (P (uncertaintySet t ϵ δ (d₁, d₂))).toReal) ∧
      (∀ d₂ : Fin n₂ → E, (P (uncertaintySet t ϵ δ (d₁, d₂))).toReal =
        cdf (P.map (t d₁)) (orderStat (fun i => t d₁ (d₂ i)) (iStar n₂ ϵ δ))) ∧
      (Measure.pi fun _ : Fin n₂ => P).map
          (fun d₂ : Fin n₂ → E => (P (uncertaintySet t ϵ δ (d₁, d₂))).toReal) =
        uniformOrderStatLaw n₂ (iStar n₂ ϵ δ) ∧
      uniformOrderStatLaw n₂ (iStar n₂ ϵ δ) =
        betaMeasure (iStar n₂ ϵ δ : ℝ) ((n₂ : ℝ) - (iStar n₂ ϵ δ : ℝ) + 1) := by
          classical
          have hvalid : 1 ≤ iStar n₂ ϵ δ ∧ iStar n₂ ϵ δ ≤ n₂ := by
            have hl1 : Real.log (1 - ϵ) < 0 := Real.log_neg (by linarith) (by linarith)
            have hl2 : Real.log δ < 0 := Real.log_neg hδ0 hδ1
            have hnpos : 0 < (n₂ : ℝ) := lt_of_lt_of_le (div_pos_of_neg_of_neg hl2 hl1) hn₂
            have hmem : n₂ ∈ iStarSet n₂ ϵ δ := by
              refine ⟨by exact_mod_cast hnpos, le_rfl, ?_⟩
              have hsum : ∑ k ∈ Finset.range n₂, binomTerm n₂ ϵ k = 1 - (1 - ϵ) ^ n₂ := by
                have h := add_pow (1 - ϵ) ϵ n₂
                rw [show 1 - ϵ + ϵ = 1 by ring, one_pow, Finset.sum_range_succ] at h
                simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one] at h
                unfold binomTerm
                have : ∑ k ∈ Finset.range n₂, (n₂.choose k : ℝ) * (1 - ϵ) ^ k * ϵ ^ (n₂ - k)
                    = ∑ k ∈ Finset.range n₂, (1 - ϵ) ^ k * ϵ ^ (n₂ - k) * (n₂.choose k : ℝ) :=
                  Finset.sum_congr rfl (fun k _ => by ring)
                rw [this]; linarith
              rw [hsum]
              have : (1 - ϵ) ^ n₂ ≤ δ := by
                rw [← Real.exp_log hδ0, ← Real.exp_log (pow_pos (by linarith : (0:ℝ) < 1 - ϵ) n₂),
                  Real.exp_le_exp, Real.log_pow]
                rw [div_le_iff_of_neg hl1] at hn₂
                linarith
              linarith
            have hne : (iStarSet n₂ ϵ δ).Nonempty := ⟨n₂, hmem⟩
            have := Nat.sInf_mem hne
            exact ⟨this.1, this.2.1⟩
          have hkey : ∀ (n r : ℕ), 1 ≤ r → r ≤ n → ∀ a : ℝ, {y : Fin n → ℝ | orderStat y r ≤ a} =
              ⋃ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => r ≤ S.card)),
                Set.pi Set.univ (fun i => if i ∈ S then Set.Iic a else Set.Ioi a) := by
            classical
            intro n r h1 h2 a
            ext y
            have hc : orderStat y r ≤ a ↔ r ≤ (Finset.univ.filter (fun i => y i ≤ a)).card := by
              unfold orderStat
              rw [dif_pos ⟨h1, h2⟩]
              have := Tuple.lt_card_le_iff_apply_le_of_monotone (f := y ∘ Tuple.sort y)
                (j := ⟨r - 1, by omega⟩) (a := a) (Tuple.monotone_sort y)
              have hcard : (Finset.univ.filter (fun i => (y ∘ Tuple.sort y) i ≤ a)).card =
                  (Finset.univ.filter (fun i => y i ≤ a)).card :=
                Finset.card_equiv (Tuple.sort y) (by intro i; simp)
              rw [hcard] at this
              simp only [Function.comp_apply] at this
              rw [← this]
              omega
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_pi, Set.mem_univ, forall_true_left, exists_prop]
            rw [hc]
            constructor
            · intro h
              refine ⟨_, h, fun i => ?_⟩
              by_cases hi : y i ≤ a
              · simp [hi]
              · simp [hi]; exact lt_of_not_ge hi
            · rintro ⟨S, hS, hy⟩
              have : Finset.univ.filter (fun i => y i ≤ a) = S := by
                ext i
                have := hy i
                by_cases hi : i ∈ S
                · simp only [hi, if_true, Set.mem_Iic] at this; simp [hi, this]
                · simp only [hi, if_false, Set.mem_Ioi] at this; simp [hi, this.not_ge]
              rw [this]; exact hS
          have hmeasOS : ∀ (n r : ℕ), 1 ≤ r → r ≤ n → Measurable (fun y : Fin n → ℝ => orderStat y r) := by
            intro n r h1 h2
            apply measurable_of_Iic; intro a
            rw [show (fun y : Fin n → ℝ => orderStat y r) ⁻¹' Set.Iic a = {y | orderStat y r ≤ a} from rfl,
              hkey n r h1 h2 a]
            exact Finset.measurableSet_biUnion _ (fun S _ => MeasurableSet.univ_pi (fun i => by
              split_ifs
              · exact measurableSet_Iic
              · exact measurableSet_Ioi))
          have hcomm : ∀ (n r : ℕ) (y : Fin n → ℝ) (g : ℝ → ℝ), Monotone g → 1 ≤ r → r ≤ n →
              orderStat (fun i => g (y i)) r = g (orderStat y r) := by
            intro n r y g hg h1 h2
            unfold orderStat
            rw [dif_pos ⟨h1, h2⟩, dif_pos ⟨h1, h2⟩]
            have := (Tuple.comp_sort_eq_comp_iff_monotone (f := fun i => g (y i)) (σ := Tuple.sort y)).mpr
              (hg.comp (Tuple.monotone_sort y))
            exact (congrFun this ⟨r - 1, by omega⟩).symm
          set μ := P.map (t d₁) with hμ
          have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map ht.aemeasurable
          set F := cdf μ with hF
          have hFcont : Continuous F := by
            rw [continuous_iff_continuousAt]
            intro x
            have hmono := F.mono
            rw [hmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
            have h := (F).measure_singleton x
            rw [hF, measure_cdf, measure_singleton] at h
            have hle : Function.leftLim (F) x ≤ F x :=
              hmono.leftLim_le le_rfl
            have : F x - Function.leftLim (F) x ≤ 0 :=
              ENNReal.ofReal_eq_zero.1 h.symm
            linarith
          have hPIT : μ.map F = volume.restrict (Set.Icc (0:ℝ) 1) := by
            have : IsProbabilityMeasure (μ.map F) := Measure.isProbabilityMeasure_map F.mono.measurable.aemeasurable
            have : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
            refine Measure.ext_of_Iic _ _ (fun a => ?_)
            rw [Measure.map_apply F.mono.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
            rcases lt_or_ge a 0 with ha | ha
            · have e1 : F ⁻¹' Set.Iic a = ∅ := by
                ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
                rw [hF]; exact lt_of_lt_of_le ha (cdf_nonneg μ x)
              have e2 : Set.Iic a ∩ Set.Icc 0 1 = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
                intro h1 h2; linarith
              rw [e1, e2]; simp
            rcases le_or_gt 1 a with ha1 | ha1
            · have e1 : F ⁻¹' Set.Iic a = Set.univ := by
                ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
                rw [hF]; exact le_trans (cdf_le_one μ x) ha1
              have e2 : Set.Iic a ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
                constructor
                · exact fun h => h.2
                · intro h; exact ⟨by linarith [h.2], h⟩
              rw [e1, e2]; simp
            · have e2 : Set.Iic a ∩ Set.Icc 0 1 = Set.Icc 0 a := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
                constructor
                · intro h; exact ⟨h.2.1, h.1⟩
                · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
              rw [e2, Real.volume_Icc, sub_zero]
              set S := F ⁻¹' Set.Iic a with hS
              have hSc : IsClosed S := isClosed_Iic.preimage hFcont
              obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := μ)).eventually (lt_mem_nhds ha1)).exists
              have hbdd : BddAbove S := by
                refine ⟨b, fun x hx => ?_⟩
                by_contra hxb
                have := (cdf μ).mono (le_of_lt (not_le.1 hxb))
                have hx' : F x ≤ a := hx
                rw [hF] at hx'
                linarith
              by_cases hne : S.Nonempty
              · set c := sSup S with hc
                have hcS : c ∈ S := hSc.csSup_mem hne hbdd
                have eS : S = Set.Iic c := by
                  ext x; constructor
                  · intro hx; exact le_csSup hbdd hx
                  · intro hx
                    have : F x ≤ F c := F.mono hx
                    exact le_trans this hcS
                have hFc : F c = a := by
                  have h1 : F c ≤ a := hcS
                  by_contra hne'
                  have hlt : F c < a := lt_of_le_of_ne h1 hne'
                  have hev : ∀ᶠ y in nhds c, F y < a := (hFcont.continuousAt).eventually (gt_mem_nhds hlt)
                  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
                  have hy : c + ε / 2 ∈ S := by
                    have := hball (y := c + ε / 2) (by
                      rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
                    exact le_of_lt this
                  have := le_csSup hbdd hy
                  linarith
                rw [eS, ← ofReal_cdf, ← hF, hFc]
              · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
                have ha0 : a = 0 := by
                  by_contra ha0
                  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                  obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot (μ := μ)).eventually (gt_mem_nhds hapos)).exists
                  have : x ∈ S := by
                    show F x ≤ a
                    rw [hF]; exact le_of_lt hx
                  rw [hS0] at this; exact this
                rw [hS0, ha0]; simp
          have hbeta : ∀ m j : ℕ, j ≤ m → uniformOrderStatLaw (m+1) (j+1) =
              betaMeasure ((j+1:ℕ):ℝ) (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) := by
            classical
            intro m j hjm
            have hα : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
            have hβ : (0:ℝ) < (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) := by
              have : ((j+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (by omega : j + 1 ≤ m + 1)
              linarith
            have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
            have : IsProbabilityMeasure (uniformOrderStatLaw (m+1) (j+1)) :=
              Measure.isProbabilityMeasure_map (hmeasOS (m+1) (j+1) (by omega) (by omega)).aemeasurable
            have := isProbabilityMeasureBeta hα hβ
            -- the polynomial
            set f : Polynomial ℝ := ∑ i ∈ Finset.range (m - j + 1), bernsteinPolynomial ℝ (m+1) (j + i + 1) with hf
            have hfd : Polynomial.derivative f = ((m + 1 : ℕ) : Polynomial ℝ) * bernsteinPolynomial ℝ m j := by
              rw [hf, Polynomial.derivative_sum]
              simp_rw [bernsteinPolynomial.derivative_succ, Nat.add_sub_cancel]
              rw [← Finset.mul_sum]
              have := Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ m (j + i)) (m - j + 1)
              simp only [add_zero] at this
              rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : m < j + (m - j + 1)), sub_zero] at this
              rw [← this]
              rfl
            have hf0 : f.eval 0 = 0 := by
              simp [hf, Polynomial.eval_finsetSum, bernsteinPolynomial.eval_at_0]
            have hfp : ∀ p : ℝ, f.eval p = ∑ k ∈ Finset.Ico (j+1) (m+2), ((m+1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) := by
              intro p
              rw [hf, Polynomial.eval_finsetSum, Finset.sum_Ico_eq_sum_range,
                show m + 2 - (j + 1) = m - j + 1 by omega]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [show j + 1 + i = j + i + 1 by ring]
              simp [bernsteinPolynomial]
            have hq : ∀ x : ℝ, 0 < x → x < 1 → (1 / beta ((j+1:ℕ):ℝ) (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1)) *
                x ^ (((j+1:ℕ):ℝ) - 1) * (1 - x) ^ ((((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) - 1) =
                (Polynomial.derivative f).eval x := by
              intro x hx0 hx1
              have hB : beta ((j+1:ℕ):ℝ) (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) =
                  ((j.factorial : ℝ) * (m-j).factorial) / (m+1).factorial := by
                unfold beta
                rw [show ((j+1:ℕ):ℝ) = (j:ℝ)+1 by push_cast; ring,
                  show (((m+1:ℕ):ℝ) - ((j:ℝ) + 1) + 1) = ((m-j:ℕ):ℝ) + 1 by rw [Nat.cast_sub hjm]; push_cast; ring]
                rw [show (j:ℝ) + 1 + (((m-j:ℕ):ℝ) + 1) = ((m+1 : ℕ):ℝ) + 1 by rw [Nat.cast_sub hjm]; push_cast; ring]
                rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
              have hch : ((m.choose j : ℕ) : ℝ) * j.factorial * (m-j).factorial = m.factorial := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
              rw [show ((j+1:ℕ):ℝ) - 1 = ((j:ℕ):ℝ) by push_cast; ring,
                show (((m+1:ℕ):ℝ) - ((j+1:ℕ):ℝ) + 1) - 1 = ((m-j:ℕ):ℝ) by rw [Nat.cast_sub hjm]; push_cast; ring,
                Real.rpow_natCast, Real.rpow_natCast, hB, hfd]
              simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
              rw [Nat.factorial_succ]
              push_cast
              rw [← hch]
              have : (j.factorial : ℝ) ≠ 0 := by positivity
              have : ((m-j).factorial : ℝ) ≠ 0 := by positivity
              field_simp
            refine Measure.ext_of_Iic _ _ (fun a => ?_)
            set p := max (min a 1) 0 with hp
            have hp0 : 0 ≤ p := le_max_right _ _
            have hp1 : p ≤ 1 := max_le (min_le_right _ _) zero_le_one
            have hL : uniformOrderStatLaw (m+1) (j+1) (Set.Iic a) = ENNReal.ofReal
                (∑ k ∈ Finset.Ico (j+1) (m+2), ((m+1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k)) := by
              have hIic : volume.restrict (Set.Icc (0:ℝ) 1) (Set.Iic a) = ENNReal.ofReal p := by
                rw [Measure.restrict_apply measurableSet_Iic]
                have e : Set.Iic a ∩ Set.Icc 0 1 = Set.Icc 0 (min a 1) := by
                  ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
                rw [e, Real.volume_Icc, sub_zero, hp]
                rcases le_total (min a 1) 0 with h | h
                · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
                · rw [max_eq_left h]
              have hIoi : volume.restrict (Set.Icc (0:ℝ) 1) (Set.Ioi a) = ENNReal.ofReal (1 - p) := by
                rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hIic, ENNReal.ofReal_sub _ hp0,
                  ENNReal.ofReal_one]
              unfold uniformOrderStatLaw
              rw [Measure.map_apply (hmeasOS (m+1) (j+1) (by omega) (by omega)) measurableSet_Iic]
              rw [show (fun u : Fin (m+1) → ℝ => orderStat u (j+1)) ⁻¹' Set.Iic a = {y | orderStat y (j+1) ≤ a}
                from rfl, hkey (m+1) (j+1) (by omega) (by omega) a]
              rw [measure_biUnion_finset]
              rotate_left
              · intro S _ T _ hST
                rw [Function.onFun, Set.disjoint_left]
                intro y hyS hyT
                apply hST
                ext i
                have h1 := hyS i (Set.mem_univ _)
                have h2 := hyT i (Set.mem_univ _)
                constructor
                · intro hiS; by_contra hiT
                  simp only [hiS, hiT, if_true, if_false, Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
                · intro hiT; by_contra hiS
                  simp only [hiS, hiT, if_true, if_false, Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
              · intro S _
                exact MeasurableSet.univ_pi (fun i => by
                  split_ifs
                  · exact measurableSet_Iic
                  · exact measurableSet_Ioi)
              have hprod : ∀ S : Finset (Fin (m+1)), (Measure.pi fun _ : Fin (m+1) => volume.restrict (Set.Icc (0:ℝ) 1))
                  (Set.pi Set.univ (fun i => if i ∈ S then Set.Iic a else Set.Ioi a)) =
                  ENNReal.ofReal (p ^ S.card * (1-p)^(m+1-S.card)) := by
                intro S
                rw [Measure.pi_pi]
                rw [show (∏ i, volume.restrict (Set.Icc (0:ℝ) 1) (if i ∈ S then Set.Iic a else Set.Ioi a)) =
                    ∏ i, ENNReal.ofReal (if i ∈ S then p else 1 - p) from
                    Finset.prod_congr rfl (fun i _ => by split_ifs <;> simp [hIic, hIoi])]
                rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> linarith)]
                congr 1
                rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
                  show Finset.univ.filter (fun x => x ∈ S) = S by ext; simp,
                  show Finset.univ.filter (fun x => x ∉ S) = Sᶜ by ext; simp, Finset.card_compl, Fintype.card_fin]
              rw [Finset.sum_congr rfl (fun S _ => hprod S)]
              rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => by
                have : 0 ≤ 1 - p := by linarith
                positivity)]
              congr 1
              rw [Finset.sum_filter, ← Finset.powerset_univ,
                Finset.sum_powerset_apply_card (f := fun k => if j+1 ≤ k then p^k*(1-p)^(m+1-k) else 0)]
              rw [Finset.card_univ, Fintype.card_fin, Finset.range_eq_Ico,
                ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j+1)) (by omega : j+1 ≤ m+1+1)]
              rw [Finset.sum_eq_zero (fun k hk => by
                have := (Finset.mem_Ico.mp hk).2
                simp [show ¬ (j + 1 ≤ k) by omega]), zero_add]
              refine Finset.sum_congr rfl (fun k hk => ?_)
              have := (Finset.mem_Ico.mp hk).1
              simp only [this, if_true, nsmul_eq_mul]
              ring
            have hR : betaMeasure ((j+1:ℕ):ℝ) (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) (Set.Iic a) =
                ENNReal.ofReal (f.eval p - f.eval 0) := by
              rw [betaMeasure, withDensity_apply _ measurableSet_Iic]
              have e1 : ∫⁻ x in Set.Iic a, betaPDF ((j+1:ℕ):ℝ) (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) x =
                  ∫⁻ x in Set.Ioc 0 p, betaPDF ((j+1:ℕ):ℝ) (((m+1:ℕ):ℝ) - ((j+1 : ℕ):ℝ) + 1) x := by
                rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
                congr 1; funext x
                by_cases hx0 : x ≤ 0
                · simp [Set.indicator, betaPDF_eq_zero_of_nonpos hx0]
                by_cases hx1 : 1 ≤ x
                · simp [Set.indicator, betaPDF_eq_zero_of_one_le hx1]
                push Not at hx0 hx1
                have : x ≤ a ↔ x ≤ p := by
                  constructor
                  · intro h; exact le_max_of_le_left (le_min h hx1.le)
                  · intro h; rcases le_max_iff.mp h with h | h
                    · exact le_trans h (min_le_left _ _)
                    · linarith
                simp only [Set.indicator, Set.mem_Iic, Set.mem_Ioc, this, hx0, true_and]
              rw [e1, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
              rw [setLIntegral_congr_fun measurableSet_Ioo (fun x hx => by
                rw [betaPDF_of_pos_lt_one hx.1 (lt_of_lt_of_le hx.2 hp1), hq x hx.1 (lt_of_lt_of_le hx.2 hp1)])]
              rw [setLIntegral_congr Ioo_ae_eq_Ioc]
              rw [← ofReal_integral_eq_lintegral_ofReal]
              · rw [← intervalIntegral.integral_of_le hp0,
                  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f.hasDerivAt x)
                    (f.derivative.continuous.intervalIntegrable _ _)]
              · exact (f.derivative.continuous.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                have h1 : 0 ≤ 1 - x := by linarith [hx.2]
                have h0 : 0 ≤ x := hx.1.le
                rw [hfd]
                simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Pi.zero_apply]
                positivity
            rw [hL, hR, hf0, sub_zero, hfp]
          obtain ⟨hr1, hrn⟩ := hvalid
          have h2 : ∀ d₂ : Fin n₂ → E, (P (uncertaintySet t ϵ δ (d₁, d₂))).toReal =
                cdf (P.map (t d₁)) (orderStat (fun i => t d₁ (d₂ i)) (iStar n₂ ϵ δ)) := by
            intro d₂
            rw [cdf_eq_real, measureReal_def, Measure.map_apply ht measurableSet_Iic]
            rfl
          have hinner : Measurable (fun (d₂ : Fin n₂ → E) (i : Fin n₂) => t d₁ (d₂ i)) :=
            measurable_pi_lambda _ (fun i => ht.comp (measurable_pi_apply i))
          have h1 : Measurable (fun d₂ : Fin n₂ → E => (P (uncertaintySet t ϵ δ (d₁, d₂))).toReal) := by
            rw [funext h2]
            exact F.mono.measurable.comp ((hmeasOS n₂ _ hr1 hrn).comp hinner)
          have hGmeas : Measurable (fun x => F (t d₁ x)) := F.mono.measurable.comp ht
          have hlawG : (Measure.pi fun _ : Fin n₂ => P).map (fun d₂ i => F (t d₁ (d₂ i))) =
              Measure.pi fun _ : Fin n₂ => volume.restrict (Set.Icc (0:ℝ) 1) := by
            have e : P.map (fun x => F (t d₁ x)) = volume.restrict (Set.Icc (0:ℝ) 1) := by
              rw [← hPIT, hμ, Measure.map_map F.mono.measurable ht]
              rfl
            have : IsProbabilityMeasure (P.map (fun x => F (t d₁ x))) :=
              Measure.isProbabilityMeasure_map hGmeas.aemeasurable
            rw [Measure.pi_map_pi (fun _ => hGmeas.aemeasurable), e]
          refine ⟨h1, h2, ?_, ?_⟩
          · have e : (fun d₂ : Fin n₂ → E => (P (uncertaintySet t ϵ δ (d₁, d₂))).toReal) =
                (fun u : Fin n₂ → ℝ => orderStat u (iStar n₂ ϵ δ)) ∘ (fun d₂ i => F (t d₁ (d₂ i))) := by
              funext d₂
              rw [h2, Function.comp_apply, hcomm n₂ _ _ F F.mono hr1 hrn]
            rw [e, ← Measure.map_map (hmeasOS n₂ _ hr1 hrn)
              (show Measurable (fun (d₂ : Fin n₂ → E) i => F (t d₁ (d₂ i))) from
                measurable_pi_lambda _ (fun i => hGmeas.comp (measurable_pi_apply i))), hlawG]
            rfl
          · have := hbeta (n₂ - 1) (iStar n₂ ϵ δ - 1) (by omega)
            rw [show n₂ - 1 + 1 = n₂ by omega, show iStar n₂ ϵ δ - 1 + 1 = iStar n₂ ϵ δ by omega] at this
            exact this
