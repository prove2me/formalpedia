-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:15:50.969476+00:00
-- url     : https://prove2.me/submissions/5cf9be9e-166f-4242-a052-fc2c8d86c332

import Mathlib
import Definitions.hex_1e.hex_3e.Def_MPBSelect_feasibleSet
import Definitions.hex_ec.hex_74.Def_MPBSelect_Supplement_ExactRates

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem 1 (exact false-selection large-deviations rates).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2, Theorem 1,
p.13, equation (14).

For every feasible fixed allocation and deterministic rule whose counts have those limiting
ratios, under independent Gaussian outputs: (i) the inner false-selection event has rate
`G̃_i(θ_b)`; (ii) each outer comparison event has the minimum summed mapping rate; and (iii)
the set-valued false-selection event has the minimum outer comparison rate.

**Formalization Note** The estimated mapping uses the posterior means (5) under an arbitrary
normal prior `pr` (zero precision is the noninformative prior, where they are sample means), as
in (7). Part (i) is stated for every pair `(i,θ_b)`, as printed; at `i = i^b` both sides are `0`.
`EReal` records the correct `+∞` value if an event has probability zero.
Mappings are functions `Fin B → Fin k`, equivalent to the paper's one-hot matrices. -/
theorem solution {k B : ℕ} (P : MPBSelect.Problem k B)
    (α : Fin k → Fin B → ℝ) (hα : α ∈ MPBSelect.feasibleSet k B)
    (N : ℕ → Fin k → Fin B → ℕ)
    (hNtotal : ∀ n, ∑ i, ∑ b, N n i b = n)
    (hNratio : ∀ i b, Tendsto (fun n : ℕ => (N n i b : ℝ) / (n : ℝ)) atTop (𝓝 (α i b)))
    (hNinf : ∀ i b, Tendsto (fun n => N n i b) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin k → Fin B → ℕ → Ω → ℝ) (hY : IsGaussianSamples P μ Y)
    (pr : GaussianPrior k B) :
    (∀ i b,
      eventLiminfRate μ (fun n => innerSelectionEvent P pr N Y i b n) =
        (exactInnerRate P α i b : EReal)) ∧
    (∀ j, j ≠ P.istar →
      eventLiminfRate μ (fun n => outerComparisonEvent P pr N Y j n) =
        (exactOuterRate P α j : EReal)) ∧
    eventLiminfRate μ (fun n => falseSelectionEvent P pr N Y n) =
      (exactFSRate P α : EReal) := by
        classical
        have conv_rate : ∀ (q : ℕ → ENNReal) (R C : ℝ), 0 < C →
            (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
              ENNReal.ofReal (Real.exp (-(n : ℝ) * (R + ε))) ≤ q n ∧
              q n ≤ ENNReal.ofReal (C * Real.exp (-(n : ℝ) * (R - ε)))) →
            liminf (fun n : ℕ => negLogProb (q n) / (n : EReal)) atTop = (R : EReal) := by
          intro q R C hC h
          have hpos : ∀ᶠ n : ℕ in atTop, q n ≠ 0 ∧ q n ≠ ⊤ := by
            filter_upwards [h 1 one_pos] with n hn
            refine ⟨?_, ?_⟩
            · exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hn.1)
            · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn.2
          set a : ℕ → ℝ := fun n => -Real.log (q n).toReal / n with ha
          have heq : ∀ᶠ n : ℕ in atTop,
              ((a n : ℝ) : EReal) = negLogProb (q n) / (n : EReal) := by
            filter_upwards [hpos] with n hn
            rw [ha]
            simp only
            rw [EReal.coe_div, negLogProb, ENNReal.log_pos_real hn.1 hn.2]
            rfl
          have hlogC : Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hbound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
              R - ε - Real.log C / n ≤ a n ∧ a n ≤ R + ε := by
            intro ε hε
            filter_upwards [h ε hε, hpos, eventually_ge_atTop 1] with n hn hn' hn1
            have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
            have hqpos : 0 < (q n).toReal := ENNReal.toReal_pos hn'.1 hn'.2
            have h1 : Real.exp (-(n : ℝ) * (R + ε)) ≤ (q n).toReal := by
              have := ENNReal.toReal_mono hn'.2 hn.1
              rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
            have h2 : (q n).toReal ≤ C * Real.exp (-(n : ℝ) * (R - ε)) := by
              have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.2
              rwa [ENNReal.toReal_ofReal (by positivity)] at this
            have l1 : -(n : ℝ) * (R + ε) ≤ Real.log (q n).toReal := by
              rw [← Real.log_exp (-(n : ℝ) * (R + ε))]
              exact Real.log_le_log (Real.exp_pos _) h1
            have l2 : Real.log (q n).toReal ≤ Real.log C + -(n : ℝ) * (R - ε) := by
              rw [← Real.log_exp (-(n : ℝ) * (R - ε)), ← Real.log_mul hC.ne' (Real.exp_pos _).ne']
              exact Real.log_le_log hqpos h2
            rw [ha]
            simp only
            constructor
            · rw [le_div_iff₀ hnr, sub_mul, sub_mul, div_mul_cancel₀ _ hnr.ne']
              nlinarith
            · rw [div_le_iff₀ hnr]
              nlinarith
          have hlim : Tendsto a atTop (𝓝 R) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [hbound (ε / 2) (by linarith),
              Metric.tendsto_nhds.1 hlogC (ε / 2) (by linarith)] with n hn hn'
            rw [Real.dist_0_eq_abs, abs_lt] at hn'
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hn.1, hn.2, hn'.1, hn'.2]
          have hT : Tendsto (fun n : ℕ => negLogProb (q n) / (n : EReal)) atTop (𝓝 (R : EReal)) :=
            ((continuous_coe_real_ereal.tendsto R).comp hlim).congr' heq
          exact hT.liminf_eq
        have A_inner : ∀ (i : Fin k) (b : Fin B),
            ∃ x : ℝ, x ∈ Set.Icc (P.y (P.ib b) b) (P.y i b) ∧
            (∑ l, (if l = i then -(α l b / P.lam l b ^ 2 * max (P.y l b - x) 0)
              else α l b / P.lam l b ^ 2 * max (x - P.y l b) 0)) = 0 ∧
            exactInnerRate P α i b = ∑ l, α l b / (2 * P.lam l b ^ 2) *
              (if l = i then max (P.y l b - x) 0 else max (x - P.y l b) 0) ^ 2 := by
          intro i b
          have hα : ∀ i b, 0 ≤ α i b := hα.2
          classical
          have hlam : ∀ l, P.lam l b ^ 2 ≠ 0 := fun l => pow_ne_zero _ (P.lam_pos l b).ne'
          have hlow : ∀ l, P.y (P.ib b) b ≤ P.y l b := by
            intro l
            by_cases h : l = P.ib b
            · rw [h]
            · exact (P.ib_spec b l h).le
          have hne : ∀ l, l ≠ i → P.y l b ≠ P.y i b := fun l hl h => hl (P.y_injective b h)
          obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ x, g x = ∑ l, (if l = i then
              -(α l b / P.lam l b ^ 2 * max (P.y l b - x) 0)
              else α l b / P.lam l b ^ 2 * max (x - P.y l b) 0) := ⟨_, fun x => rfl⟩
          obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ z, F z = ∑ l, α l b / (2 * P.lam l b ^ 2) *
              (if l = i then max (P.y l b - z) 0 else max (z - P.y l b) 0) ^ 2 := ⟨_, fun x => rfl⟩
          have hgc : Continuous g := by
            rw [show g = _ from funext hg]
            apply continuous_finsetSum
            intro l _
            split_ifs <;> fun_prop
          have ha : ∀ l, 0 ≤ α l b / P.lam l b ^ 2 := fun l => div_nonneg (hα l b) (sq_nonneg _)
          have hg1 : g (P.y (P.ib b) b) ≤ 0 := by
            rw [hg]
            apply Finset.sum_nonpos
            intro l _
            split_ifs with h
            · have := mul_nonneg (ha l) (le_max_right (P.y l b - P.y (P.ib b) b) 0)
              linarith
            · rw [max_eq_right (by linarith [hlow l])]
              simp
          have hg2 : 0 ≤ g (P.y i b) := by
            rw [hg]
            apply Finset.sum_nonneg
            intro l _
            split_ifs with h
            · subst h; simp
            · exact mul_nonneg (ha l) (le_max_right _ _)
          have hab : P.y (P.ib b) b ≤ P.y i b := hlow i
          obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hab hgc.continuousOn ⟨hg1, hg2⟩
          have hsc : ∀ u w : ℝ, 2 * max w 0 * (u - w) ≤ max u 0 ^ 2 - max w 0 ^ 2 := by
            intro u w
            rcases le_total u 0 with hu | hu <;> rcases le_total w 0 with hw | hw
            · rw [max_eq_right hu, max_eq_right hw]; nlinarith
            · rw [max_eq_right hu, max_eq_left hw]; nlinarith
            · rw [max_eq_left hu, max_eq_right hw]; nlinarith
            · rw [max_eq_left hu, max_eq_left hw]; nlinarith [sq_nonneg (u - w)]
          have hconv : ∀ z, F x ≤ F z := by
            intro z
            have hterm : ∀ l, α l b / (2 * P.lam l b ^ 2) *
                (if l = i then max (P.y l b - x) 0 else max (x - P.y l b) 0) ^ 2 +
                (z - x) * (if l = i then -(α l b / P.lam l b ^ 2 * max (P.y l b - x) 0)
                  else α l b / P.lam l b ^ 2 * max (x - P.y l b) 0) ≤
                α l b / (2 * P.lam l b ^ 2) *
                (if l = i then max (P.y l b - z) 0 else max (z - P.y l b) 0) ^ 2 := by
              intro l
              have hc : α l b / P.lam l b ^ 2 = 2 * (α l b / (2 * P.lam l b ^ 2)) := by
                field_simp [hlam l]
              have hc0 : 0 ≤ α l b / (2 * P.lam l b ^ 2) := div_nonneg (hα l b) (by positivity)
              rw [hc]
              split_ifs with h
              · have := mul_le_mul_of_nonneg_left (hsc (P.y l b - z) (P.y l b - x)) hc0
                nlinarith
              · have := mul_le_mul_of_nonneg_left (hsc (z - P.y l b) (x - P.y l b)) hc0
                nlinarith
            have := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hg x, hgx, mul_zero, add_zero,
              ← hF x, ← hF z] at this
            exact this
          have heq : ∀ z ∈ Set.Icc (P.y (P.ib b) b) (P.y i b), exactInnerIntegrand P α i b z = F z := by
            intro z hz
            rw [hF]
            unfold exactInnerIntegrand
            rw [Finset.sum_filter]
            have key : ∀ l, α l b / (2 * P.lam l b ^ 2) *
                (if l = i then max (P.y l b - z) 0 else max (z - P.y l b) 0) ^ 2 =
                ((if l = P.ib b then α (P.ib b) b / (2 * P.lam (P.ib b) b ^ 2) *
                    (z - P.y (P.ib b) b) ^ 2 else 0) +
                  (if l = i then α i b / (2 * P.lam i b ^ 2) * (z - P.y i b) ^ 2 else 0)) +
                (if (l ≠ P.ib b ∧ P.y l b < P.y i b) then
                  α l b / (2 * P.lam l b ^ 2) * (max (z - P.y l b) 0) ^ 2 else 0) := by
              intro l
              by_cases h1 : l = i <;> by_cases h2 : l = P.ib b
              · subst h1
                have e : P.y (P.ib b) b = P.y l b := by rw [← h2]
                have hz' : z = P.y l b := by linarith [hz.1, hz.2]
                rw [if_pos rfl, if_pos h2, if_pos rfl, if_neg (fun h => h.1 h2), hz', e]
                simp
              · subst h1
                rw [if_pos rfl, if_neg h2, if_pos rfl, if_neg (fun h => lt_irrefl _ h.2),
                  max_eq_left (by linarith [hz.2])]
                ring
              · rw [if_neg h1, if_pos h2, if_neg h1, if_neg (fun h => h.1 h2), h2,
                  max_eq_left (by linarith [hz.1])]
                ring
              · rw [if_neg h1, if_neg h2, if_neg h1, zero_add, zero_add]
                by_cases h3 : P.y l b < P.y i b
                · rw [if_pos ⟨h2, h3⟩]
                · rw [if_neg (fun h => h3 h.2)]
                  have : P.y i b < P.y l b := lt_of_le_of_ne (not_lt.mp h3) (hne l h1).symm
                  rw [max_eq_right (by linarith [hz.2])]
                  simp
            rw [Finset.sum_congr rfl (fun l _ => key l), Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp
          refine ⟨x, hx, by rw [← hg x]; exact hgx, ?_⟩
          rw [← hF x]
          unfold exactInnerRate
          apply IsLeast.csInf_eq
          refine ⟨⟨x, hx, (heq x hx).symm⟩, ?_⟩
          rintro w ⟨z, hz, rfl⟩
          rw [heq z hz]
          exact hconv z
        have core : ∀ M : Fin B → Fin k, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal (Real.exp (-(n : ℝ) * (∑ b, exactInnerRate P α (M b) b + ε))) ≤
              μ {ω | staticMapping P pr N Y n ω = M} ∧
            μ {ω | staticMapping P pr N Y n ω = M} ≤
              ENNReal.ofReal (Real.exp (-(n : ℝ) * (∑ b, exactInnerRate P α (M b) b - ε))) := by
          classical
          have G1 : ∀ (V : Fin k × Fin B → Ω → ℝ), (∀ q, Measurable (V q)) → iIndepFun V μ →
              ∀ (m v : Fin k × Fin B → ℝ), (∀ q, 0 ≤ v q) →
              (∀ q, μ.map (V q) = gaussianReal (m q) (Real.toNNReal (v q))) → ∀ (w : Fin k × Fin B → ℝ),
              μ {ω | 0 ≤ ∑ q, w q * V q ω} ≤
                ENNReal.ofReal (Real.exp (∑ q, (w q * m q + v q * w q ^ 2 / 2))) := by
            intro V hmeas hind m v hv hlaw w
            have hYind : iIndepFun (fun q ω => w q * V q ω) μ :=
              hind.comp (fun q x => w q * x) (fun q => measurable_const.mul measurable_id)
            have hYmeas : ∀ q, Measurable (fun ω => w q * V q ω) :=
              fun q => measurable_const.mul (hmeas q)
            have hmgf : ∀ q, mgf (fun ω => w q * V q ω) μ 1 =
                Real.exp (w q * m q + v q * w q ^ 2 / 2) := by
              intro q
              have h1 : mgf (fun ω => w q * V q ω) μ 1 = mgf (V q) μ (w q) := by
                unfold mgf; congr 1; funext ω; ring_nf
              rw [h1, mgf_gaussianReal (hlaw q) (w q), Real.coe_toNNReal _ (hv q)]
              ring_nf
            have hint : ∀ q, Integrable (fun ω => Real.exp (1 * (w q * V q ω))) μ := by
              intro q
              have := (mgf_pos_iff (μ := μ) (X := fun ω => w q * V q ω) (t := 1)).1
                (by rw [hmgf q]; exact Real.exp_pos _)
              exact this
            have hsumint := hYind.integrable_exp_mul_sum hYmeas (s := Finset.univ) (t := 1)
              (fun q _ => hint q)
            have hmain := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ q, fun ω => w q * V q ω) (t := 1)
              0 zero_le_one hsumint
            rw [hYind.mgf_sum hYmeas, Finset.prod_congr rfl (fun q _ => hmgf q), ← Real.exp_sum] at hmain
            have hset : {ω | 0 ≤ ∑ q, w q * V q ω} = {ω | 0 ≤ (∑ q, fun ω => w q * V q ω) ω} := by
              ext ω; simp [Finset.sum_apply]
            rw [hset, ← ofReal_measureReal]
            apply ENNReal.ofReal_le_ofReal
            simpa using hmain
          have G2 : ∀ (X : Ω → ℝ), Measurable X → ∀ (m v : ℝ), 0 < v →
              μ.map X = gaussianReal m (Real.toNNReal v) → ∀ (a : ℝ),
              ENNReal.ofReal (Real.exp (-(|a - m| + Real.sqrt v) ^ 2 / (2 * v) - 1)) ≤
                μ (X ⁻¹' Set.Ioo a (a + Real.sqrt v)) := by
            intro X hX m v hv hlaw a
            have hσ : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
            have hv' : Real.toNNReal v ≠ 0 := by
              intro h; rw [Real.toNNReal_eq_zero] at h; linarith
            have hvc : ((Real.toNNReal v : NNReal) : ℝ) = v := Real.coe_toNNReal _ hv.le
            rw [← Measure.map_apply hX measurableSet_Ioo, hlaw, gaussianReal_apply _ hv']
            set c : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(|a - m| + Real.sqrt v) ^ 2 / (2 * v))
              with hc
            have hpt : ∀ x ∈ Set.Ioo a (a + Real.sqrt v),
                ENNReal.ofReal c ≤ gaussianPDF m (Real.toNNReal v) x := by
              intro x hx
              rw [gaussianPDF_def, gaussianPDFReal_def]
              simp only [hvc]
              apply ENNReal.ofReal_le_ofReal
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
              apply Real.exp_le_exp.2
              apply div_le_div_of_nonneg_right _ (by linarith)
              apply neg_le_neg
              have h1 : |x - m| ≤ |a - m| + Real.sqrt v := by
                have : |x - a| ≤ Real.sqrt v := by
                  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
                calc |x - m| = |(x - a) + (a - m)| := by ring_nf
                  _ ≤ |x - a| + |a - m| := abs_add_le _ _
                  _ ≤ _ := by linarith
              have h2 : (x - m) ^ 2 = |x - m| ^ 2 := (sq_abs _).symm
              rw [h2]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hlow : ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt v) ≤
                ∫⁻ x in Set.Ioo a (a + Real.sqrt v), gaussianPDF m (Real.toNNReal v) x := by
              calc ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt v)
                  = ∫⁻ _ in Set.Ioo a (a + Real.sqrt v), ENNReal.ofReal c := by
                    rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
                _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hpt
            refine le_trans ?_ hlow
            rw [← ENNReal.ofReal_mul (by rw [hc]; positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hs : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
              Real.sqrt_mul (by positivity) v
            have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
            have hkey : Real.sqrt (2 * Real.pi) ≤ Real.exp 1 := by
              have he := Real.exp_one_gt_d9
              have hp := Real.pi_lt_d2
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith
            rw [hc, hs, sub_eq_add_neg, Real.exp_add]
            set A := Real.exp (-(|a - m| + Real.sqrt v) ^ 2 / (2 * v))
            have hA : 0 < A := Real.exp_pos _
            have he1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
            rw [he1]
            have : (Real.sqrt (2 * Real.pi) * Real.sqrt v)⁻¹ * A * Real.sqrt v
                = A * (Real.sqrt (2 * Real.pi))⁻¹ := by
              field_simp
            rw [this]
            apply mul_le_mul_of_nonneg_left _ hA.le
            exact inv_anti₀ hpi2 hkey
          obtain ⟨V, hV⟩ : ∃ V : ℕ → Fin k × Fin B → Ω → ℝ,
              ∀ n q ω, V n q ω = staticMean P.lam pr N Y n q.1 q.2 ω := ⟨_, fun _ _ _ => rfl⟩
          obtain ⟨m, hm⟩ : ∃ m : ℕ → Fin k × Fin B → ℝ, ∀ n q, m n q = (pr.prec q.1 q.2 * pr.mean q.1 q.2 +
              (N n q.1 q.2 : ℝ) * P.y q.1 q.2 / P.lam q.1 q.2 ^ 2) /
              (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) := ⟨_, fun _ _ => rfl⟩
          obtain ⟨v, hv⟩ : ∃ v : ℕ → Fin k × Fin B → ℝ, ∀ n q, v n q = (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 /
              (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) ^ 2 := ⟨_, fun _ _ => rfl⟩
          have setup : (∀ n q, Measurable (V n q)) ∧
            (∀ n, iIndepFun (V n) μ) ∧
            (∀ n q, μ.map (V n q) = gaussianReal (m n q) (Real.toNNReal (v n q))) ∧
            (∀ n q, 0 ≤ v n q) ∧
            (∀ n q, 1 ≤ N n q.1 q.2 → 0 < v n q) ∧
            (∀ᶠ n in atTop, ∀ q : Fin k × Fin B, 1 ≤ N n q.1 q.2) ∧
            (∀ q, Tendsto (fun n => m n q) atTop (𝓝 (P.y q.1 q.2))) ∧
            (∀ q, Tendsto (fun n : ℕ => 1 / ((n : ℝ) * v n q)) atTop
              (𝓝 (α q.1 q.2 / P.lam q.1 q.2 ^ 2))) ∧
            (∀ q, 0 < α q.1 q.2 → Tendsto (fun n : ℕ => (n : ℝ) * v n q) atTop
              (𝓝 (P.lam q.1 q.2 ^ 2 / α q.1 q.2))) ∧
            (∀ q, Tendsto (fun n : ℕ => 1 / ((n : ℝ) * Real.sqrt (v n q))) atTop (𝓝 0)) := by
            classical
            have B_block : iIndepFun (fun (q : Fin k × Fin B) (ω : Ω) (r : ℕ) => Y q.1 q.2 r ω) μ := by
              have hm : ∀ q : Fin k × Fin B, ∀ r, Measurable (Y q.1 q.2 r) := fun q r => (hY.1 q.1 q.2 r).1
              have h := hY.2
              have h' := h.precomp (Equiv.sigmaEquivProd (Fin k × Fin B) ℕ).injective
              have hq : ∀ q : Fin k × Fin B, iIndepFun (fun r => Y q.1 q.2 r) μ := by
                intro q
                have := h.precomp (g := fun r : ℕ => (q, r)) (fun a b hab => by simpa using hab)
                exact this
              rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun q => by fun_prop)]
              rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun q => by exact hm _ _)] at h'
              have e1 : (fun ω (q : Fin k × Fin B) (r : ℕ) => Y q.1 q.2 r ω) =
                  (MeasurableEquiv.piCurry (fun (_ : Fin k × Fin B) (_ : ℕ) => ℝ)) ∘
                    (fun ω (p : (_ : Fin k × Fin B) × ℕ) => Y p.1.1 p.1.2 p.2 ω) := by
                ext; simp [Sigma.curry]
              rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop)]
              have h'' : μ.map (fun ω (p : (_ : Fin k × Fin B) × ℕ) => Y p.1.1 p.1.2 p.2 ω) =
                  Measure.infinitePi (fun p : (_ : Fin k × Fin B) × ℕ => μ.map (Y p.1.1 p.1.2 p.2)) := by
                simpa [Function.comp_def] using h'
              rw [h'']
              have : ∀ (q : Fin k × Fin B) (r : ℕ), IsProbabilityMeasure (μ.map (Y q.1 q.2 r)) :=
                fun q r => Measure.isProbabilityMeasure_map (hm q r).aemeasurable
              rw [Measure.infinitePi_map_piCurry (μ := fun (q : Fin k × Fin B) (r : ℕ) => μ.map (Y q.1 q.2 r))]
              congr 1
              ext1 q
              rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun r => hm q r)).1 (hq q)]
            have B_sumlaw : ∀ (i : Fin k) (b : Fin B) (m : ℕ),
                μ.map (fun ω => ∑ r ∈ Finset.range m, Y i b r ω) =
                  gaussianReal (m * P.y i b) (Real.toNNReal (m * P.lam i b ^ 2)) := by
              intro i b m
              have hq : iIndepFun (fun r => Y i b r) μ := by
                have := hY.2.precomp (g := fun r : ℕ => ((i, b), r)) (fun a b hab => by simpa using hab)
                exact this
              induction m with
              | zero =>
                simp [gaussianReal_zero_var, Measure.map_const]
              | succ m ih =>
                have hsum : (fun ω => ∑ r ∈ Finset.range (m+1), Y i b r ω) =
                    (fun ω => ∑ r ∈ Finset.range m, Y i b r ω) + Y i b m := by
                  ext ω; simp [Finset.sum_range_succ]
                rw [hsum]
                have hind : IndepFun (fun ω => ∑ r ∈ Finset.range m, Y i b r ω) (Y i b m) μ := by
                  have := hq.indepFun_finsetSum_of_notMem (fun r => (hY.1 i b r).1) (s := Finset.range m)
                    (i := m) (by simp)
                  convert this using 1
                  ext ω; simp [Finset.sum_apply]
                rw [gaussianReal_add_gaussianReal_of_indepFun hind ih (hY.1 i b m).2]
                congr 1
                · push_cast; ring
                · ext
                  change ((Real.toNNReal ((m:ℝ) * P.lam i b ^ 2) : NNReal) : ℝ) + P.lam i b ^ 2 = _
                  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
                  push_cast; ring
            have hL : ∀ i b, 0 < P.lam i b ^ 2 := fun i b => by have := P.lam_pos i b; positivity
            have hp : ∀ i b, 0 ≤ pr.prec i b := pr.prec_nonneg
            have hNreal : ∀ i b, Tendsto (fun n => (N n i b : ℝ)) atTop atTop :=
              fun i b => tendsto_natCast_atTop_atTop.comp (hNinf i b)
            have hev1 : ∀ i b, ∀ᶠ n in atTop, 1 ≤ N n i b := fun i b => tendsto_atTop.1 (hNinf i b) 1
            have hNle : ∀ n i b, N n i b ≤ n := by
              intro n i b
              calc N n i b ≤ ∑ b', N n i b' :=
                    Finset.single_le_sum (f := fun b' => N n i b') (fun _ _ => Nat.zero_le _)
                      (Finset.mem_univ b)
                _ ≤ ∑ i', ∑ b', N n i' b' :=
                    Finset.single_le_sum (f := fun i' => ∑ b', N n i' b') (fun _ _ => Nat.zero_le _)
                      (Finset.mem_univ i)
                _ = n := hNtotal n
            have hVeq : ∀ n q, V n q = (fun s => pr.prec q.1 q.2 * pr.mean q.1 q.2 /
                (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) +
                (1 / P.lam q.1 q.2 ^ 2) / (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) * s) ∘
                (fun ω => ∑ r ∈ Finset.range (N n q.1 q.2), Y q.1 q.2 r ω) := by
              intro n q
              funext ω
              simp only [hV, staticMean, Function.comp]
              ring
            have hVeq2 : ∀ n q, V n q = (fun z : ℕ → ℝ => (pr.prec q.1 q.2 * pr.mean q.1 q.2 +
                (∑ r ∈ Finset.range (N n q.1 q.2), z r) / P.lam q.1 q.2 ^ 2) /
                (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2)) ∘
                (fun ω r => Y q.1 q.2 r ω) := by
              intro n q
              funext ω
              simp only [hV, staticMean, Function.comp]
            have hvnn : ∀ n q, 0 ≤ v n q := fun n q => by
              rw [hv]; have := hL q.1 q.2; positivity
            have hvpos : ∀ n q, 1 ≤ N n q.1 q.2 → 0 < v n q := by
              intro n q h1
              rw [hv]
              have hL' := hL q.1 q.2
              have h0 : (0:ℝ) < N n q.1 q.2 := by exact_mod_cast h1
              have h2 : 0 < (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 := div_pos h0 hL'
              have hD : 0 < pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 := by
                have := hp q.1 q.2; linarith
              positivity
            have hinv : ∀ q, Tendsto (fun n : ℕ => 1 / ((n : ℝ) * v n q)) atTop
                (𝓝 (α q.1 q.2 / P.lam q.1 q.2 ^ 2)) := by
              intro q
              have hL' := hL q.1 q.2
              have h1 : Tendsto (fun n : ℕ => (N n q.1 q.2 : ℝ) / n * P.lam q.1 q.2 ^ 2 *
                  (pr.prec q.1 q.2 / N n q.1 q.2 + 1 / P.lam q.1 q.2 ^ 2) ^ 2) atTop
                  (𝓝 (α q.1 q.2 * P.lam q.1 q.2 ^ 2 * (0 + 1 / P.lam q.1 q.2 ^ 2) ^ 2)) := by
                refine ((hNratio q.1 q.2).mul_const _).mul (Tendsto.pow (Tendsto.add_const _ ?_) 2)
                exact tendsto_const_nhds.div_atTop (hNreal q.1 q.2)
              have e : α q.1 q.2 * P.lam q.1 q.2 ^ 2 * (0 + 1 / P.lam q.1 q.2 ^ 2) ^ 2 =
                  α q.1 q.2 / P.lam q.1 q.2 ^ 2 := by
                have hl0 : P.lam q.1 q.2 ≠ 0 := (P.lam_pos _ _).ne'
                field_simp
                ring
              rw [e] at h1
              refine h1.congr' ?_
              filter_upwards [hev1 q.1 q.2] with n hn
              have h0 : (0:ℝ) < N n q.1 q.2 := by exact_mod_cast hn
              have hn0 : (0:ℝ) < n := by
                have := hNle n q.1 q.2; exact_mod_cast (lt_of_lt_of_le hn this)
              have h2 : 0 < (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 := div_pos h0 hL'
              have hD : 0 < pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 := by
                have := hp q.1 q.2; linarith
              rw [hv]
              field_simp
            refine ⟨?_, ?_, ?_, hvnn, hvpos, ?_, ?_, hinv, ?_, ?_⟩
            · intro n q
              rw [hVeq]
              exact (by fun_prop : Measurable (fun s : ℝ => _ + _ * s)).comp
                (Finset.measurable_sum _ fun r _ => (hY.1 q.1 q.2 r).1)
            · intro n
              have := B_block.comp (fun q (z : ℕ → ℝ) => (pr.prec q.1 q.2 * pr.mean q.1 q.2 +
                (∑ r ∈ Finset.range (N n q.1 q.2), z r) / P.lam q.1 q.2 ^ 2) /
                (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2)) (fun q => by fun_prop)
              convert this using 1
              funext q
              exact hVeq2 n q
            · intro n q
              rw [hVeq, ← Measure.map_map (by fun_prop)
                (Finset.measurable_sum _ fun r _ => (hY.1 q.1 q.2 r).1), B_sumlaw]
              have hl0 : P.lam q.1 q.2 ≠ 0 := (P.lam_pos _ _).ne'
              have e : (fun s : ℝ => pr.prec q.1 q.2 * pr.mean q.1 q.2 /
                (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) +
                (1 / P.lam q.1 q.2 ^ 2) / (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) * s) =
                (fun s => s + pr.prec q.1 q.2 * pr.mean q.1 q.2 /
                (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2)) ∘
                (fun s => (1 / P.lam q.1 q.2 ^ 2) /
                  (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2) * s) := by
                funext s; simp only [Function.comp]; ring
              rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
                gaussianReal_map_add_const]
              congr 1
              · rw [hm]; ring
              · ext
                change ((1 / P.lam q.1 q.2 ^ 2) /
                  (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2)) ^ 2 *
                  ((Real.toNNReal ((N n q.1 q.2 : ℝ) * P.lam q.1 q.2 ^ 2) : NNReal) : ℝ) = _
                rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (hvnn n q), hv]
                field_simp
            · exact Filter.eventually_all.2 fun q => hev1 q.1 q.2
            · intro q
              have hL' := hL q.1 q.2
              have hD : Tendsto (fun n => pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2)
                  atTop atTop :=
                tendsto_atTop_add_const_left _ _ ((hNreal q.1 q.2).atTop_div_const hL')
              have h1 : Tendsto (fun n => P.y q.1 q.2 + pr.prec q.1 q.2 * (pr.mean q.1 q.2 - P.y q.1 q.2) *
                  (pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2)⁻¹) atTop
                  (𝓝 (P.y q.1 q.2 + pr.prec q.1 q.2 * (pr.mean q.1 q.2 - P.y q.1 q.2) * 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hD))
              rw [mul_zero, add_zero] at h1
              refine h1.congr' ?_
              filter_upwards [hev1 q.1 q.2] with n hn
              have h0 : (0:ℝ) < N n q.1 q.2 := by exact_mod_cast hn
              have h2 : 0 < (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 := div_pos h0 hL'
              have hD : 0 < pr.prec q.1 q.2 + (N n q.1 q.2 : ℝ) / P.lam q.1 q.2 ^ 2 := by
                have := hp q.1 q.2; linarith
              rw [hm]
              field_simp
              ring
            · intro q hα
              have hL' := hL q.1 q.2
              have := (hinv q).inv₀ (div_pos hα hL').ne'
              rw [inv_div] at this
              refine this.congr' (Eventually.of_forall fun n => ?_)
              simp only [one_div, inv_inv]
            · intro q
              have h1 := ((hinv q).mul tendsto_one_div_atTop_nhds_zero_nat).sqrt
              rw [mul_zero, Real.sqrt_zero] at h1
              refine h1.congr' ?_
              filter_upwards [hev1 q.1 q.2] with n hn
              have hn0 : (0:ℝ) < n := by
                have := hNle n q.1 q.2; exact_mod_cast (lt_of_lt_of_le hn this)
              have hvp := hvpos n q hn
              have hs := Real.sqrt_pos.2 hvp
              rw [show 1 / ((n:ℝ) * v n q) * (1 / n) = (1 / (n * Real.sqrt (v n q))) ^ 2 by
                rw [div_pow, mul_pow, Real.sq_sqrt hvp.le]; ring]
              exact Real.sqrt_sq (by positivity)
          obtain ⟨hmeasV, hindV, hlawV, hv0, hvpos, hNev, lim_m, lim_inv, lim_nv, lim_isig⟩ := setup
          classical
          intro M ε hε
          -- argmin characterisation
          have hsM : ∀ n ω b, ∀ l, V n (staticMapping P pr N Y n ω b, b) ω ≤ V n (l, b) ω := by
            intro n ω b l
            simp only [hV, staticMapping, argminFin]
            exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
              (fun i => staticMean P.lam pr N Y n i b ω)
              ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) P.two_le_k⟩, Finset.mem_univ _⟩)).2 l
              (Finset.mem_univ _)
          choose x hxI hx0 hxG using fun b => A_inner (M b) b
          have hαn : ∀ i b, 0 ≤ α i b := hα.2
          obtain ⟨d, hd⟩ : ∃ d : Fin k × Fin B → ℝ, ∀ q, d q = if q.1 = M q.2 then
              max (P.y q.1 q.2 - x q.2) 0 else max (x q.2 - P.y q.1 q.2) 0 := ⟨_, fun _ => rfl⟩
          obtain ⟨τ, hτ⟩ : ∃ τ : Fin k × Fin B → ℝ, ∀ q, τ q = if q.1 = M q.2 then
              -(α q.1 q.2 / P.lam q.1 q.2 ^ 2 * d q) else α q.1 q.2 / P.lam q.1 q.2 ^ 2 * d q :=
            ⟨_, fun _ => rfl⟩
          obtain ⟨c, hc⟩ : ∃ c : Fin k × Fin B → ℝ, ∀ q, c q = α q.1 q.2 / (2 * P.lam q.1 q.2 ^ 2) :=
            ⟨_, fun _ => rfl⟩
          have hτsum : ∀ b, ∑ l, τ (l, b) = 0 := by
            intro b
            rw [← hx0 b]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [hτ, hd]
            split_ifs <;> rfl
          have hR : ∑ b, exactInnerRate P α (M b) b = ∑ q, c q * d q ^ 2 := by
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [hxG b]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [hc, hd]
          set R := ∑ b, exactInnerRate P α (M b) b with hRdef
          have hc0 : ∀ q, 0 ≤ c q := fun q => by
            rw [hc]; exact div_nonneg (hαn _ _) (by positivity)
          have hlam : ∀ q : Fin k × Fin B, 0 < P.lam q.1 q.2 ^ 2 := fun q => by
            have := P.lam_pos q.1 q.2; positivity
          -- τ y identity
          have hτy : ∑ q, τ q * P.y q.1 q.2 = -2 * ∑ q, c q * d q ^ 2 := by
            have h1 : ∀ q, τ q * P.y q.1 q.2 = τ q * x q.2 + (-2) * (c q * d q ^ 2) := by
              intro q
              have hl := hlam q
              rw [hτ, hc, hd]
              rw [show α q.1 q.2 / (2 * P.lam q.1 q.2 ^ 2) = (α q.1 q.2 / P.lam q.1 q.2 ^ 2) / 2 by ring]
              split_ifs with h
              · have : max (P.y q.1 q.2 - x q.2) 0 * (P.y q.1 q.2 - x q.2) =
                    max (P.y q.1 q.2 - x q.2) 0 ^ 2 := by
                  rcases le_total (P.y q.1 q.2 - x q.2) 0 with h' | h'
                  · rw [max_eq_right h']; ring
                  · rw [max_eq_left h']; ring
                linear_combination (-(α q.1 q.2 / P.lam q.1 q.2 ^ 2)) * this
              · have : max (x q.2 - P.y q.1 q.2) 0 * (x q.2 - P.y q.1 q.2) =
                    max (x q.2 - P.y q.1 q.2) 0 ^ 2 := by
                  rcases le_total (x q.2 - P.y q.1 q.2) 0 with h' | h'
                  · rw [max_eq_right h']; ring
                  · rw [max_eq_left h']; ring
                linear_combination (-(α q.1 q.2 / P.lam q.1 q.2 ^ 2)) * this
            rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_add_distrib, ← Finset.mul_sum]
            have h2 : ∑ q, τ q * x q.2 = 0 := by
              rw [Fintype.sum_prod_type_right]
              refine Finset.sum_eq_zero (fun b _ => ?_)
              dsimp only
              rw [← Finset.sum_mul, hτsum b, zero_mul]
            rw [h2, zero_add]
          -- nv τ^2 limit
          have lim_q : ∀ q, Tendsto (fun n : ℕ => ((n : ℝ) * v n q) * τ q ^ 2) atTop
              (𝓝 (2 * (c q * d q ^ 2))) := by
            intro q
            rcases (hαn q.1 q.2).eq_or_lt with h0 | hpos
            · have hτ0 : τ q = 0 := by rw [hτ, ← h0]; simp
              have hc0' : c q = 0 := by rw [hc, ← h0]; simp
              rw [hτ0, hc0']; simp
            · have := (lim_nv q hpos).mul_const (τ q ^ 2)
              convert this using 2
              rw [hτ, hc]
              have hl := hlam q
              split_ifs <;> field_simp <;> ring
          -- upper bound sequence
          have hup : Tendsto (fun n : ℕ => ∑ q, (τ q * m n q + ((n : ℝ) * v n q) * τ q ^ 2 / 2))
              atTop (𝓝 (-R)) := by
            have : Tendsto (fun n : ℕ => ∑ q, (τ q * m n q + ((n : ℝ) * v n q) * τ q ^ 2 / 2))
                atTop (𝓝 (∑ q, (τ q * P.y q.1 q.2 + 2 * (c q * d q ^ 2) / 2))) :=
              tendsto_finset_sum _ (fun q _ => ((lim_m q).const_mul (τ q)).add ((lim_q q).div_const 2))
            convert this using 2
            rw [Finset.sum_add_distrib, hτy, hR]
            have : ∑ q, 2 * (c q * d q ^ 2) / 2 = ∑ q, c q * d q ^ 2 := by
              refine Finset.sum_congr rfl (fun q _ => ?_); ring
            rw [this]; ring
          -- lower bound: D, a
          obtain ⟨D, hD⟩ : ∃ D : ℕ → Fin k × Fin B → ℝ, ∀ n q, D n q = if q.1 = M q.2 then
              max (m n q - x q.2) 0 else max (x q.2 - m n q) 0 := ⟨_, fun _ _ => rfl⟩
          have lim_D : ∀ q, Tendsto (fun n => D n q) atTop (𝓝 (d q)) := by
            intro q
            simp only [hD, hd]
            split_ifs
            · have := (((lim_m q).sub_const (x q.2)).max (tendsto_const_nhds (x := (0:ℝ))))
              convert this using 2
            · exact ((tendsto_const_nhds.sub (lim_m q)).max tendsto_const_nhds)
          have hD0 : ∀ n q, 0 ≤ D n q := fun n q => by rw [hD]; split_ifs <;> exact le_max_right _ _
          have lim_low : Tendsto (fun n : ℕ => ∑ q, (D n q ^ 2 * (1 / ((n : ℝ) * v n q)) / 2 +
              2 * D n q * (1 / ((n : ℝ) * Real.sqrt (v n q))) + 3 * (1 / (n : ℝ)))) atTop (𝓝 R) := by
            have : Tendsto (fun n : ℕ => ∑ q, (D n q ^ 2 * (1 / ((n : ℝ) * v n q)) / 2 +
                2 * D n q * (1 / ((n : ℝ) * Real.sqrt (v n q))) + 3 * (1 / (n : ℝ)))) atTop
                (𝓝 (∑ q, (d q ^ 2 * (α q.1 q.2 / P.lam q.1 q.2 ^ 2) / 2 + 2 * d q * 0 + 3 * 0))) :=
              tendsto_finset_sum _ (fun q _ =>
                (((((lim_D q).pow 2).mul (lim_inv q)).div_const 2).add
                  (((lim_D q).const_mul 2).mul (lim_isig q))).add
                  (tendsto_one_div_atTop_nhds_zero_nat.const_mul 3))
            convert this using 2
            rw [hR]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [hc]; have := hlam q; field_simp; ring
          have hτ0 : ∀ q, q.1 ≠ M q.2 → 0 ≤ τ q := fun q hq => by
            rw [hτ, if_neg hq]
            exact mul_nonneg (div_nonneg (hαn _ _) (hlam q).le)
              (by rw [hd, if_neg hq]; exact le_max_right _ _)
          filter_upwards [hNev, hup.eventually (gt_mem_nhds (show -R < -R + ε by linarith)),
            lim_low.eventually (gt_mem_nhds (show R < R + ε by linarith)), eventually_ge_atTop 1]
            with n hNn hun hln hn1
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
          constructor
          · -- lower bound
            obtain ⟨σ, hσ⟩ : ∃ σ : Fin k × Fin B → ℝ, ∀ q, σ q = Real.sqrt (v n q) := ⟨_, fun _ => rfl⟩
            have hσpos : ∀ q, 0 < σ q := fun q => by rw [hσ]; exact Real.sqrt_pos.2 (hvpos n q (hNn q))
            have hσsq : ∀ q, σ q ^ 2 = v n q := fun q => by rw [hσ]; exact Real.sq_sqrt (hv0 n q)
            obtain ⟨a, ha⟩ : ∃ a : Fin k × Fin B → ℝ, ∀ q, a q = if q.1 = M q.2 then
                min (x q.2) (m n q) - σ q else max (x q.2) (m n q) := ⟨_, fun _ => rfl⟩
            have habs : ∀ q, |a q - m n q| ≤ D n q + σ q := by
              intro q
              have := hσpos q
              rw [abs_le, ha, hD]
              split_ifs
              · constructor
                · rcases le_total (x q.2) (m n q) with h | h
                  · rw [min_eq_left h, max_eq_left (by linarith)]; linarith
                  · rw [min_eq_right h, max_eq_right (by linarith)]; linarith
                · have := min_le_right (x q.2) (m n q); have := le_max_right (m n q - x q.2) 0; linarith
              · constructor
                · have := le_max_right (x q.2) (m n q); have := le_max_right (x q.2 - m n q) 0; linarith
                · rcases le_total (x q.2) (m n q) with h | h
                  · rw [max_eq_right h, max_eq_right (by linarith)]; linarith
                  · rw [max_eq_left h, max_eq_left (by linarith)]; linarith
            have hterm : ∀ q, -(n : ℝ) * (D n q ^ 2 * (1 / ((n : ℝ) * v n q)) / 2 +
                2 * D n q * (1 / ((n : ℝ) * Real.sqrt (v n q))) + 3 * (1 / (n : ℝ))) ≤
                -(|a q - m n q| + Real.sqrt (v n q)) ^ 2 / (2 * v n q) - 1 := by
              intro q
              have h1 := hσpos q
              have h2 := hσsq q
              rw [← hσ q, ← h2]
              have h3 : (|a q - m n q| + σ q) ^ 2 ≤ (D n q + 2 * σ q) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by linarith [habs q]) 2
              have h4 : (|a q - m n q| + σ q) ^ 2 / (2 * σ q ^ 2) ≤ (D n q + 2 * σ q) ^ 2 / (2 * σ q ^ 2) :=
                div_le_div_of_nonneg_right h3 (by positivity)
              have h5 : -(n : ℝ) * (D n q ^ 2 * (1 / ((n : ℝ) * σ q ^ 2)) / 2 +
                  2 * D n q * (1 / ((n : ℝ) * σ q)) + 3 * (1 / (n : ℝ))) =
                  -((D n q + 2 * σ q) ^ 2 / (2 * σ q ^ 2)) - 1 := by
                field_simp; ring
              rw [h5, neg_div]
              linarith
            have hsub : (⋂ q, V n q ⁻¹' Set.Ioo (a q) (a q + Real.sqrt (v n q))) ⊆
                {ω | staticMapping P pr N Y n ω = M} := by
              intro ω hω
              simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo] at hω
              show staticMapping P pr N Y n ω = M
              funext b
              by_contra hne
              have hA := hω (staticMapping P pr N Y n ω b, b)
              have hB := hω (M b, b)
              have hC := hsM n ω b (M b)
              rw [ha] at hA hB
              rw [if_neg hne] at hA
              rw [if_pos rfl, ← hσ] at hB
              have := le_max_left (x b) (m n (staticMapping P pr N Y n ω b, b))
              have := min_le_left (x b) (m n (M b, b))
              linarith [hA.1, hB.2]
            calc ENNReal.ofReal (Real.exp (-(n : ℝ) * (R + ε)))
                ≤ ENNReal.ofReal (Real.exp (∑ q, (-(|a q - m n q| + Real.sqrt (v n q)) ^ 2 /
                    (2 * v n q) - 1))) := by
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.exp_le_exp.2
                  have := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hterm q)
                  rw [← Finset.mul_sum] at this
                  nlinarith
              _ = ∏ q, ENNReal.ofReal (Real.exp (-(|a q - m n q| + Real.sqrt (v n q)) ^ 2 /
                    (2 * v n q) - 1)) := by
                  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun q _ => (Real.exp_pos _).le)]
              _ ≤ ∏ q, μ (V n q ⁻¹' Set.Ioo (a q) (a q + Real.sqrt (v n q))) :=
                  Finset.prod_le_prod' (fun q _ => G2 _ (hmeasV n q) _ _ (hvpos n q (hNn q))
                    (hlawV n q) _)
              _ = μ (⋂ q, V n q ⁻¹' Set.Ioo (a q) (a q + Real.sqrt (v n q))) :=
                  ((hindV n).meas_iInter (fun q => ⟨_, measurableSet_Ioo, rfl⟩)).symm
              _ ≤ _ := measure_mono hsub
          · -- upper bound
            have hsub : {ω | staticMapping P pr N Y n ω = M} ⊆
                {ω | 0 ≤ ∑ q, ((n : ℝ) * τ q) * V n q ω} := by
              intro ω hω
              simp only [Set.mem_setOf_eq] at hω ⊢
              rw [Fintype.sum_prod_type_right]
              refine Finset.sum_nonneg (fun b _ => ?_)
              have e : ∑ l, (n : ℝ) * τ (l, b) * V n (l, b) ω =
                  ∑ l, (n : ℝ) * τ (l, b) * (V n (l, b) ω - V n (M b, b) ω) := by
                have : ∑ l, (n : ℝ) * τ (l, b) * V n (M b, b) ω = 0 := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum, hτsum b]; ring
                rw [← sub_zero (∑ l, (n : ℝ) * τ (l, b) * V n (l, b) ω), ← this, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun l _ => ?_); ring
              rw [e]
              refine Finset.sum_nonneg (fun l _ => ?_)
              by_cases hl : l = M b
              · rw [hl]; simp
              · have h1 := hτ0 (l, b) hl
                have h2 := hsM n ω b l
                rw [hω] at h2
                have : 0 ≤ V n (l, b) ω - V n (M b, b) ω := by linarith
                exact mul_nonneg (mul_nonneg hnpos.le h1) this
            refine le_trans (measure_mono hsub) (le_trans (G1 (V n) (hmeasV n) (hindV n) (m n) (v n)
              (hv0 n) (hlawV n) (fun q => (n : ℝ) * τ q)) ?_)
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.2
            have : ∑ q, ((n : ℝ) * τ q * m n q + v n q * ((n : ℝ) * τ q) ^ 2 / 2) =
                (n : ℝ) * ∑ q, (τ q * m n q + ((n : ℝ) * v n q) * τ q ^ 2 / 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => ?_); ring
            rw [this]
            nlinarith
        have G_nonneg : ∀ i b, 0 ≤ exactInnerRate P α i b := by
          intro i b
          obtain ⟨x, -, -, hx⟩ := A_inner i b
          rw [hx]
          apply Finset.sum_nonneg
          intro l _
          exact mul_nonneg (div_nonneg (hα.2 l b) (by have := P.lam_pos l b; positivity)) (sq_nonneg _)
        have G_ib : ∀ b, exactInnerRate P α (P.ib b) b = 0 := by
          intro b
          obtain ⟨x, hx, -, hG⟩ := A_inner (P.ib b) b
          have hxe : x = P.y (P.ib b) b := le_antisymm hx.2 hx.1
          rw [hG]
          apply Finset.sum_eq_zero
          intro l _
          split_ifs with h
          · subst h; simp [hxe]
          · have := P.ib_spec b l h
            have : max (x - P.y l b) 0 = 0 := max_eq_right (by linarith)
            simp [this]
        have union : ∀ (S : Finset (Fin B → Fin k)) (r : ℝ),
            (∃ M ∈ S, ∑ b, exactInnerRate P α (M b) b = r) →
            (∀ M ∈ S, r ≤ ∑ b, exactInnerRate P α (M b) b) →
            eventLiminfRate μ (fun n => {ω | staticMapping P pr N Y n ω ∈ S}) = (r : EReal) := by
          intro S r ⟨M0, hM0S, hM0r⟩ hle
          unfold eventLiminfRate
          have hcard : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨M0, hM0S⟩
          apply conv_rate _ r S.card hcard
          intro ε hε
          have hall : ∀ᶠ n : ℕ in atTop, ∀ M : Fin B → Fin k,
              (ENNReal.ofReal (Real.exp (-(n : ℝ) * (∑ b, exactInnerRate P α (M b) b + ε))) ≤
                μ {ω | staticMapping P pr N Y n ω = M} ∧
              μ {ω | staticMapping P pr N Y n ω = M} ≤
                ENNReal.ofReal (Real.exp (-(n : ℝ) * (∑ b, exactInnerRate P α (M b) b - ε)))) :=
            Filter.eventually_all.2 (fun M => core M ε hε)
          filter_upwards [hall] with n hn
          constructor
          · calc ENNReal.ofReal (Real.exp (-(n : ℝ) * (r + ε)))
                  = ENNReal.ofReal (Real.exp (-(n : ℝ) * (∑ b, exactInnerRate P α (M0 b) b + ε))) := by
                    rw [hM0r]
              _ ≤ μ {ω | staticMapping P pr N Y n ω = M0} := (hn M0).1
              _ ≤ _ := measure_mono (fun ω hω => by
                    simp only [Set.mem_setOf_eq] at hω ⊢; rw [hω]; exact hM0S)
          · calc μ {ω | staticMapping P pr N Y n ω ∈ S}
                  = μ (⋃ M ∈ S, {ω | staticMapping P pr N Y n ω = M}) := by
                    congr 1; ext ω; simp
              _ ≤ ∑ M ∈ S, μ {ω | staticMapping P pr N Y n ω = M} := measure_biUnion_finset_le _ _
              _ ≤ ∑ M ∈ S, ENNReal.ofReal (Real.exp (-(n : ℝ) * (r - ε))) := by
                    apply Finset.sum_le_sum
                    intro M hM
                    refine (hn M).2.trans (ENNReal.ofReal_le_ofReal ?_)
                    apply Real.exp_le_exp.2
                    have := hle M hM
                    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
                    nlinarith
              _ = ENNReal.ofReal (S.card * Real.exp (-(n : ℝ) * (r - ε))) := by
                    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
                      ENNReal.ofReal_natCast]
        have misp_sum : ∀ M : Fin B → Fin k,
            ∑ x ∈ misspecified P M, exactInnerRate P α x.1 x.2 = ∑ b, exactInnerRate P α (M b) b := by
          intro M
          unfold misspecified
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_eq_single (M b)]
          · by_cases h : M b = P.ib b
            · simp [h, G_ib]
            · simp [h]
          · intro i _ hi
            simp [Ne.symm hi]
          · simp
        have outer_fact : ∀ j, j ≠ P.istar →
            (∃ M ∈ badMappings P j, ∑ b, exactInnerRate P α (M b) b = exactOuterRate P α j) ∧
            (∀ M ∈ badMappings P j, exactOuterRate P α j ≤ ∑ b, exactInnerRate P α (M b) b) := by
          intro j hj
          have hne : (badMappings P j).Nonempty := ⟨fun _ => j, by
            simp only [badMappings, Finset.mem_filter, Finset.mem_univ, true_and, mappingGap,
              MPBSelect.prefProb]
            simp [hj, P.p_sum]⟩
          have hset : {z : ℝ | ∃ M ∈ badMappings P j,
              z = ∑ x ∈ misspecified P M, exactInnerRate P α x.1 x.2} =
              (((badMappings P j).image (fun M => ∑ b, exactInnerRate P α (M b) b) : Finset ℝ) :
                Set ℝ) := by
            ext z
            simp [misp_sum, eq_comm]
          unfold exactOuterRate
          rw [hset]
          obtain ⟨M0, hM0, hmin⟩ :=
            Finset.exists_min_image _ (fun M => ∑ b, exactInnerRate P α (M b) b) hne
          have hcs : sInf (((badMappings P j).image (fun M => ∑ b, exactInnerRate P α (M b) b) :
              Finset ℝ) : Set ℝ) = ∑ b, exactInnerRate P α (M0 b) b := by
            apply IsLeast.csInf_eq
            refine ⟨by simp only [Finset.coe_image]; exact ⟨M0, hM0, rfl⟩, ?_⟩
            rintro z hz
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
            obtain ⟨M, hM, rfl⟩ := hz
            exact hmin M hM
          rw [hcs]
          exact ⟨⟨M0, hM0, rfl⟩, hmin⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i b
          have hev : (fun n => innerSelectionEvent P pr N Y i b n) =
              fun n => {ω | staticMapping P pr N Y n ω ∈ Finset.univ.filter (fun M => M b = i)} := by
            funext n; ext ω; simp [innerSelectionEvent]
          rw [hev]
          apply union
          · refine ⟨Function.update P.ib b i, by simp, ?_⟩
            rw [Fintype.sum_eq_single b]
            · simp
            · intro b' hb'
              simp [Function.update_of_ne hb', G_ib]
          · intro M hM
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
            have := Finset.single_le_sum (f := fun b' => exactInnerRate P α (M b') b')
              (fun b' _ => G_nonneg _ _) (Finset.mem_univ b)
            simpa [hM] using this
        · intro j hj
          have hev : (fun n => outerComparisonEvent P pr N Y j n) =
              fun n => {ω | staticMapping P pr N Y n ω ∈ badMappings P j} := by
            funext n; ext ω; simp [outerComparisonEvent, badMappings]
          rw [hev]
          exact union _ _ (outer_fact j hj).1 (outer_fact j hj).2
        · have hmem : ∀ M : Fin B → Fin k,
              mpbSet P.p M ≠ {P.istar} ↔ ∃ j, j ≠ P.istar ∧ mappingGap P M j ≤ 0 := by
            intro M
            constructor
            · intro h
              by_contra hcon
              push_neg at hcon
              apply h
              have hlt : ∀ j, j ≠ P.istar →
                  MPBSelect.prefProb P.p M j < MPBSelect.prefProb P.p M P.istar := by
                intro j hj; have := hcon j hj; unfold mappingGap at this; linarith
              ext i
              simp only [mpbSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hi
                by_contra hne
                have := hi P.istar
                have := hlt i hne
                linarith
              · rintro rfl j
                by_cases hj : j = P.istar
                · rw [hj]
                · exact (hlt j hj).le
            · rintro ⟨j, hj, hg⟩ h
              unfold mappingGap at hg
              have hist : P.istar ∈ mpbSet P.p M := by rw [h]; exact Finset.mem_singleton_self _
              simp only [mpbSet, Finset.mem_filter, Finset.mem_univ, true_and] at hist
              have hjm : j ∈ mpbSet P.p M := by
                simp only [mpbSet, Finset.mem_filter, Finset.mem_univ, true_and]
                intro l
                have := hist l
                linarith
              rw [h, Finset.mem_singleton] at hjm
              exact hj hjm
          have hev : (fun n => falseSelectionEvent P pr N Y n) =
              fun n => {ω | staticMapping P pr N Y n ω ∈
                Finset.univ.filter (fun M => ∃ j, j ≠ P.istar ∧ mappingGap P M j ≤ 0)} := by
            funext n; ext ω; simp only [falseSelectionEvent, Set.mem_setOf_eq, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact hmem _
          rw [hev]
          haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 P.two_le_k
          obtain ⟨j1, hj1⟩ := exists_ne P.istar
          have hne : (Finset.univ.filter (fun j : Fin k => j ≠ P.istar)).Nonempty :=
            ⟨j1, by simp [hj1]⟩
          obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _ (fun j => exactOuterRate P α j) hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hmin
          have hfs : exactFSRate P α = exactOuterRate P α j0 := by
            unfold exactFSRate
            apply IsLeast.csInf_eq
            refine ⟨⟨j0, hj0, rfl⟩, ?_⟩
            rintro z ⟨j, hj, rfl⟩
            exact hmin j hj
          rw [hfs]
          apply union
          · obtain ⟨M, hM, hMr⟩ := (outer_fact j0 hj0).1
            refine ⟨M, ?_, hMr⟩
            simp only [badMappings, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
            exact ⟨j0, hj0, hM⟩
          · intro M hM
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
            obtain ⟨j, hj, hg⟩ := hM
            refine (hmin j hj).trans ((outer_fact j hj).2 M ?_)
            simp [badMappings, hg]
