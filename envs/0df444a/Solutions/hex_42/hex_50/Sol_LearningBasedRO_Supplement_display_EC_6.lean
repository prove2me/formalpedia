-- Prove2me | solution 1 for LearningBasedRO.Supplement.display_EC_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:08:05.378285+00:00
-- url     : https://prove2.me/submissions/163aae42-9aaf-450c-96e9-cb760c69397d

import Mathlib
import Definitions.hex_84.hex_77.Def_LearningBasedRO_Model
import Definitions.hex_bd.hex_47.Def_KallMayerSLP_NormalCC_normalQuantile

open Filter Topology

namespace LearningBasedRO.Supplement

/-- **(EC.6).** For tolerance and confidence levels `ϵ, δ ∈ (0,1)`, the calibration index `i*` of (4)
is well defined for all large `n₂`, and
`√n₂ (i*/n₂ - (1 - ϵ)) → √((1 - ϵ)ϵ) Φ⁻¹(1 - δ)` as `n₂ → ∞`,
with `Φ⁻¹` the standard normal quantile function.
Hong–Huang–Lam, arXiv:1704.04342v2, proof of Theorem 2, (EC.6) and the sentence after it,
p.ec2 (PDF p.37); convention for `i*` on p.ec1 (PDF p.36).

**Formalization Note** `i*` is a deterministic function of `n₂, ϵ, δ`, so the page's "almost
surely" adds nothing and the statement is an ordinary limit. "Well defined" means the set of (4)
is nonempty. For the finitely many `n₂` where it is empty the base `iStar` takes the junk value
`0` (the page sets `i* = n₂ + 1`); this does not affect the limit. `Φ⁻¹` is the platform's
`KallMayerSLP.NormalCC.normalQuantile`, `Φ⁻¹(α) = inf {q : Φ(q) ≥ α}`, used at `α = 1 - δ ∈ (0,1)`.
`√` is `Real.sqrt`; at `n₂ = 0` the term `i*/0` is `0` (irrelevant to the limit). -/
theorem display_EC_6_p2o_stage3 (ϵ δ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ᶠ n₂ : ℕ in atTop, (iStarSet n₂ ϵ δ).Nonempty) ∧
      Tendsto (fun n₂ : ℕ => Real.sqrt n₂ * ((iStar n₂ ϵ δ : ℝ) / n₂ - (1 - ϵ))) atTop
        (𝓝 (Real.sqrt ((1 - ϵ) * ϵ) * KallMayerSLP.NormalCC.normalQuantile (1 - δ))) := by
          open MeasureTheory ProbabilityTheory in
          obtain ⟨Ω, _, μ, _, S, hS⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
              (_ : IsProbabilityMeasure μ) (S : ℕ → Ω → ℕ),
              (∀ t : ℝ, Tendsto (fun n : ℕ => μ.real {ω | (Real.sqrt n)⁻¹ *
                ((S n ω : ℝ) - n * (1 - ϵ)) ≤ t}) atTop
                (𝓝 (cdf (gaussianReal 0 1) (t / Real.sqrt ((1 - ϵ) * ϵ))))) ∧
              (∀ n r : ℕ, μ.real {ω | ((S n ω : ℕ) : ℝ) < r} =
                ∑ k ∈ Finset.range r, (n.choose k : ℝ) * (1 - ϵ) ^ k * ϵ ^ (n - k)) := by
            let p : unitInterval := ⟨1 - ϵ, by linarith, by linarith⟩
            let ν : Measure Prop := bernoulliMeasure True False p
            let μ : Measure (ℕ → Prop) := Measure.infinitePi (fun _ : ℕ => ν)
            have hμ : IsProbabilityMeasure μ := inferInstance
            let g : Prop → ℝ := fun b => @ite _ b (Classical.propDecidable b) 1 0
            let X : ℕ → (ℕ → Prop) → ℝ := fun i ω => g (ω i)
            have hg : Measurable g := measurable_of_countable g
            have hind : iIndepFun X μ := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (fun _ => hg)
            have hmapX : ∀ i, μ.map (X i) = ν.map g := by
              intro i
              have : X i = g ∘ (fun ω => ω i) := rfl
              rw [this, ← Measure.map_map hg (measurable_pi_apply i), Measure.infinitePi_map_eval]
            have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
              ⟨(hg.comp (measurable_pi_apply i)).aemeasurable, (hg.comp (measurable_pi_apply 0)).aemeasurable,
                by rw [hmapX, hmapX]⟩
            have hX0m : Measurable (X 0) := hg.comp (measurable_pi_apply 0)
            have hint : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (X 0 ω) ∂μ = (p:ℝ) * f 1 + (1 - p) * f 0 := by
              intro f hf
              rw [← integral_map hX0m.aemeasurable hf.aestronglyMeasurable, hmapX, map_bernoulliMeasure,
                integral_bernoulliMeasure]
              simp [g]
            have hmean : μ[X 0] = 1 - ϵ := by
              have := hint id measurable_id; simp at this; rw [this]
            have hmem : MemLp (X 0) 2 μ := by
              refine MemLp.of_bound hX0m.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
              simp only [X, g]; split_ifs <;> simp
            have hvar : Var[X 0; μ] = (1 - ϵ) * ϵ := by
              rw [variance_eq_sub hmem]
              have h2 : μ[X 0 ^ 2] = 1 - ϵ := by
                have := hint (fun x => x ^ 2) (by fun_prop); simp at this; simp only [Pi.pow_apply]; rw [this]
              rw [h2, hmean]; ring
            set s : ℝ := Real.sqrt ((1 - ϵ) * ϵ) with hs_def
            have hspos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
            let P' : Measure ℝ := gaussianReal 0 1
            let Y : ℝ → ℝ := fun x => s * x
            have hY : HasLaw Y (gaussianReal 0 Var[X 0; μ].toNNReal) P' := by
              refine ⟨by fun_prop, ?_⟩
              rw [gaussianReal_map_const_mul]
              congr 1
              · simp
              · ext; simp [hvar, hs_def]; rw [Real.sq_sqrt (by nlinarith)]
                  ; exact (max_eq_left (by nlinarith)).symm
            have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hmem hind hident
            have KEY : ∀ t : ℝ, Tendsto (fun n : ℕ => μ.real {ω | (Real.sqrt n)⁻¹ *
                (∑ k ∈ Finset.range n, X k ω - n * (1 - ϵ)) ≤ t}) atTop
                (𝓝 (cdf (gaussianReal 0 1) (t / s))) := by
              intro t
              have hpre : Y ⁻¹' Set.Iic t = Set.Iic (t / s) := by
                ext x; simp [Y, le_div_iff₀ hspos, mul_comm]
              have hlim := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
                hclt.tendsto (E := Set.Iic t) (by
                  simp only [ProbabilityMeasure.coe_mk]
                  rw [frontier_Iic, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
                  have : Y ⁻¹' {t} = {t / s} := by
                    ext x; simp [Y]; constructor
                    · intro h; rw [← h]; field_simp
                    · intro h; rw [h]; field_simp
                  rw [this]
                  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
                  exact measure_singleton _)
              simp only [ProbabilityMeasure.coe_mk] at hlim
              rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← ofReal_cdf] at hlim
              have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
              rw [ENNReal.toReal_ofReal (cdf_nonneg _ _)] at h2
              refine h2.congr' (Eventually.of_forall fun n => ?_)
              simp only [Function.comp_apply, measureReal_def, hmean]
              rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
              rfl
            let S : ℕ → (ℕ → Prop) → ℕ := fun n ω => {i | ω i ∧ i < n}.ncard
            have hsum : ∀ n ω, ∑ k ∈ Finset.range n, X k ω = (S n ω : ℝ) := by
              intro n ω
              classical
              have : {i | ω i ∧ i < n} = ↑((Finset.range n).filter (fun i => ω i)) := by
                ext i; simp [and_comm]
              simp only [S, this, Set.ncard_coe_finset, X, g]
              rw [Finset.sum_boole]
            have htrS : ∀ n, Measurable (fun (ω : ℕ → Prop) (i : ℕ) => ω i ∧ i < n) ∧ Measurable (S n) := by
              intro n
              have htr : Measurable (fun (ω : ℕ → Prop) (i : ℕ) => ω i ∧ i < n) :=
                measurable_pi_lambda _ (fun i => (measurable_of_countable (fun b : Prop => b ∧ i < n)).comp
                  (measurable_pi_apply i))
              exact ⟨htr, measurable_ncard.comp (MeasurableEquiv.setOfPred.measurable.comp htr)⟩
            have hlaw : ∀ n, μ.map (S n) = binomial n p := by
              intro n
              have htr : Measurable (fun (ω : ℕ → Prop) (i : ℕ) => ω i ∧ i < n) :=
                measurable_pi_lambda _ (fun i => (measurable_of_countable (fun b : Prop => b ∧ i < n)).comp
                  (measurable_pi_apply i))
              have hS : S n = Set.ncard ∘ (fun q : ℕ → Prop => {i | q i}) ∘
                  (fun (ω : ℕ → Prop) (i : ℕ) => ω i ∧ i < n) := rfl
              have hso : Measurable (fun q : ℕ → Prop => {i | q i}) := MeasurableEquiv.setOfPred.measurable
              rw [hS, ← Measure.map_map measurable_ncard (hso.comp htr),
                ← Measure.map_map hso htr]
              rw [binomial, setBernoulli_eq_map]
              congr 2
              rw [Measure.infinitePi_map_pi _ (fun i => measurable_of_countable (fun b : Prop => b ∧ i < n))]
              congr 1
              funext i
              rw [map_bernoulliMeasure, bernoulliMeasure_def]
              simp
            have BIN : ∀ n r : ℕ, μ.real {ω | ((S n ω : ℕ) : ℝ) < r} =
                ∑ k ∈ Finset.range r, (n.choose k : ℝ) * (1 - ϵ) ^ k * ϵ ^ (n - k) := by
              intro n r
              have hSm : Measurable (S n) := (htrS n).2
              have : {ω | ((S n ω : ℕ) : ℝ) < r} = S n ⁻¹' (↑(Finset.range r) : Set ℕ) := by
                ext ω; simp
              rw [this, ← map_measureReal_apply hSm (Finset.measurableSet _), hlaw,
                ← sum_measureReal_singleton]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [binomial_real_singleton]
              simp [p]
            refine ⟨ℕ → Prop, inferInstance, μ, hμ, S, fun t => ?_, BIN⟩
            simpa only [hsum] using KEY t
          obtain ⟨KEY, BIN⟩ := hS
          set s : ℝ := Real.sqrt ((1 - ϵ) * ϵ) with hs_def
          have hspos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
          set Φ : ℝ → ℝ := fun x => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x with hΦ
          set z : ℝ := KallMayerSLP.NormalCC.normalQuantile (1 - δ) with hz
          -- facts about Φ
          have hsm : ∀ a b, a < b → Φ a < Φ b := by
            intro a b hab
            have h1 := (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)).measure_Ioc a b
            rw [ProbabilityTheory.measure_cdf] at h1
            have h2 : (ProbabilityTheory.gaussianReal 0 1) (Set.Ioc a b) ≠ 0 := by
              intro h
              have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h
              simp [Real.volume_Ioc] at this
              linarith
            rw [h1, Ne, ENNReal.ofReal_eq_zero, not_le] at h2
            simp only [hΦ]; linarith
          have hzdef : z = sInf {q : ℝ | 1 - δ ≤ Φ q} := rfl
          have hbdd : BddBelow {q : ℝ | 1 - δ ≤ Φ q} := by
            have := (ProbabilityTheory.tendsto_cdf_atBot (μ := ProbabilityTheory.gaussianReal 0 1)).eventually
              (gt_mem_nhds (show (0:ℝ) < 1 - δ by linarith))
            obtain ⟨q0, hq0⟩ := Filter.eventually_atBot.1 this
            refine ⟨q0, fun q hq => ?_⟩
            by_contra h
            push_neg at h
            have := hq0 q h.le
            simp only [Set.mem_setOf_eq] at hq
            simp only [hΦ] at hq
            linarith
          have hne : ({q : ℝ | 1 - δ ≤ Φ q}).Nonempty := by
            have := (ProbabilityTheory.tendsto_cdf_atTop (μ := ProbabilityTheory.gaussianReal 0 1)).eventually
              (lt_mem_nhds (show 1 - δ < (1:ℝ) by linarith))
            obtain ⟨q1, hq1⟩ := Filter.eventually_atTop.1 this
            exact ⟨q1, le_of_lt (hq1 q1 le_rfl)⟩
          have hΦ1 : ∀ a, 0 < a → Φ (z - a) < 1 - δ := by
            intro a ha
            by_contra h
            push_neg at h
            have := csInf_le hbdd (show z - a ∈ {q : ℝ | 1 - δ ≤ Φ q} from h)
            rw [← hzdef] at this
            linarith
          have hΦ2 : ∀ a, 0 < a → 1 - δ < Φ (z + a) := by
            intro a ha
            obtain ⟨q, hq, hqlt⟩ := exists_lt_of_csInf_lt hne (show sInf {q : ℝ | 1 - δ ≤ Φ q} < z + a by
              rw [← hzdef]; linarith)
            exact lt_of_le_of_lt hq (hsm _ _ hqlt)
          -- sqrt n tends to infinity
          have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          -- (A) and (B)
          have hA : ∀ (n : ℕ) (t : ℝ) (r : ℕ), 1 ≤ n → (n * (1 - ϵ) + t * Real.sqrt n < r) →
              μ.real {ω | (Real.sqrt n)⁻¹ * ((S n ω : ℝ) - n * (1 - ϵ)) ≤ t} ≤
                ∑ k ∈ Finset.range r, binomTerm n ϵ k := by
            intro n t r hn hr
            have hu : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
            simp only [binomTerm]
            rw [← BIN]
            refine MeasureTheory.measureReal_mono (fun ω hω => ?_) (MeasureTheory.measure_ne_top _ _)
            simp only [Set.mem_setOf_eq] at hω ⊢
            rw [inv_mul_le_iff₀ hu] at hω
            nlinarith
          have hB : ∀ (n : ℕ) (t : ℝ) (r : ℕ), 1 ≤ n → ((r : ℝ) ≤ n * (1 - ϵ) + t * Real.sqrt n) →
              ∑ k ∈ Finset.range r, binomTerm n ϵ k ≤
                μ.real {ω | (Real.sqrt n)⁻¹ * ((S n ω : ℝ) - n * (1 - ϵ)) ≤ t} := by
            intro n t r hn hr
            have hu : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
            simp only [binomTerm]
            rw [← BIN]
            refine MeasureTheory.measureReal_mono (fun ω hω => ?_) (MeasureTheory.measure_ne_top _ _)
            simp only [Set.mem_setOf_eq] at hω ⊢
            rw [inv_mul_le_iff₀ hu]
            nlinarith
          have UP : ∀ c, 1 - δ < Φ (c / s) → ∀ᶠ n : ℕ in atTop, (iStarSet n ϵ δ).Nonempty ∧
              (iStar n ϵ δ : ℝ) ≤ n * (1 - ϵ) + c * Real.sqrt n + 1 := by
            intro c hc
            have hG := (KEY c).eventually (lt_mem_nhds hc)
            filter_upwards [hG, hsqrt.eventually_gt_atTop (|c| / (1 - ϵ)),
              hsqrt.eventually_gt_atTop (|c| / ϵ), eventually_ge_atTop 1] with n hG e1 e2 e3
            have hu : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast e3)
            have hn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
            rw [div_lt_iff₀ (by linarith)] at e1
            rw [div_lt_iff₀ hϵ0] at e2
            have hca := neg_abs_le c
            have hcb := le_abs_self c
            have hx0 : 0 ≤ n * (1 - ϵ) + c * Real.sqrt n := by
              nlinarith [mul_pos hu (sub_pos.2 e1), mul_nonneg hu.le (by linarith : 0 ≤ c + |c|)]
            have hxn : n * (1 - ϵ) + c * Real.sqrt n < n := by
              nlinarith [mul_pos hu (sub_pos.2 e2), mul_nonneg hu.le (by linarith : 0 ≤ |c| - c)]
            set x := n * (1 - ϵ) + c * Real.sqrt n with hx
            have hr1 : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
            have hfl : ⌊x⌋₊ < n := (Nat.floor_lt hx0).2 hxn
            have hmem : ⌊x⌋₊ + 1 ∈ iStarSet n ϵ δ :=
              ⟨by omega, by omega, le_of_lt (lt_of_lt_of_le hG (hA n c _ e3 hr1))⟩
            refine ⟨⟨_, hmem⟩, ?_⟩
            have h1 : iStar n ϵ δ ≤ ⌊x⌋₊ + 1 := Nat.sInf_le hmem
            have h2 : ((iStar n ϵ δ : ℕ) : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            have h3 := Nat.floor_le hx0
            push_cast at h2
            linarith
          have LOW : ∀ c, Φ (c / s) < 1 - δ → ∀ᶠ n : ℕ in atTop, (iStarSet n ϵ δ).Nonempty →
              n * (1 - ϵ) + c * Real.sqrt n ≤ (iStar n ϵ δ : ℝ) := by
            intro c hc
            filter_upwards [(KEY c).eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with n hG hn hne
            have hmem : iStar n ϵ δ ∈ iStarSet n ϵ δ := Nat.sInf_mem hne
            by_contra hlt
            push_neg at hlt
            have := hB n c (iStar n ϵ δ) hn hlt.le
            have := hmem.2.2
            linarith
          have hNE : ∀ᶠ n : ℕ in atTop, (iStarSet n ϵ δ).Nonempty := by
            refine (UP (s * (z + 1)) ?_).mono fun n h => h.1
            rw [mul_div_cancel_left₀ _ hspos.ne']
            exact hΦ2 1 one_pos
          refine ⟨hNE, ?_⟩
          rw [tendsto_order]
          constructor
          · intro a ha
            set c := (a + s * z) / 2 with hc
            have hcs : c / s < z := by rw [div_lt_iff₀ hspos]; linarith
            have hΦc : Φ (c / s) < 1 - δ := by
              have := hΦ1 (z - c / s) (by linarith)
              rwa [show z - (z - c / s) = c / s by ring] at this
            filter_upwards [LOW c hΦc, hNE, eventually_ge_atTop 1] with n h1 h2 h3
            have h1 := h1 h2
            have hu : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast h3)
            have hn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
            have hnpos : (0:ℝ) < n := by exact_mod_cast h3
            have h' : (iStar n ϵ δ : ℝ) / n - (1 - ϵ) = ((iStar n ϵ δ : ℝ) - n * (1 - ϵ)) / n := by
              field_simp
            rw [h', mul_div_assoc', lt_div_iff₀ hnpos]
            have : c * Real.sqrt n ≤ (iStar n ϵ δ : ℝ) - n * (1 - ϵ) := by linarith
            have h4 : c * Real.sqrt n * Real.sqrt n ≤ ((iStar n ϵ δ : ℝ) - n * (1 - ϵ)) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right this hu.le
            have h5 : a * n < c * n := mul_lt_mul_of_pos_right (by linarith) hnpos
            have h6 : c * Real.sqrt n * Real.sqrt n = c * n := by rw [mul_assoc, ← hn]
            nlinarith
          · intro b hb
            set c := (s * z + b) / 2 with hc
            have hcs : z < c / s := by rw [lt_div_iff₀ hspos]; linarith
            have hΦc : 1 - δ < Φ (c / s) := by
              have := hΦ2 (c / s - z) (by linarith)
              rwa [show z + (c / s - z) = c / s by ring] at this
            have hbc : 0 < b - c := by linarith
            filter_upwards [UP c hΦc, hsqrt.eventually_gt_atTop (1 / (b - c)), eventually_ge_atTop 1]
              with n h1 h2 h3
            have h1 := h1.2
            have hu : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast h3)
            have hn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
            have hnpos : (0:ℝ) < n := by exact_mod_cast h3
            rw [div_lt_iff₀ hbc] at h2
            have h' : (iStar n ϵ δ : ℝ) / n - (1 - ϵ) = ((iStar n ϵ δ : ℝ) - n * (1 - ϵ)) / n := by
              field_simp
            rw [h', mul_div_assoc', div_lt_iff₀ hnpos]
            have : (iStar n ϵ δ : ℝ) - n * (1 - ϵ) ≤ c * Real.sqrt n + 1 := by linarith
            have h4 : Real.sqrt n * ((iStar n ϵ δ : ℝ) - n * (1 - ϵ)) ≤
                Real.sqrt n * (c * Real.sqrt n + 1) := mul_le_mul_of_nonneg_left this hu.le
            have h7 := mul_lt_mul_of_pos_left h2 hu
            have h6 : b * n = b * Real.sqrt n * Real.sqrt n := by rw [mul_assoc, ← hn]
            nlinarith

end LearningBasedRO.Supplement

theorem solution : type_of% @LearningBasedRO.Supplement.display_EC_6_p2o_stage3 := @LearningBasedRO.Supplement.display_EC_6_p2o_stage3
