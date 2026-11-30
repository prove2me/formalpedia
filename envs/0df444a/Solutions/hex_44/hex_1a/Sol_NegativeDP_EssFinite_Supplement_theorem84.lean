-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem84
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:33.391508+00:00
-- url     : https://prove2.me/submissions/4d034e77-2500-4a8d-8ca4-69973e20a512

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 8.4 (p. 887), discounted case (first conjunct) and positive bounded case (second
conjunct), with the printed `I(π) < u` read as `I(π) ≤ u` (the proof derives it from Theorem 6.5,
whose conclusion is `u ≥ I(π)`): if `u ∈ M(S)` and `Tₐu ≤ u` for every action `a`, then
`I(π) ≤ u` for every policy `π` iff `sup_{n ≥ 0} Iₙ(π̂, u) ≥ I(π̂)` for every Markov `π̂`.
The negative case is the published `NegativeDP.OptEq.theorem84`. -/
theorem solution :
    (∀ (P : Problem S A) (u : S → ℝ), IsBM u → (∀ a s, Ta P a u s ≤ u s) →
      ((∀ π : Plan (S := S) (A := A), ∀ s, I P π s ≤ u s) ↔
        (∀ πhat : MarkovPlan S A, ∀ s, I P πhat.toPlan s ≤ ⨆ n : ℕ, Disc.In P πhat.toPlan n u s))) ∧
    (∀ (P : Pos.Problem S A) (u : S → ℝ), IsBM u → (∀ a s, Pos.Ta P a u s ≤ u s) →
      ((∀ π : Plan (S := S) (A := A), ∀ s, Pos.I P π s ≤ u s) ↔
        (∀ πhat : MarkovPlan S A, ∀ s,
          Pos.I P πhat.toPlan s ≤ ⨆ n : ℕ, Pos.In P πhat.toPlan n u s))) := by
            classical
            have hprob (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
                IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P π s n) := by
              letI := P.q_markov
              induction n with
              | zero => exact Measure.dirac.isProbabilityMeasure
              | succ n ih =>
                letI := ih
                letI := π.κ_markov n
                letI : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                  unfold DiscountedDP.Stationary.nextKernel; infer_instance
                unfold DiscountedDP.Stationary.historyLaw
                apply Measure.isProbabilityMeasure_map
                exact Measurable.aemeasurable (by fun_prop)
            have hsprob (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
                IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P π s n) := by
              letI := P.q_markov
              letI := π.κ_markov n
              letI := hprob P π s n
              letI : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                unfold DiscountedDP.Stationary.nextKernel; infer_instance
              unfold DiscountedDP.Stationary.stageLaw
              infer_instance
            have hstep (P : Problem S A) (π : Plan (S := S) (A := A)) (u : S → ℝ)
                (hu : IsBM u) (γ : ℝ)
                (ht : ∀ a s, (∫ t, P.r (s, a, t) + γ * u t ∂P.q (s, a)) ≤ u s)
                (s : S) (n : ℕ) :
                DiscountedDP.Stationary.stageReward P π s n + γ *
                  (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s (n+1)) ≤
                  ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s n := by
              letI := P.q_markov
              letI := π.κ_markov n
              letI := hprob P π s n
              letI := hsprob P π s n
              obtain ⟨C, hC⟩ := P.r_bounded
              obtain ⟨D, hD⟩ := hu.2
              have hr : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                  (DiscountedDP.Stationary.stageLaw P π s n) := by
                apply Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable C
                exact .of_forall (fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC _)
              have hv : Integrable (fun x : (Hist S A n × A) × S => u x.2)
                  (DiscountedDP.Stationary.stageLaw P π s n) := by
                apply Integrable.of_bound (hu.1.comp measurable_snd).aestronglyMeasurable D
                exact .of_forall (fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hD _)
              have hn : (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s (n+1)) =
                  ∫ x, u x.2 ∂DiscountedDP.Stationary.stageLaw P π s n := by
                change (∫ h : Hist S A (n+1), u h.2 ∂Measure.map _ (DiscountedDP.Stationary.stageLaw P π s n)) = _
                exact integral_map (by fun_prop)
                  (show AEStronglyMeasurable (fun h : Hist S A (n+1) => u h.2) _ from
                    (hu.1.comp measurable_snd).aestronglyMeasurable)
              change (∫ x, P.r (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P π s n) + _ ≤ _
              rw [hn, ← integral_const_mul, ← integral_add hr (hv.const_mul γ)]
              letI : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                unfold DiscountedDP.Stationary.nextKernel; infer_instance
              change (∫ x, P.r (x.1.1.2, x.1.2, x.2) + γ * u x.2
                ∂(DiscountedDP.Stationary.historyLaw P π s n ⊗ₘ π.κ n) ⊗ₘ
                  DiscountedDP.Stationary.nextKernel P n) ≤ _
              have hcp := Measure.integral_compProd (hr.add (hv.const_mul γ))
              simp only [Pi.add_apply] at hcp
              rw [hcp]
              have hi : Integrable (fun x : Hist S A n × A =>
                  ∫ t, P.r (x.1.2, x.2, t) + γ * u t
                    ∂DiscountedDP.Stationary.nextKernel P n x)
                  (DiscountedDP.Stationary.historyLaw P π s n ⊗ₘ π.κ n) := by
                simpa [Measure.compProd] using (hr.add (hv.const_mul γ)).integral_compProd
              have hui : Integrable (fun x : Hist S A n × A => u x.1.2)
                  (DiscountedDP.Stationary.historyLaw P π s n ⊗ₘ π.κ n) := by
                apply Integrable.of_bound (hu.1.comp (by fun_prop)).aestronglyMeasurable D
                exact .of_forall (fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hD _)
              calc
                _ ≤ ∫ x : Hist S A n × A, u x.1.2
                    ∂(DiscountedDP.Stationary.historyLaw P π s n ⊗ₘ π.κ n) := by
                  apply integral_mono hi hui
                  intro x
                  simpa [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap,
                    Kernel.comap_apply] using ht x.2 x.1.2
                _ = _ := by
                  rw [Measure.integral_compProd hui]
                  simp
            have hfinite (P : Problem S A) (π : Plan (S := S) (A := A)) (u : S → ℝ)
                (hu : IsBM u) (γ : ℝ) (hγ : 0 ≤ γ)
                (ht : ∀ a s, (∫ t, P.r (s, a, t) + γ * u t ∂P.q (s, a)) ≤ u s)
                (s : S) (n : ℕ) :
                (∑ j ∈ Finset.range n, γ ^ j * DiscountedDP.Stationary.stageReward P π s j) +
                  γ ^ n * (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s n) ≤ u s := by
              induction n with
              | zero =>
                simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
                change (∫ h : Hist S A 0, u h.2 ∂Measure.dirac _) ≤ u s
                exact le_of_eq (integral_dirac' (fun h : Hist S A 0 => u h.2) _
                  (hu.1.comp measurable_snd).stronglyMeasurable)
              | succ n ih =>
                have h := mul_le_mul_of_nonneg_left (hstep P π u hu γ ht s n) (pow_nonneg hγ n)
                rw [Finset.sum_range_succ, pow_succ]
                nlinarith
            have hzero (P : Problem S A) (π : Plan (S := S) (A := A)) (u : S → ℝ)
                (hu : IsBM u) (s : S) :
                (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s 0) = u s := by
              exact integral_dirac' (fun h : Hist S A 0 => u h.2) _
                (hu.1.comp measurable_snd).stronglyMeasurable
            have hnorm (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ)
                (u : S → ℝ) (C : ℝ) (hC : ∀ s, |u s| ≤ C) :
                |∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s n| ≤ C := by
              letI := hprob P π s n
              simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
                (norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.historyLaw P π s n)
                  (f := fun h => u h.2) (C := C)
                  (.of_forall (fun h => by simpa only [Real.norm_eq_abs] using hC h.2)))
            have hrnorm (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ)
                (C : ℝ) (hC : ∀ x, |P.r x| ≤ C) :
                |DiscountedDP.Stationary.stageReward P π s n| ≤ C := by
              letI := hsprob P π s n
              simpa only [Real.norm_eq_abs, probReal_univ, mul_one, DiscountedDP.Stationary.stageReward] using
                (norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.stageLaw P π s n)
                  (f := fun x => P.r (x.1.1.2, x.1.2, x.2)) (C := C)
                  (.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC _)))
            have hdsum (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) :
                Summable (fun n => P.β ^ n * DiscountedDP.Stationary.stageReward P π s n) := by
              obtain ⟨C, hC⟩ := P.r_bounded
              apply ((summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C).of_norm_bounded
              intro n
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg n)]
              exact mul_le_mul_of_nonneg_left (hrnorm P π s n C hC) (pow_nonneg P.β_nonneg n)
            have hdlim (P : Problem S A) (π : Plan (S := S) (A := A)) (u : S → ℝ)
                (hu : IsBM u) (s : S) :
                Tendsto (fun n => Disc.In P π n u s) atTop (𝓝 (I P π s)) := by
              obtain ⟨C, hC⟩ := hu.2
              have hz : Tendsto (fun n => P.β ^ n *
                  ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π s n) atTop (𝓝 0) := by
                apply squeeze_zero_norm (a := fun n => P.β ^ n * C)
                · intro n
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg n)]
                  exact mul_le_mul_of_nonneg_left (hnorm P π s n u C hC) (pow_nonneg P.β_nonneg n)
                · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_nonneg P.β_lt_one).mul_const C
              simpa only [Disc.In, DiscountedDP.Stationary.I, add_zero] using
                (hdsum P π s).hasSum.tendsto_sum_nat.add hz
            constructor
            · intro P u hu ht
              have hf (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) : Disc.In P π n u s ≤ u s :=
                hfinite P π u hu P.β P.β_nonneg ht s n
              have he (π : Plan (S := S) (A := A)) (s : S) :
                  (⨆ n : ℕ, Disc.In P π n u s) = u s := by
                apply le_antisymm (ciSup_le (hf π s))
                have hz : Disc.In P π 0 u s = u s := by
                  simp only [Disc.In, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
                    zero_add, hzero P π u hu s]
                rw [← hz]
                exact le_ciSup ⟨u s, by rintro _ ⟨n, rfl⟩; exact hf π s n⟩ 0
              constructor
              · intro h π s
                rw [he]
                exact h π.toPlan s
              · intro _ π s
                exact le_of_tendsto' (hdlim P π u hu s) (hf π s)
            · intro P u hu ht
              have hf (π : Plan (S := S) (A := A)) (s : S) (n : ℕ) : Pos.In P π n u s ≤ u s := by
                simpa only [one_pow, one_mul, Pos.In] using
                  hfinite P.toDisc π u hu 1 zero_le_one
                    (by intro a s; simpa only [one_mul, Pos.Data.toDisc, Pos.Ta] using ht a s) s n
              have he (π : Plan (S := S) (A := A)) (s : S) :
                  (⨆ n : ℕ, Pos.In P π n u s) = u s := by
                apply le_antisymm (ciSup_le (hf π s))
                have hz : Pos.In P π 0 u s = u s := by
                  simp only [Pos.In, Finset.range_zero, Finset.sum_empty, zero_add, hzero P.toDisc π u hu s]
                rw [← hz]
                exact le_ciSup ⟨u s, by rintro _ ⟨n, rfl⟩; exact hf π s n⟩ 0
              constructor
              · intro h π s
                rw [he]
                exact h π.toPlan s
              · intro h
                have hu0 (s : S) : 0 ≤ u s := by
                  let π : MarkovPlan S A := fun _ => ⟨fun _ => Classical.choice ‹Nonempty A›, measurable_const⟩
                  have h' := h π s
                  rw [he] at h'
                  exact ENNReal.toReal_nonneg.trans h'
                intro π s
                have hpartials (n : ℕ) :
                    (∑ j ∈ Finset.range n, DiscountedDP.Stationary.stageReward P.toDisc π s j) ≤ u s := by
                  have h' := hf π s n
                  have hz : 0 ≤ ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P.toDisc π s n :=
                    integral_nonneg (fun h => hu0 h.2)
                  unfold Pos.In at h'
                  linarith
                have hg (n : ℕ) :
                    (P.stageGain π s n).toReal = DiscountedDP.Stationary.stageReward P.toDisc π s n := by
                  symm
                  exact integral_eq_lintegral_of_nonneg_ae (.of_forall (fun x => P.r_nonneg _))
                    (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable
                have htop : P.IE π s ≠ ⊤ := by
                  obtain ⟨R, hR, hb⟩ := P.return_bounded
                  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb π s)
                have hsum : Summable (fun n => DiscountedDP.Stationary.stageReward P.toDisc π s n) := by
                  simpa only [hg] using ENNReal.summable_toReal htop
                have hi : Pos.I P π s = ∑' n, DiscountedDP.Stationary.stageReward P.toDisc π s n := by
                  change (∑' n, P.stageGain π s n).toReal = _
                  rw [ENNReal.tsum_toReal_eq]
                  · simp only [hg]
                  · intro n
                    exact ne_top_of_le_ne_top htop (ENNReal.le_tsum n)
                rw [hi]
                exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat hpartials
