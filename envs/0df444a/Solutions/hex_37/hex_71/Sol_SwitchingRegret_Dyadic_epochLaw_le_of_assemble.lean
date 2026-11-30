-- Prove2me | solution 1 for SwitchingRegret.Dyadic.epochLaw_le_of_assemble
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:34.553866+00:00
-- url     : https://prove2.me/submissions/f6fe9462-640b-4fda-8e64-58cffa070ec1

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.Prob
open SwitchingRegret.Dyadic

instance Prob_uniform01_isProb : IsProbabilityMeasure uniform01 := by
  constructor
  unfold uniform01
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num

instance Prob_challengeLaw_isProb (T : ℕ) : IsProbabilityMeasure (challengeLaw T) := by
  unfold challengeLaw; infer_instance

instance Prob_epochLaw_isProb (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

/-- Replace the challenge block of an epoch seed by `v`. -/
theorem Prob_replace_preserving (T : ℕ) :
    MeasurePreserving (fun p : EpochSeed T × ChallengeSeed T =>
      (Sum.elim (fun t => p.1 (.inl t)) (Sum.elim (fun t => p.1 (.inr (.inl t)))
        (Sum.elim p.2 (fun J => p.1 (.inr (.inr (.inr J)))))) : EpochSeed T))
      ((epochLaw T).prod (challengeLaw T)) (epochLaw T) := by
  set Φ := (fun p : EpochSeed T × ChallengeSeed T =>
      (Sum.elim (fun t => p.1 (.inl t)) (Sum.elim (fun t => p.1 (.inr (.inl t)))
        (Sum.elim p.2 (fun J => p.1 (.inr (.inr (.inr J)))))) : EpochSeed T)) with hΦ
  have hΦm : Measurable Φ := by
    apply measurable_pi_lambda
    intro k
    rcases k with t | t | t | J <;> simp only [hΦ, Sum.elim_inl, Sum.elim_inr]
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact (measurable_pi_apply _).comp measurable_fst
  refine ⟨hΦm, ?_⟩
  unfold epochLaw
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hΦm (MeasurableSet.univ_pi hs)]
  set s' : SeedKey T → Set ℝ := Sum.elim (fun t => s (.inl t)) (Sum.elim (fun t => s (.inr (.inl t)))
        (Sum.elim (fun _ => Set.univ) (fun J => s (.inr (.inr (.inr J)))))) with hs'
  have hpre : Φ ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s') ×ˢ (Set.univ.pi fun t : Fin (T + 1) => s (.inr (.inr (.inl t)))) := by
    ext ⟨xi, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hΦ, hs',
      Sum.forall, Sum.elim_inl, Sum.elim_inr]
    tauto
  rw [hpre, Measure.prod_prod]
  unfold challengeLaw
  rw [Measure.pi_pi, Measure.pi_pi]
  simp only [hs', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, measure_univ,
    Finset.prod_const_one, one_mul]
  ring

end SwitchingRegret.Dyadic.Prob

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.Prob

theorem solution {T : ℕ} (E : Set (EpochSeed T)) (hE : MeasurableSet E)
    (hinv : ∀ xi xi' : EpochSeed T, (∀ k, (xi (.inl k) < 1 / 2 ↔ xi' (.inl k) < 1 / 2)) →
      (∀ k, xi (.inr k) = xi' (.inr k)) → (xi ∈ E ↔ xi' ∈ E))
    (δ : ENNReal) (h : ∀ f : FixedSeeds T, f.valid → challengeLaw T {v | assemble f v ∈ E} ≤ δ) :
    epochLaw T E ≤ δ := by
  have hmp := Prob_replace_preserving T
  set Φ := (fun p : EpochSeed T × ChallengeSeed T =>
      (Sum.elim (fun t => p.1 (.inl t)) (Sum.elim (fun t => p.1 (.inr (.inl t)))
        (Sum.elim p.2 (fun J => p.1 (.inr (.inr (.inr J)))))) : EpochSeed T)) with hΦ
  rw [← hmp.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (hmp.measurable hE)]
  have hae : ∀ᵐ xi ∂(epochLaw T), ∀ k, xi k ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : SeedKey T => uniform01) k).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  calc ∫⁻ xi, challengeLaw T (Prod.mk xi ⁻¹' (Φ ⁻¹' E)) ∂epochLaw T
      ≤ ∫⁻ _xi, δ ∂epochLaw T := by
        apply lintegral_mono_ae
        filter_upwards [hae] with xi hxi
        let f : FixedSeeds T := ⟨fun t => decide (xi (.inl t) < 1 / 2),
          fun t => xi (.inr (.inl t)), fun J => xi (.inr (.inr (.inr J)))⟩
        have hf : f.valid := ⟨fun t => hxi _, fun J => hxi _⟩
        have hset : Prod.mk xi ⁻¹' (Φ ⁻¹' E) = {v | assemble f v ∈ E} := by
          ext v
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          apply hinv
          · intro k
            simp only [hΦ, Sum.elim_inl, assemble, f]
            by_cases hk : xi (.inl k) < 1 / 2
            · simp only [decide_eq_true_eq]; rw [if_pos hk]; norm_num [hk]
            · simp only [decide_eq_true_eq]; rw [if_neg hk]; norm_num [hk]
          · intro k
            rcases k with t | t | J <;> simp [hΦ, assemble, f]
        rw [hset]
        exact h f hf
    _ = δ := by
        rw [lintegral_const, measure_univ, mul_one]
