-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.bayesRegret_eq_sum_round
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:54.161053+00:00
-- url     : https://prove2.me/submissions/282dbc0c-fd24-482e-92ad-768baedb517b

import Theorems.hex_fc.hex_25.Thm_FoundationsRL_PosteriorSampling_jointLaw_fst
import Theorems.hex_c2.hex_b7.Thm_FoundationsRL_PosteriorSampling_jointLaw_restrict
import Theorems.hex_fa.hex_b6.Thm_FoundationsRL_PosteriorSampling_roundJoint_fst
import Definitions.hex_ae.hex_b2.Def_FoundationsRL_PosteriorSampling_bayesRegret

open MeasureTheory ProbabilityTheory BanditAlgorithm FoundationsRL.PosteriorSampling

namespace EBayesRegretAux

lemma measurable_evalPair {A : ℕ} :
    Measurable fun q : (Fin A → ℝ) × Fin A => q.1 q.2 :=
  measurable_from_prod_countable_left fun a => measurable_pi_apply a

lemma integrable_meanAt {A : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (hint : ∀ a, Integrable (fun M => meanReward M a) μ)
    (P : Measure (BanditModel A × X)) [IsFiniteMeasure P] (hP : P.map Prod.fst = μ)
    (k : BanditModel A × X → Fin A) (hk : Measurable k) :
    Integrable (fun p => meanReward p.1 (k p)) P := by
  have hI : ∀ a, Integrable (fun p : BanditModel A × X => meanReward p.1 a) P := by
    intro a
    have h := hint a
    rw [← hP] at h
    exact h.comp_measurable measurable_fst
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun a _ => (hI a).norm) ?_ ?_
  · have : Measurable fun p : BanditModel A × X => meanReward p.1 (k p) :=
      measurable_evalPair.comp ((measurable_meanVec.comp measurable_fst).prodMk hk)
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    have := Finset.single_le_sum (f := fun a => ‖meanReward p.1 a‖)
      (fun a _ => norm_nonneg _) (Finset.mem_univ (k p))
    simpa using this

end EBayesRegretAux

open EBayesRegretAux in
theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (hint : ∀ a, Integrable (fun M => meanReward M a) μ) (π : BanditPolicy A) (T : ℕ) :
    bayesRegret μ sel π T =
      ∑ t : Fin T, ∫ h, (∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h)
        ∂histLaw μ π t := by
  have hfstT := jointLaw_fst μ π T
  -- integrability of each round term under the joint law of T rounds
  have hg : ∀ t : Fin T, Integrable (fun p : BanditModel A × BanditHistory A T =>
      meanReward p.1 (sel.toFun p.1) - meanReward p.1 (p.2 t).1) (jointLaw μ π T) := by
    intro t
    exact (integrable_meanAt μ hint _ hfstT _ (sel.measurable.comp measurable_fst)).sub
      (integrable_meanAt μ hint _ hfstT _
        (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)))
  unfold bayesRegret
  rw [integral_finsetSum _ (fun t _ => hg t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- the map from T rounds to (H^t, round outcome)
  have hle : (t : ℕ) + 1 ≤ T := t.isLt
  set ψ : BanditModel A × BanditHistory A T → BanditModel A × BanditHistory A ((t : ℕ) + 1) :=
    fun p => (p.1, fun s : Fin ((t : ℕ) + 1) => p.2 (Fin.castLE hle s)) with hψ
  have hψm : Measurable ψ :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun s =>
      (measurable_pi_apply _).comp measurable_snd)
  set φ : BanditModel A × BanditHistory A ((t : ℕ) + 1) → BanditHistory A t × RoundOutcome A :=
    fun p => (fun s : Fin t => p.2 s.castSucc,
      ((p.2 (Fin.last t)).1, (p.2 (Fin.last t)).2, sel.toFun p.1,
        (fun a => meanReward p.1 a : Fin A → ℝ))) with hφ
  have hφm : Measurable φ := by
    refine (measurable_pi_lambda _ fun s => (measurable_pi_apply _).comp measurable_snd).prodMk ?_
    refine (measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)).prodMk ?_
    refine (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)).prodMk ?_
    exact (sel.measurable.comp measurable_fst).prodMk (measurable_meanVec.comp measurable_fst)
  have hRJ : roundJoint μ sel π t = (jointLaw μ π T).map (φ ∘ ψ) := by
    rw [← Measure.map_map hφm hψm, hψ, jointLaw_restrict μ π hle]
    rfl
  set G : BanditHistory A t × RoundOutcome A → ℝ :=
    fun x => x.2.2.2.2 x.2.2.2.1 - x.2.2.2.2 x.2.1 with hG
  have hGm : Measurable G := by
    refine Measurable.sub (f := fun x : BanditHistory A t × RoundOutcome A => x.2.2.2.2 x.2.2.2.1)
      (g := fun x : BanditHistory A t × RoundOutcome A => x.2.2.2.2 x.2.1)
      (measurable_evalPair.comp (f := fun x : BanditHistory A t × RoundOutcome A =>
        (x.2.2.2.2, x.2.2.2.1)) ?_)
      (measurable_evalPair.comp (f := fun x : BanditHistory A t × RoundOutcome A =>
        (x.2.2.2.2, x.2.1)) ?_)
    · exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    · exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd)
  have hcomp : G ∘ (φ ∘ ψ) = fun p : BanditModel A × BanditHistory A T =>
      meanReward p.1 (sel.toFun p.1) - meanReward p.1 (p.2 t).1 := by
    funext p
    simp only [Function.comp, hG, hφ, hψ]
    congr 3
  have hGint : Integrable G (roundJoint μ sel π t) := by
    rw [hRJ, integrable_map_measure hGm.aestronglyMeasurable (hφm.comp hψm).aemeasurable, hcomp]
    exact hg t
  have h1 : ∫ p, (meanReward p.1 (sel.toFun p.1) - meanReward p.1 (p.2 t).1) ∂jointLaw μ π T =
      ∫ x, G x ∂roundJoint μ sel π t := by
    rw [hRJ, integral_map (hφm.comp hψm).aemeasurable hGm.aestronglyMeasurable, ← hcomp]
    rfl
  have h2 := Measure.integral_condKernel hGint
  rw [roundJoint_fst] at h2
  rw [h1, ← h2]
  rfl
