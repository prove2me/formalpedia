-- Prove2me | Definitions.hex_f1.hex_8d.Def_MOAIProbabilityMatroidProphetMaximumGuarantee
-- name    : MOAIProbabilityMatroidProphetMaximumGuarantee
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:11:15.332224+00:00
-- url     : https://prove2.me/theorems/f18dfc3d-54ae-55ca-b0c4-f03f5e830af2
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Maximum.Guarantee
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Maximum.Guarantee` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Maximum/Guarantee.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_6c.hex_fd.Def_MOAIProbabilityMatroidProphetMaximumProbability
import Definitions.hex_2a.hex_45.Def_MOAIProbabilityMatroidProphetSeedLaw
import Definitions.hex_c4.hex_34.Def_MOAIProbabilityMatroidProphetSimulation

namespace OAI

namespace MatroidProphet.Maximum

open MeasureTheory Finset Set

variable {n : ℕ} {K : Type*} [Countable K] [MeasurableSpace K]
  [MeasurableSingletonClass K] [LinearOrder K]

lemma le_hiddenWorstReward {bits : ℕ} (A : HiddenRule n bits) (w : Weights n)
    (r : Seed bits) (c : ℝ) (h : ∀ π, c ≤ hiddenReward A r w π) :
    c ≤ hiddenWorstReward A w r := by
  classical
  apply Finset.le_inf'
  intro π _
  exact h π

theorem maximum_integral_top (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : Matroid (Fin n))
    (key : ℝ → K) (hkey : Measurable key) (active : K → Prop)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) (g : Fin n)
    (hg : M.Indep ({g} : Set (Fin n))) (hag : active (key (w g)))
    (htop : ∀ f, M.Indep ({f} : Set (Fin n)) → active (key (w f)) → f ≠ g →
      higher (g, key (w g)) (f, key (w f))) :
    p * (1 - p) * w g ≤ ∫ r, hiddenWorstReward
      (maximumHidden M key hkey active (seedSet (bits := n))) w r
      ∂bernoulliSeedLaw (fun _ => p) (fun _ => hp0) (fun _ => hp1) := by
  classical
  let A := maximumHidden M key hkey active (seedSet (bits := n))
  let F : Finset (Fin n) → ℝ := fun H => hiddenWorstReward A w (setSeed H)
  rw [integral_bernoulliSeedLaw]
  change p * (1 - p) * w g ≤ bitsExpectation (fun _ => p) Finset.univ F
  have hF : ∀ H ⊆ Finset.univ, 0 ≤ F H :=
    fun H _ => hiddenWorstReward_nonneg A w hw (setSeed H)
  let P : Finset (Fin n) := Finset.univ.filter fun f =>
    M.Indep ({f} : Set (Fin n)) ∧ active (key (w f)) ∧ f ≠ g
  by_cases hP : P.Nonempty
  · obtain ⟨h, hhP, hsecond⟩ := exists_top (fun f => key (w f)) P hP
    have hh := (Finset.mem_filter.mp hhP).2
    apply maximum_expectation_two p hp0 hp1 Finset.univ g h (Finset.mem_univ _) (Finset.mem_univ _)
      (Ne.symm hh.2.2) F (w g) hF
    intro H _ hgH hhH
    apply le_hiddenWorstReward
    intro π
    have hqual := threshold_top_two M active (seedSet (bits := n)) (setSeed H)
      (fun f => key (w f)) g h hg hag hh.1 hh.2.1 htop
      (fun f hf haf hfg hfh => hsecond f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, haf, hfg⟩) hfh)
      (by simpa using hgH) (by simpa using hhH)
    exact (maximumHidden_single_qualifier M key hkey active seedSet w (setSeed H) g
      (by simpa using hgH) hqual π).symm.le
  · apply maximum_expectation_one p hp0 hp1 Finset.univ g (Finset.mem_univ _) F (w g) (hw g) hF
    intro H _ hgH
    apply le_hiddenWorstReward
    intro π
    have honly : ∀ f, M.Indep ({f} : Set (Fin n)) → active (key (w f)) → f = g := by
      intro f hf haf
      by_contra hfg
      exact hP ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, haf, hfg⟩⟩
    have hqual := threshold_only_positive M active (seedSet (bits := n)) (setSeed H)
      (fun f => key (w f)) g hg hag honly (by simpa using hgH)
    exact (maximumHidden_single_qualifier M key hkey active seedSet w (setSeed H) g
      (by simpa using hgH) hqual π).symm.le

end MatroidProphet.Maximum

end OAI


