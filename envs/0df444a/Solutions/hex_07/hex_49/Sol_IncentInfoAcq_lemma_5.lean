-- Prove2me | solution 1 for IncentInfoAcq.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:42:13.341488+00:00
-- url     : https://prove2.me/submissions/87011c6d-8b5e-4afe-97a2-fdc1262e10eb

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer

import Theorems.hex_98.hex_3e.Thm_IncentInfoAcq_lemma_3

open IncentInfoAcq MeasureTheory Set Filter Topology

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ) (ht : IsAdmissible t)
    (s lam : ℝ) (hlam : 0 < lam) :
    ∃ a : ℝ, ∀ a' : ℝ,
      ∫ θ', t (θ' - a') * sigDens ϕ θ' s lam ≤ ∫ θ', t (θ' - a) * sigDens ϕ θ' s lam := by
  have hg : IsGeneralTransfer (fun x a => t (x-a)) := by
    refine ⟨ht.1.comp (measurable_fst.sub measurable_snd), fun x a => ht.2.1 _, ?_, ?_⟩
    · simp only [add_sub_cancel_right]
      rw [equicontinuous_iff_continuous]
      exact continuous_const
    · intro ε hε
      have h := ht.2.2.eventually (gt_mem_nhds hε)
      rw [cocompact_eq_atBot_atTop, eventually_sup] at h
      obtain ⟨a,ha⟩ := eventually_atBot.1 h.1
      obtain ⟨b,hb⟩ := eventually_atTop.1 h.2
      refine ⟨max (-a) b, ?_⟩
      intro θ x hx
      change t (θ - (θ + x)) < ε
      rw [show θ - (θ + x) = -x by ring]
      rcases lt_abs.mp hx with hp|hn
      · exact ha _ (by linarith [le_max_left (-a) b])
      · exact hb _ (by linarith [le_max_right (-a) b])
  exact lemma_3 ϕ hϕ _ hg s lam hlam
