-- Prove2me | solution 1 for PersuasionStopping.theorem_7
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:18:51.397343+00:00
-- url     : https://prove2.me/submissions/f640df9d-0e09-4d8b-bacd-feaafd1f2015

import Mathlib
import Definitions.hex_63.hex_48.Def_PersuasionStopping_Saddle

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

open PersuasionStopping

private def M : Model Unit where
  Tbar := 1
  μ0 := 1
  U := fun _ _ => 0
  V := fun _ t => t

private noncomputable def law : Measure ((Unit → ℝ) × ℝ) := Measure.dirac (1, 1)

private lemma one_dot (μ : Unit → ℝ) (h : μ ∈ stdSimplex ℝ Unit) : (1 : Unit → ℝ) ⬝ᵥ μ = 1 := by
  simpa [dotProduct] using h.2

private lemma unit_prior : (1 : Unit → ℝ) ∈ stdSimplex ℝ Unit := by
  exact ⟨by simp, by simp⟩

private lemma standing : M.Standing := by
  refine ⟨zero_lt_one, unit_prior, ⟨0, fun _ _ => by simp [M]⟩, ⟨1, ?_⟩,
    measurable_const, measurable_snd, fun _ _ => ?_, fun _ _ _ _ _ _ _ => le_rfl⟩
  · intro p hp
    change |p.2| ≤ 1
    rw [abs_of_nonneg hp.2.1]
    exact hp.2.2
  · exact ⟨convex_stdSimplex _ _, by intros; simp [M]⟩

private lemma inDelta : M.InDeltaMu0 law := by
  have hp : ((1 : Unit → ℝ), (1 : ℝ)) ∈ M.D := ⟨unit_prior, zero_le_one, le_rfl⟩
  unfold law
  exact ⟨inferInstance, by simp [Measure.dirac_apply, hp], fun i => by simp [M]⟩

private lemma foc : M.FOC law 0 0 1 := by
  constructor
  · intro p hp
    rw [one_dot _ hp.1]
    simpa [Model.ell, M] using (show p.2 ≤ 1 from hp.2.2)
  · intro p hp
    have he : p = (1, 1) := by
      by_contra h
      have hs := hp {(1, 1)}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds h)
      simp [law] at hs
    rw [he]
    simp [Model.ell, M, dotProduct]

private lemma rival : M.saddleSup (Measure.dirac 0) 0 (fun _ => 1) ≤ 0 := by
  refine iSup_le fun ν => iSup_le fun μ => iSup_le fun τ => iSup_le fun h => ?_
  have ht : τ ∈ Icc (0 : ℝ) 1 := h.2.2.2
  have hm : μ () = 1 := by simpa using h.2.2.1.2
  have hzero : (Measure.dirac (0 : ℝ)).restrict (Ioo 0 τ) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    simp
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  rcases ht.1.eq_or_lt with hτ | hτ
  · subst τ
    simp [Model.saddleFn, shadowPath, M, dotProduct, Measure.real]
  · have he : (Measure.dirac (0 : ℝ)).restrict (Iio τ) = Measure.dirac 0 := by
      simp [restrict_dirac, hτ]
    simpa [Model.saddleFn, shadowPath, M, he, hzero, dotProduct, hm] using ht.2

theorem solution : ¬ (∀ {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ) (γ : ℝ → Θ → ℝ)
    (hf : M.InDeltaMu0 f) (hΛ : M.IsMultiplier Λ) (hγ : M.IsSelection f Λ γ)
    (hfoc : M.FOC f Λ γ a),
    (∀ p, InSupport f p →
      ((M.saddleFn Λ a γ (contBeliefN f) p.1 p.2 : ℝ) : EReal) = M.saddleSup Λ a γ) ∧
    (M.OCC f → M.ComplSlack f Λ →
      ∀ (Λ' : Measure ℝ) (b0 : Θ → ℝ) (β : ℝ → Θ → ℝ), M.SaddleDual Λ' β →
        M.saddleSup Λ a γ ≤ M.saddleSup Λ' b0 β)) := by
  intro claim
  have hΛ : M.IsMultiplier 0 := ⟨inferInstance, by simp⟩
  have hγ : M.IsSelection law 0 0 := by
    refine ⟨fun _ => by simp, ?_⟩
    intro t _ y _
    simp [Model.Uhom, M]
  have ho : M.OCC law := by
    intro t _
    simp [Model.slack, Model.contValue, Model.Uhom, M]
  have hc : M.ComplSlack law 0 := by simp [Model.ComplSlack, Model.lagrangian]
  have hd : M.SaddleDual (Measure.dirac 0) (fun _ => 1) := by
    have h : (0 : ℝ) ∈ M.Tint := ⟨le_rfl, zero_lt_one⟩
    exact ⟨⟨inferInstance, by simp [Measure.dirac_apply, h]⟩, fun _ => integrable_const _⟩
  have hs : InSupport law (1, 1) := by
    intro s h
    unfold law
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds h)]
    exact zero_lt_one
  have h := claim M standing law 0 1 0 inDelta hΛ hγ foc
  have hle := (h.2 ho hc _ _ _ hd).trans rival
  rw [← h.1 _ hs] at hle
  norm_num [Model.saddleFn, shadowPath, M, dotProduct] at hle
  exact (not_le_of_gt (zero_lt_one : (0 : EReal) < 1)) hle
