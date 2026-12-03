-- Prove2me | solution 1 for HomogLCP.Embed.no_extension_in_domF
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:53:15.619011+00:00
-- url     : https://prove2.me/submissions/e71e7559-7cb2-40b0-91af-4a2f782c528a

import Mathlib
import Definitions.hex_2d.hex_89.Def_HomogLCP_Embed_MonotoneOp
import Definitions.hex_43.hex_61.Def_HomogLCP_Embed_Setting

open Matrix HomogLCP.Embed

theorem solution {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (q : Fin d → ℝ)
    (hM : (M + Mᵀ).PosSemidef) :
    ∀ p r : (Fin d → ℝ) × ℝ, 0 < p.2 →
      (∀ a ∈ embF M q, 0 ≤ pair (a.2 - r) (a.1 - p)) → (p, r) ∈ embF M q := by
  intro p r hp h
  set F : (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ := fun x =>
    (M *ᵥ x.1 + x.2 • q, -(x.1 ⬝ᵥ (M *ᵥ x.1)) / x.2 - x.1 ⬝ᵥ q) with hF
  set v := r - F p with hv
  set g : ℝ → ℝ := fun t => pair (F (p + t • v) - r) v with hg
  have hcont : ContinuousAt g 0 := by
    simp only [hg, hF, pair]
    apply ContinuousAt.add
    · fun_prop
    · apply ContinuousAt.mul _ continuousAt_const
      apply ContinuousAt.sub _ continuousAt_const
      apply ContinuousAt.sub _ (by fun_prop)
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simpa using hp.ne'
  have hτ : ContinuousAt (fun t : ℝ => (p + t • v).2) 0 := by fun_prop
  have hg0 : g 0 = -pair v v := by
    simp only [hg, zero_smul, add_zero, pair, hv]
    simp [neg_sub]
    ring
  have hvv : pair v v = 0 := by
    by_contra hne
    have hpos : 0 < pair v v := by
      have h1 : 0 ≤ v.1 ⬝ᵥ v.1 := by simpa using dotProduct_self_star_nonneg v.1
      have h2 : 0 ≤ v.2 * v.2 := mul_self_nonneg _
      exact lt_of_le_of_ne (by unfold pair; linarith) (Ne.symm hne)
    have e1 : ∀ᶠ t in nhds (0:ℝ), g t < 0 :=
      hcont.eventually (gt_mem_nhds (by rw [hg0]; linarith))
    have e2 : ∀ᶠ t in nhds (0:ℝ), 0 < (p + t • v).2 :=
      hτ.eventually (lt_mem_nhds (by simpa using hp))
    have e3 := (e1.and e2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    obtain ⟨t, ⟨hgt, hpt⟩, ht⟩ := (e3.and self_mem_nhdsWithin).exists
    have := h (p + t • v, F (p + t • v)) ⟨hpt, rfl⟩
    simp only [add_sub_cancel_left] at this
    have key : pair (F (p + t • v) - r) (t • v) = t * g t := by
      simp only [hg, pair, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
      ring
    rw [key] at this
    have : t * g t < 0 := mul_neg_of_pos_of_neg ht hgt
    linarith
  have h1 : v.1 ⬝ᵥ v.1 = 0 := by
    have : 0 ≤ v.1 ⬝ᵥ v.1 := by simpa using dotProduct_self_star_nonneg v.1
    have := mul_self_nonneg v.2
    unfold pair at hvv; linarith
  have h2 : v.2 * v.2 = 0 := by unfold pair at hvv; linarith
  have hv1 : v.1 = 0 := dotProduct_self_eq_zero.mp h1
  have hv2 : v.2 = 0 := mul_self_eq_zero.mp h2
  have hv0 : v = 0 := Prod.ext hv1 hv2
  refine ⟨hp, ?_⟩
  have : r = F p := sub_eq_zero.mp (hv ▸ hv0)
  simpa [hF] using this
