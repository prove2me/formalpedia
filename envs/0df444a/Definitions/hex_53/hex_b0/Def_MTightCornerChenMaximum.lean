-- Prove2me | Definitions.hex_53.hex_b0.Def_MTightCornerChenMaximum
-- name    : MTightCornerChenMaximum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:32:45.372763+00:00
-- url     : https://prove2.me/theorems/53b0cc00-f9b8-5759-9ca1-4a6b0f560108
-- title:
--   Matroid prophet module Submission.TightCorner.ChenMaximum
-- statement:
--   Module `Submission.TightCorner.ChenMaximum` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenMaximum.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_42.hex_17.Def_MOAIProbabilityMatroidProphetMaximumMask

/-! The maximum branch at a general phase and base. The score used by the
policy is the rounded level, not the raw weight. -/

namespace TightCorner
open OAI.MatroidProphet MeasureTheory Finset

noncomputable def phaseMaximumRule {n bits : ℕ} (M : Matroid (Fin n))
    (b s : ℝ) (mask : Seed bits → Finset (Fin n)) : HiddenRule n bits :=
  Maximum.maximumHidden M (fun x => Priority.asLevel (roundedLevel b (x / s)))
    ((measurable_of_countable Priority.asLevel).comp
      ((measurable_roundedLevel b).comp (measurable_id.div_const s)))
    (fun a => a ≠ ⊥) mask

noncomputable def phaseMaximumWeight {n : ℕ} (M : Matroid (Fin n)) (b s : ℝ)
    (w : Weights n) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun o : Option (Fin n) =>
    match o with
    | none => 0
    | some e => if M.Indep ({e} : Set (Fin n)) then s * roundedWeight b (w e / s) else 0)

noncomputable def phaseMaximumFairPayoff {n : ℕ} (M : Matroid (Fin n)) (b s : ℝ)
    (w : Weights n) : ℝ :=
  ∫ r, hiddenWorstReward (phaseMaximumRule M b s (seedSet (bits := n))) w r
    ∂bernoulliSeedLaw (fun _ => (1 / 2 : ℝ)) (by intro; norm_num) (by intro; norm_num)

/-- The representative best label may lose ties by label order; a priority-top
label in the same rounded class still recovers its *rounded* weight. -/
theorem phaseMaximumWeight_quarter {n : ℕ} (M : Matroid (Fin n)) {b s : ℝ}
    (hb : 1 < b) (hs : 0 < s) (w : Weights n) (hw : ∀ e, 0 ≤ w e) :
    phaseMaximumWeight M b s w / 4 ≤ phaseMaximumFairPayoff M b s w := by
  classical
  let v := phaseMaximumFairPayoff M b s w
  have hv : 0 ≤ v := integral_nonneg (fun r => hiddenWorstReward_nonneg _ w hw r)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  change phaseMaximumWeight M b s w ≤ v * 4
  apply Finset.sup'_le
  intro o _
  cases o with
  | none => exact mul_nonneg hv (by norm_num)
  | some e =>
    change (if M.Indep ({e} : Set (Fin n)) then s * roundedWeight b (w e / s) else 0) ≤ _
    split_ifs with he
    · let a : Fin n → WithBot ℤ := fun f => Priority.asLevel (roundedLevel b (w f / s))
      by_cases hea : a e = ⊥
      · change s * levelWeight b (a e) ≤ _
        rw [hea, show levelWeight b (⊥ : WithBot ℤ) = 0 from rfl, mul_zero]
        exact mul_nonneg hv (by norm_num)
      · let P := Finset.univ.filter fun f => M.Indep ({f} : Set (Fin n)) ∧ a f ≠ ⊥
        have heP : e ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hea⟩
        obtain ⟨g, hgP, htop⟩ := Maximum.exists_top a P ⟨e, heP⟩
        have hg := (Finset.mem_filter.mp hgP).2
        have hprob := Maximum.maximum_integral_top (1 / 2 : ℝ) (by norm_num) (by norm_num)
          M (fun x => Priority.asLevel (roundedLevel b (x / s)))
          ((measurable_of_countable Priority.asLevel).comp
            ((measurable_roundedLevel b).comp (measurable_id.div_const s)))
          (fun k => k ≠ ⊥) w hw g hg.1 hg.2
          (fun f hf haf hfg => htop f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf, haf⟩) hfg)
        have hprob' : (1 / 2 : ℝ) * (1 - 1 / 2) * w g ≤ v := hprob
        have hwin : w g / 4 ≤ v := by
          rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) * w g = w g / 4 by ring] at hprob'
        have hkey : a e ≤ a g := by
          by_cases heg : e = g
          · exact heg ▸ le_rfl
          · rcases htop e heP heg with hlt | ⟨heq, _⟩
            · exact hlt.le
            · exact heq.symm.le
        have hround : s * roundedWeight b (w e / s) ≤ s * roundedWeight b (w g / s) :=
          mul_le_mul_of_nonneg_left (levelWeight_mono hb hkey) hs.le
        have hraw := mul_le_mul_of_nonneg_left (roundedWeight_le hb
          (div_nonneg (hw g) hs.le)) hs.le
        rw [mul_div_cancel₀ _ hs.ne'] at hraw
        exact hround.trans (hraw.trans (by linarith only [hwin]))
    · exact mul_nonneg hv (by norm_num)

/-- Once the projected mask has its fair law, irrelevant seed coordinates can
be retained without affecting the worst-order guarantee. -/
theorem phaseMaximumWeight_quarter_of_projection
    {n bits : ℕ} (M : Matroid (Fin n)) {b s : ℝ} (hb : 1 < b) (hs : 0 < s)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) (ν : Measure (Seed bits))
    (project : Seed bits → Seed n)
    (hproject : ∀ f : Seed n → ℝ, (∫ r, f (project r) ∂ν) =
      ∫ z, f z ∂bernoulliSeedLaw (fun _ => (1 / 2 : ℝ)) (by intro; norm_num) (by intro; norm_num)) :
    phaseMaximumWeight M b s w / 4 ≤
      ∫ r, hiddenWorstReward (phaseMaximumRule M b s (seedSet ∘ project)) w r ∂ν := by
  have hpoint (r : Seed bits) :
      hiddenWorstReward (phaseMaximumRule M b s (seedSet ∘ project)) w r =
      hiddenWorstReward (phaseMaximumRule M b s seedSet) w (project r) := by
    unfold phaseMaximumRule
    exact Maximum.maximumHidden_worst_mask_congr M _ _ _ _ _ _ _ rfl w
  simp only [hpoint, hproject]
  exact phaseMaximumWeight_quarter M hb hs w hw

end TightCorner


