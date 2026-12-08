-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_mono_counts_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:52.934818+00:00
-- url     : https://prove2.me/submissions/940ea67d-ab5c-4c23-8cd0-24d871cff879

import Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by
  have hdom : ∀ z (u t : ℝ), (u, t) ∈ effDom Fam z := by
    intro z u t
    unfold effDom
    have : {p : ℝ × ℝ | rateI Fam z p.1 p.2 ≠ ⊤} = univ := by
      ext p
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [rateI_gaussian Fam s hs hFam z p.1 p.2]
      exact EReal.coe_ne_top _
    rw [this, interior_univ]; trivial
  have hP : ∀ z, IsProbabilityMeasure (Fam z (θ z)) := fun z => by
    rw [hFam]; infer_instance
  have hI : ∀ z, Integrable id (Fam z (θ z)) := fun z => by
    rw [hFam]; exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal 1)
  have hm : ∀ z, ∫ t, t ∂(Fam z (θ z)) = θ z := fun z => by
    rw [hFam]; exact integral_id_gaussianReal
  exact gammaRate_mono_counts Fam N N' θ x y (hP x) (hI x) (hm x) (hP y) (hI y) (hm y)
    (fun u _ => hdom x u _) (fun u _ => hdom y u _) hNx hNy


