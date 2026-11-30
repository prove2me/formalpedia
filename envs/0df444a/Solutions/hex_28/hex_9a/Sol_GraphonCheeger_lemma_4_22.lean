-- Prove2me | solution 1 for GraphonCheeger.lemma_4_22
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:01:53.28561+00:00
-- url     : https://prove2.me/submissions/7fccedb7-01b3-4a72-8708-a481918822e4

import Definitions.hex_cc.hex_f7.Def_GraphonCheeger_cheegerW
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace GraphonCheeger

/-- Lemma 4.22, p.44 (Janson, Lo, McDiarmid, Skeja, Skerman, *Graphon Colourings and Limits of Graph Partitions*,
arXiv:2610.38599 (held version, sha256 3d198813…)): for every graphon `W` with `ρ_W > 0`, `0 ≤ h(W) ≤ 1/2` (4.88),
where `h(W)` is the mixed Cheeger constant. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Ω → ℝ) (hW : IsGraphon W) (hρ : 0 < density μ W) :
    0 ≤ cheegerW μ W ∧ cheegerW μ W ≤ 1 / 2  := by
  have nn : ∀ x y, 0 ≤ W x y := fun x y => (hW.2.2 x y).1
  have le1 : ∀ x y, W x y ≤ 1 := fun x y => (hW.2.2 x y).2
  set ρ := GraphonCheeger.density μ W with hr
  have deg : ∫ x, GraphonCheeger.degFun μ W x ∂μ = ρ := by
    have int : Integrable (fun p : _ × _ => W p.1 p.2) (μ.prod μ) :=
      Integrable.of_bound (show AEStronglyMeasurable (fun p : _ × _ => W p.1 p.2) (μ.prod μ) from hW.1.aestronglyMeasurable) 1
        (Filter.Eventually.of_forall (fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (nn _ _)]; exact le1 _ _))
    rw [hr]; unfold GraphonCheeger.density GraphonCheeger.degFun
    exact (integral_prod (fun p : _ × _ => W p.1 p.2) int).symm
  have lower : ∀ r ∈ {r : ℝ | ∃ ψ, GraphonCheeger.IsColouring ψ ∧ 0 < GraphonCheeger.denom μ W ψ ∧ r = GraphonCheeger.ratio μ W ψ}, 0 ≤ r := by
    rintro r ⟨ψ, hψ, hd, rfl⟩
    refine div_nonneg ?_ hd.le
    refine integral_nonneg (fun p => ?_)
    exact mul_nonneg (mul_nonneg (nn _ _) (hψ.2 _).1) (sub_nonneg.2 (hψ.2 _).2)
  have half : (1/2:ℝ) ∈ {r : ℝ | ∃ ψ, GraphonCheeger.IsColouring ψ ∧ 0 < GraphonCheeger.denom μ W ψ ∧ r = GraphonCheeger.ratio μ W ψ} := by
    have m : GraphonCheeger.mass μ W (fun _ => 1/2) = ρ/2 := by
      unfold GraphonCheeger.mass
      rw [integral_mul_const, deg]; ring
    have d : GraphonCheeger.denom μ W (fun _ => 1/2) = ρ/2 := by
      unfold GraphonCheeger.denom
      rw [m, ← hr, sub_half, min_self]
    have c : GraphonCheeger.cutVal μ W (fun _ => 1/2) = ρ/4 := by
      unfold GraphonCheeger.cutVal
      rw [integral_mul_const, integral_mul_const, hr]
      unfold GraphonCheeger.density; ring
    refine ⟨fun _ => 1/2, ⟨measurable_const, fun _ => ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
    · rw [d]; exact half_pos hρ
    · unfold GraphonCheeger.ratio
      rw [c, d, eq_div_iff (half_pos hρ).ne']; ring
  exact ⟨le_csInf ⟨_, half⟩ lower, csInf_le ⟨0, lower⟩ half⟩


end GraphonCheeger

