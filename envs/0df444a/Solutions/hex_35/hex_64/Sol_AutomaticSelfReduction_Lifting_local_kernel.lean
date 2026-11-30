-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.local_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:22:34.973962+00:00
-- url     : https://prove2.me/submissions/cb49061e-698f-4182-a755-f3285750d47c

import Theorems.hex_5b.hex_87.Thm_AutomaticSelfReduction_Lifting_canon_kernel
import Theorems.hex_a0.hex_08.Thm_AutomaticSelfReduction_Lifting_local_view_law
import Theorems.hex_18.hex_ef.Thm_AutomaticSelfReduction_Lifting_canon_measurable
open MeasureTheory AutomaticSelfReduction.Lifting
namespace K2LocalKernel
theorem meas_F {S : Type} [MeasurableSpace S] {L : Type} [Fintype L] [DecidableEq L] {Δ δ t : ℕ}
    (A : Algorithm S L Δ δ (t + 1)) (F : S → State δ Δ t → (Fin δ → L) → ENNReal)
    (hF : ∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) :
    Measurable (fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      F w.1 (rstate t w.2.1 w.2.2) (fun j => clabel A w.1 w.2.1 w.2.2 j)) := by
  obtain ⟨h1, h2⟩ := canon_measurable (S := S) A
  have hx : Measurable (fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      (w.1, rstate t w.2.1 w.2.2)) := measurable_fst.prodMk (h1.comp measurable_snd)
  have heq : (fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      F w.1 (rstate t w.2.1 w.2.2) (fun j => clabel A w.1 w.2.1 w.2.2 j)) =
      fun w => ∑ Z : Fin δ → L, if (fun j => clabel A w.1 w.2.1 w.2.2 j) = Z
        then F w.1 (rstate t w.2.1 w.2.2) Z else 0 := by
    funext w
    rw [Finset.sum_ite_eq]
    simp
  rw [heq]
  refine Finset.measurable_sum _ fun Z _ => ?_
  refine Measurable.ite ?_ ((hF Z).comp hx) measurable_const
  have : {w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) |
      (fun j => clabel A w.1 w.2.1 w.2.2 j) = Z} =
      ⋂ j, {w | clabel A w.1 w.2.1 w.2.2 j = Z j} := by
    ext w; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun j => h2 j (Z j)
theorem meas_G {S : Type} [MeasurableSpace S] {L : Type} [Fintype L] [DecidableEq L] {Δ δ t : ℕ}
    (A : Algorithm S L Δ δ (t + 1)) (p : S → State δ Δ t → Fin δ → L → ℝ)
    (hp : ∀ j ℓ, Measurable (fun z : S × State δ Δ t => p z.1 z.2 j ℓ))
    (F : S → State δ Δ t → (Fin δ → L) → ENNReal)
    (hF : ∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) :
    Measurable (fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p w.1 (rstate t w.2.1 w.2.2)) Z) *
        F w.1 (rstate t w.2.1 w.2.2) Z) := by
  obtain ⟨h1, -⟩ := canon_measurable (S := S) A
  have hx : Measurable (fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      (w.1, rstate t w.2.1 w.2.2)) := measurable_fst.prodMk (h1.comp measurable_snd)
  refine Finset.measurable_sum _ fun Z _ => ?_
  refine Measurable.mul ?_ ((hF Z).comp hx)
  refine ENNReal.measurable_ofReal.comp ?_
  unfold tupleProb
  exact Finset.measurable_prod _ fun i _ => (hp i (Z i)).comp hx
end K2LocalKernel
open K2LocalKernel in
theorem solution {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {L : Type} [Fintype L] [DecidableEq L] {Δ δ t : ℕ} (hdeg : δ = 0 ∨ 0 < Δ) [Nonempty L]
    (A : Algorithm S L Δ δ (t + 1)) :
    ∃ p : S → State δ Δ t → Fin δ → L → ℝ,
      (∀ s x, IsProbVectors (p s x)) ∧
      (∀ j ℓ, Measurable (fun z : S × State δ Δ t => p z.1 z.2 j ℓ)) ∧
      ∀ {n : ℕ} (G : Instance n Δ δ), G.GirthAtLeast (2 * t + 5) → ∀ b : Fin G.nB,
      ∀ F : S → State δ Δ t → (Fin δ → L) → ENNReal,
        (∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) →
        ∫⁻ ω, F ω.1 ((states G ω t).2 b)
            (fun j => output A G ω (G.edge.symm (b, (ω.2.2 b).1.perm j))) ∂(randMeasure μ G) =
        ∫⁻ ω, ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p ω.1 ((states G ω t).2 b)) Z) *
            F ω.1 ((states G ω t).2 b) Z ∂(randMeasure μ G) := by
  obtain ⟨p, hp1, hp2, hK⟩ := canon_kernel μ hdeg A
  refine ⟨p, hp1, hp2, ?_⟩
  intro n G hg b F hF
  obtain ⟨J, mJ, ν, hν, Ψ, hΨm, hMP, hid⟩ := local_view_law μ G t hg b
  obtain ⟨j0⟩ := nonempty_of_isProbabilityMeasure ν
  set F' := fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      F w.1 (rstate t w.2.1 w.2.2) (fun j => clabel A w.1 w.2.1 w.2.2 j) with hF'def
  set G' := fun w : S × (Tape × (Fin δ → CTree Δ δ (t + 2))) =>
      ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p w.1 (rstate t w.2.1 w.2.2)) Z) *
        F w.1 (rstate t w.2.1 w.2.2) Z with hG'def
  have hF'm : Measurable F' := meas_F A F hF
  have hG'm : Measurable G' := meas_G A p hp2 F hF
  set f := fun ω : Rand S G => F ω.1 ((states G ω t).2 b)
      (fun j => output A G ω (G.edge.symm (b, (ω.2.2 b).1.perm j))) with hfdef
  set g := fun ω : Rand S G => ∑ Z : Fin δ → L,
      ENNReal.ofReal (tupleProb (p ω.1 ((states G ω t).2 b)) Z) *
        F ω.1 ((states G ω t).2 b) Z with hgdef
  have hfz : ∀ z : Rand S G × J, f z.1 = F' (z.1.1, Ψ z) := by
    intro z
    obtain ⟨h1, h2⟩ := hid z
    simp only [hfdef, hF'def]
    rw [h1]
    congr 1
    funext j
    obtain ⟨h3, h4⟩ := h2 j
    simp only [output, clabel]
    rw [h3, h4]
  have hgz : ∀ z : Rand S G × J, g z.1 = G' (z.1.1, Ψ z) := by
    intro z
    obtain ⟨h1, -⟩ := hid z
    simp only [hgdef, hG'def]
    rw [h1]
  have hΦ : Measurable (fun z : Rand S G × J => (z.1.1, Ψ z)) :=
    measurable_fst.fst.prodMk hΨm
  have hfm : Measurable f := by
    have : f = (fun z : Rand S G × J => F' (z.1.1, Ψ z)) ∘ (fun ω => (ω, j0)) := by
      funext ω; exact hfz (ω, j0)
    rw [this]; exact (hF'm.comp hΦ).comp (measurable_id.prodMk measurable_const)
  have hgm : Measurable g := by
    have : g = (fun z : Rand S G × J => G' (z.1.1, Ψ z)) ∘ (fun ω => (ω, j0)) := by
      funext ω; exact hgz (ω, j0)
    rw [this]; exact (hG'm.comp hΦ).comp (measurable_id.prodMk measurable_const)
  have hfst : MeasurePreserving (Prod.fst : Rand S G × J → Rand S G)
      ((randMeasure μ G).prod ν) (randMeasure μ G) := measurePreserving_fst
  calc ∫⁻ ω, f ω ∂(randMeasure μ G)
      = ∫⁻ z, f z.1 ∂((randMeasure μ G).prod ν) := (hfst.lintegral_comp hfm).symm
    _ = ∫⁻ z, F' (z.1.1, Ψ z) ∂((randMeasure μ G).prod ν) := lintegral_congr fun z => hfz z
    _ = ∫⁻ w, F' w ∂(μ.prod (rootMeasure δ Δ t)) := hMP.lintegral_comp hF'm
    _ = ∫⁻ w, G' w ∂(μ.prod (rootMeasure δ Δ t)) := hK F hF
    _ = ∫⁻ z, G' (z.1.1, Ψ z) ∂((randMeasure μ G).prod ν) := (hMP.lintegral_comp hG'm).symm
    _ = ∫⁻ z, g z.1 ∂((randMeasure μ G).prod ν) := lintegral_congr fun z => (hgz z).symm
    _ = ∫⁻ ω, g ω ∂(randMeasure μ G) := hfst.lintegral_comp hgm
