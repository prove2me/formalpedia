-- Prove2me | solution 1 for UnitaryProducts.Paper.jrs_coefficient_tracked_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:55.622901+00:00
-- url     : https://prove2.me/submissions/825ad118-df63-49f4-90fe-21bda582217e

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (g : ℝ → ℝ) (B : ℝ → Set ℝ) :
    ((jrsCoefficientTracked F hF m g B).1 ↔
      ContDiffOn ℝ 2 F (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), 0 < g s ∧
        ∀ i j, (hF s hs).eigenvalues i ∈ B s → (hF s hs).eigenvalues j ∉ B s →
          g s ≤ |(hF s hs).eigenvalues i-(hF s hs).eigenvalues j|) ∧
      (band F hF m B).1) ∧
    (jrsCoefficientTracked F hF m g B).2.1 = (band F hF m B).2 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · rintro ⟨⟨hc, hg, hs⟩, hm, a, b, ha, hb, hab⟩
    exact ⟨hc, hg, fun s hs' ↦ ⟨(hs s hs').1, (hs s hs').2.2⟩, hm,
      fun s hs' ↦ (hs s hs').2.1, a, b, ha, hb, hab⟩
  · rintro ⟨hc, hg, hs, hm, hcard, a, b, ha, hb, hab⟩
    exact ⟨⟨hc, hg, fun s hs' ↦ ⟨(hs s hs').1, hcard s hs', (hs s hs').2⟩⟩, hm, a, b, ha, hb, hab⟩
end UnitaryProducts.Paper
